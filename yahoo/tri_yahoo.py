"""
TriMail – moteur de tri de la boîte Yahoo.

Lancé toutes les 10 minutes par GitHub Actions (.github/workflows/tri-yahoo.yml).
Il se connecte à Yahoo en IMAP avec un mot de passe d'application, lit ses consignes
et réglages dans le moteur Google de TriMail, trie les nouveaux mails, puis renvoie
son journal au moteur Google (visible dans l'appli, boîte « Yahoo »).

Le dépôt est public : ce programme n'affiche JAMAIS d'adresse ni d'objet de mail
dans la console (les journaux GitHub sont visibles de tous), seulement des nombres.

Secrets GitHub nécessaires : YAHOO_ADRESSE, YAHOO_MOT_DE_PASSE (mot de passe
d'application Yahoo), TRIMAIL_URL (adresse /exec du script Google), TRIMAIL_CLE_YAHOO.
"""
import base64
import email
import email.header
import email.utils
import imaplib
import json
import os
import re
import sys
import time
import unicodedata
import urllib.request

SERVEUR = 'imap.mail.yahoo.com'
MAX_PAR_PASSAGE = 60
PREMIER_LOT = 30          # au tout premier passage : les 30 derniers mails seulement
DUREE_MAX = 6 * 60        # secondes
PDF_MAX = 5 * 1024 * 1024

# ---------------------------------------------------------------- outils
def sans_accents(s):
    return unicodedata.normalize('NFD', str(s or '')).encode('ascii', 'ignore').decode().lower()


def decoder(v):
    if not v:
        return ''
    try:
        return str(email.header.make_header(email.header.decode_header(v))).strip()
    except Exception:
        return str(v).strip()


def correspond(adresse, cle):
    adresse, cle = adresse.lower(), cle.lower().strip()
    if not cle:
        return False
    if not cle.startswith('@'):
        return adresse == cle
    dom, d = adresse.split('@')[-1], cle[1:]
    return dom == d or dom.endswith('.' + d)


# IMAP nomme les dossiers en « UTF-7 modifié » (RFC 3501)
def utf7_encoder(s):
    r, tampon = [], ''
    def vider():
        nonlocal tampon
        if tampon:
            b = base64.b64encode(tampon.encode('utf-16-be')).decode().rstrip('=').replace('/', ',')
            r.append('&' + b + '-')
            tampon = ''
    for ch in s:
        if 0x20 <= ord(ch) <= 0x7e:
            vider()
            r.append('&-' if ch == '&' else ch)
        else:
            tampon += ch
    vider()
    return ''.join(r)


def utf7_decoder(s):
    def rempl(m):
        x = m.group(1)
        if not x:
            return '&'
        x = x.replace(',', '/')
        x += '=' * (-len(x) % 4)
        return base64.b64decode(x).decode('utf-16-be')
    return re.sub(r'&([^-]*)-', rempl, s)


# ---------------------------------------------------------------- classement (même logique que Gmail)
RE_FACTURE_SUJET = re.compile(r"\b(facture|factures|facturation|invoice|recu|receipt|ticket de caisse|ticket de vente|note d'honoraires|avis d'echeance|echeancier|votre avoir|justificatif de paiement)\b")
RE_FACTURE_FORTE = re.compile(r'\b(facture|invoice|recu de paiement|ticket de caisse|receipt)\b')
RE_FICHIER_FACTURE = re.compile(r'(factur|invoice|recu|receipt|ticket|avoir|bill)')
RE_PORTAIL = re.compile(r"(disponible|espace client|en ligne|consultez|consulter|telecharg|est prete|vient d'etre emise)")
RE_PUB_SUJET = re.compile(r"(\bpromo|\bsoldes?\b|-\s?\d{1,2}\s?%|\d{1,2}\s?% de remise|code promo|offre speciale|offres? exclusive|vente privee|ventes privees|black friday|cyber monday|french days|derniers jours|derniere chance|jusqu'a -|livraison offerte|newsletter|nouveautes|bon plan|bons plans|a ne pas manquer|jeu-concours|jeu concours|cadeau offert|reduction|reductions|donnez votre avis|votre avis compte|notez votre|evaluez|laissez un avis|que pensez-vous|satisfaction)")
RE_TRANSACTIONNEL = re.compile(r"(votre commande|commande n|confirmation de commande|expedi|livraison prevue|votre colis|suivi de colis|rendez-vous|rdv|mot de passe|code de verification|code de securite|connexion|securite de votre compte|\bfacture|paiement|remboursement|reservation|billet|e-billet|convocation|resiliation|contrat|echeance|prelevement|attestation|releve)")
RE_EXP_AUTO = re.compile(r'^(no-?reply|noreply|ne-pas-repondre|newsletter|news|info|infos|marketing|promo|offres?|contact|hello|bonjour|communication|mailing|email|e-mail)\b')
ENTETES_EMAILING = ['X-Campaign', 'X-Mailjet-Campaign', 'X-SG-EID', 'X-MC-User', 'X-Sendinblue-Campaign',
                    'X-Brevo-Campaign', 'X-Mailgun-Tag', 'X-CSA-Complaints', 'Feedback-ID']


class Mail:
    def __init__(self, uid, entetes_bruts, structure=''):
        self.uid = uid
        # certains expéditeurs mettent de l'UTF-8 brut dans les entêtes : on décode d'abord en texte
        self.m = email.message_from_string(entetes_bruts.decode('utf-8', 'replace'))
        nom, adresse = email.utils.parseaddr(decoder(self.m.get('From', '')))
        self.adresse = (adresse or '').strip().lower()
        self.nom = nom.replace('"', '').strip()
        self.sujet = decoder(self.m.get('Subject', ''))
        self.structure = structure.lower()
        try:
            self.date = email.utils.parsedate_to_datetime(self.m.get('Date')).isoformat()
        except Exception:
            self.date = None
        self.complet = None   # message entier, chargé seulement si besoin

    def entete(self, n):
        return str(self.m.get(n, '') or '')

    def a_pdf(self):
        return 'application" "pdf' in self.structure or '.pdf"' in self.structure

    def pdfs(self):
        r = []
        for part in (self.complet.walk() if self.complet else []):
            nom = decoder(part.get_filename() or '')
            if part.get_content_type() == 'application/pdf' or nom.lower().endswith('.pdf'):
                data = part.get_payload(decode=True) or b''
                if 0 < len(data) <= PDF_MAX:
                    r.append({'nom': nom or 'facture.pdf', 'contenu': base64.b64encode(data).decode()})
        return r

    def texte(self):
        for part in (self.complet.walk() if self.complet else []):
            if part.get_content_type() in ('text/plain', 'text/html'):
                try:
                    return (part.get_payload(decode=True) or b'').decode(part.get_content_charset() or 'utf-8', 'ignore')[:6000]
                except Exception:
                    pass
        return ''


def score_pub(mail):
    sujet = sans_accents(mail.sujet)
    score, raisons = 0, []
    if mail.entete('List-Unsubscribe'):
        score += 2; raisons.append('lien de désinscription')
    if mail.entete('List-Unsubscribe-Post'):
        score += 1; raisons.append('désinscription en un clic')
    if mail.entete('Precedence').lower() in ('bulk', 'list', 'junk'):
        score += 1; raisons.append('envoi de masse')
    if RE_PUB_SUJET.search(sujet):
        score += 2; raisons.append("vocabulaire commercial dans l'objet")
    if RE_EXP_AUTO.search(mail.adresse.split('@')[0]):
        score += 1; raisons.append("adresse d'envoi automatique")
    if any(mail.entete(h) for h in ENTETES_EMAILING):
        score += 1; raisons.append("plateforme d'e-mailing")
    if RE_TRANSACTIONNEL.search(sujet):
        score -= 4; raisons.append('objet transactionnel')
    return score, raisons


class Regles:
    def __init__(self, cfg):
        self.cfg = cfg
        self.consignes = cfg.get('consignes') or []
        self.purge = [k.lower() for k in cfg.get('purge') or []]
        gardes = [sans_accents(c['contient']).strip() for c in self.consignes
                  if c.get('action') == 'garder' and c.get('champ') == 'expediteur' and c.get('contient')]
        self.proteges = [k.lower() for k in cfg.get('proteges') or []]
        self.gardes = [g for g in gardes if g]

    def protege(self, adresse):
        return any(correspond(adresse, k) for k in self.proteges) or any(g in sans_accents(adresse) for g in self.gardes)

    def dans_purge(self, adresse):
        return any(correspond(adresse, k) for k in self.purge)

    def consigne(self, mail):
        exp, obj = sans_accents(mail.nom + ' ' + mail.adresse), sans_accents(mail.sujet)
        for c in self.consignes:
            t = sans_accents(c.get('contient', '')).strip()
            if t and t in (obj if c.get('champ') == 'objet' else exp):
                return c
        return None

    def garde_par_objet(self, sujet):
        s = sans_accents(sujet)
        return any(c.get('action') == 'garder' and c.get('champ') == 'objet' and c.get('contient')
                   and sans_accents(c['contient']).strip() in s for c in self.consignes)

    def classer(self, mail, charger_complet, force_protege=False):
        sujet = sans_accents(mail.sujet)
        protege = force_protege or self.protege(mail.adresse)
        if not protege and self.dans_purge(mail.adresse) and not RE_TRANSACTIONNEL.search(sujet):
            return 'pub', {'raisons': ['expéditeur de la liste de purge']}
        if mail.a_pdf() and RE_FACTURE_SUJET.search(sujet):
            charger_complet(mail)
            pdfs = mail.pdfs()
            fact = [p for p in pdfs if RE_FICHIER_FACTURE.search(sans_accents(p['nom']))]
            if pdfs:
                return 'facture', {'pdfs': fact or pdfs}
        if RE_FACTURE_FORTE.search(sujet) and not mail.a_pdf():
            charger_complet(mail)
            if RE_PORTAIL.search(sujet) or RE_PORTAIL.search(sans_accents(mail.texte()[:3000])):
                return 'facture_portail', {}
        if protege:
            return 'autre', {'raisons': ['expéditeur protégé']}
        score, raisons = score_pub(mail)
        return ('pub' if score >= int(self.cfg.get('seuil') or 4) else 'autre'), {'score': score, 'raisons': raisons}


def texte_consigne(c):
    a = {'garder': 'garder', 'corbeille': 'mettre à la corbeille', 'etoile': 'mettre une étoile'}.get(
        c.get('action'), 'ranger dans ' + (c.get('libelle') or '?'))
    return 'si ' + ("l'objet" if c.get('champ') == 'objet' else "l'expéditeur") + ' contient « ' + c.get('contient', '') + ' » : ' + a


# ---------------------------------------------------------------- liaison avec le moteur Google
def appel_google(url, cle, action, donnees=None, essais=3):
    corps = json.dumps(dict(donnees or {}, action=action, cle=cle)).encode('utf-8')
    for i in range(essais):
        try:
            req = urllib.request.Request(url, data=corps, headers={'Content-Type': 'text/plain;charset=utf-8'})
            with urllib.request.urlopen(req, timeout=90) as r:   # Google renvoie une redirection, suivie en GET
                j = json.loads(r.read().decode('utf-8'))
            if not j.get('ok'):
                raise RuntimeError('moteur Google : ' + str(j.get('erreur')))
            return j['resultat']
        except RuntimeError:
            raise
        except Exception:
            if i == essais - 1:
                raise
            time.sleep(5 * (i + 1))


# ---------------------------------------------------------------- boîte IMAP
class Boite:
    def __init__(self, imap):
        self.imap = imap
        self.dossiers = {}      # nom affiché -> nom IMAP
        self.speciaux = {}      # \Trash, \Junk -> nom IMAP
        typ, lignes = imap.list()
        for l in lignes or []:
            l = l.decode('utf-8', 'ignore') if isinstance(l, bytes) else str(l)
            m = re.match(r'\((?P<attr>[^)]*)\) (?:"[^"]*"|NIL) (?P<nom>.+)$', l)
            if not m:
                continue
            nom = m.group('nom').strip()
            if nom.startswith('"') and nom.endswith('"'):
                nom = nom[1:-1].replace('\\"', '"').replace('\\\\', '\\')
            self.dossiers[utf7_decoder(nom)] = nom
            for s in ('\\Trash', '\\Junk'):
                if s.lower() in m.group('attr').lower():
                    self.speciaux[s] = nom
        self.speciaux.setdefault('\\Trash', 'Trash')
        self.speciaux.setdefault('\\Junk', 'Bulk')
        capa = [c.decode() if isinstance(c, bytes) else str(c) for c in (getattr(imap, 'capabilities', ()) or ())]
        self.peut_move = 'MOVE' in [c.upper() for c in capa]

    @staticmethod
    def q(nom):
        return '"' + nom.replace('\\', '\\\\').replace('"', '\\"') + '"'

    def selectionner(self, nom):
        typ, d = self.imap.select(self.q(nom))
        if typ != 'OK':
            raise RuntimeError('dossier introuvable')
        typ, v = self.imap.response('UIDVALIDITY')
        return str((v or [b''])[0].decode() if v and isinstance(v[0], bytes) else (v or [''])[0])

    def uids(self, critere='ALL'):
        typ, d = self.imap.uid('SEARCH', None, critere)
        return [int(x) for x in (d[0] or b'').split()] if typ == 'OK' else []

    def entetes(self, uids):
        """{uid: (entêtes, bodystructure)}"""
        r = {}
        for i in range(0, len(uids), 50):
            lot = ','.join(str(u) for u in uids[i:i + 50])
            typ, d = self.imap.uid('FETCH', lot, '(UID FLAGS BODYSTRUCTURE BODY.PEEK[HEADER])')
            if typ != 'OK':
                continue
            courant = None
            for el in d:
                if isinstance(el, tuple):
                    courant = [el[0].decode('utf-8', 'ignore'), el[1]]
                    r.setdefault('_l', []).append(courant)
                elif isinstance(el, bytes) and courant is not None:
                    courant[0] += el.decode('utf-8', 'ignore')   # FLAGS / BODYSTRUCTURE envoyés après l'entête
            for meta, brut in r.pop('_l', []):
                m = re.search(r'UID (\d+)', meta)
                if m:
                    r[int(m.group(1))] = (brut, meta, '\\flagged' in meta.lower())
        return r

    def complet(self, uid):
        typ, d = self.imap.uid('FETCH', str(uid), '(BODY.PEEK[])')
        for el in d or []:
            if isinstance(el, tuple):
                return email.message_from_bytes(el[1])
        return None

    def deplacer(self, uids, nom_imap):
        if not uids:
            return
        lot = ','.join(str(u) for u in uids)
        if self.peut_move:
            typ, _ = self.imap.uid('MOVE', lot, self.q(nom_imap))
            if typ == 'OK':
                return
        typ, _ = self.imap.uid('COPY', lot, self.q(nom_imap))
        if typ != 'OK':
            raise RuntimeError('copie impossible')
        self.imap.uid('STORE', lot, '+FLAGS.SILENT', '(\\Deleted)')
        self.imap.expunge()

    def dossier(self, nom_affiche):
        if nom_affiche in self.dossiers:
            return self.dossiers[nom_affiche]
        nom = utf7_encoder(nom_affiche)
        self.imap.create(self.q(nom))
        self.dossiers[nom_affiche] = nom
        return nom

    def etoile(self, uid):
        self.imap.uid('STORE', str(uid), '+FLAGS.SILENT', '(\\Flagged)')


# ---------------------------------------------------------------- passage
def passage(imap, cfg, adresse):
    debut = time.time()
    sim = bool(cfg.get('simulation', True))
    regles = Regles(cfg)
    stats, evts = {}, []
    compter = lambda k, n=1: stats.__setitem__(k, stats.get(k, 0) + n)
    boite = Boite(imap)

    # 1. spam (comme pour Gmail : vidé même en simulation, si le réglage est actif)
    if cfg.get('vider_spam'):
        try:
            boite.selectionner(boite.speciaux['\\Junk'])
            u = boite.uids()
            if u:
                boite.deplacer(u, boite.speciaux['\\Trash']); compter('purge', len(u))
        except Exception as e:
            evts.append({'action': 'erreur', 'detail': 'spam : ' + type(e).__name__})

    validite = boite.selectionner('INBOX')
    tous = boite.uids()
    derniere = int(cfg.get('derniere_uid') or 0)
    if str(cfg.get('uidvalidity') or '') != validite or derniere == 0:
        derniere = tous[-PREMIER_LOT - 1] if len(tous) > PREMIER_LOT else 0
    nouveaux = [u for u in tous if u > derniere][:MAX_PAR_PASSAGE]

    # 2. purge : mails des expéditeurs de la liste encore dans la boîte (mode réel)
    if not sim and regles.purge:
        recents = [u for u in tous[-500:] if u not in nouveaux]
        a_jeter = []
        for uid, (brut, meta, etoile) in boite.entetes(recents).items():
            m = Mail(uid, brut, meta)
            if etoile or m.a_pdf() or regles.protege(m.adresse) or not regles.dans_purge(m.adresse):
                continue
            if RE_TRANSACTIONNEL.search(sans_accents(m.sujet)) or regles.garde_par_objet(m.sujet):
                continue
            a_jeter.append(uid)
        if a_jeter:
            boite.deplacer(a_jeter, boite.speciaux['\\Trash']); compter('purge', len(a_jeter))

    # 3. nouveaux mails
    def charger(mail):
        if mail.complet is None:
            mail.complet = boite.complet(mail.uid) or email.message_from_bytes(b'')

    corbeille, rangements = [], {}
    infos = boite.entetes(nouveaux)
    traite_jusqu = derniere
    for uid in nouveaux:
        if time.time() - debut > DUREE_MAX:
            break
        traite_jusqu = uid
        if uid not in infos:
            continue
        brut, meta, _ = infos[uid]
        try:
            m = Mail(uid, brut, meta)
            commun = {'fil': uid, 'expediteur': m.adresse, 'nom': m.nom, 'sujet': m.sujet}
            c = regles.consigne(m)
            if c and c.get('action') != 'garder':
                if not sim:
                    if c['action'] == 'corbeille':
                        corbeille.append(uid)
                    elif c['action'] == 'etoile':
                        boite.etoile(uid)
                    elif c.get('libelle'):
                        rangements.setdefault(c['libelle'], []).append(uid)
                compter('consigne'); evts.append(dict(commun, action='consigne', detail={'consigne': texte_consigne(c)}))
                continue
            if c:
                evts.append(dict(commun, action='consigne', detail={'consigne': texte_consigne(c)}))
            cat, det = regles.classer(m, charger, force_protege=bool(c))
            if cat == 'facture':
                if not sim:
                    rangements.setdefault('Factures', []).append(uid)
                compter('facture')
                evts.append(dict(commun, action='facture', date=m.date, pdfs=[] if sim else det['pdfs'],
                                 detail={'fichiers': [p['nom'] for p in det['pdfs']]}))
            elif cat == 'facture_portail':
                compter('facture_portail'); evts.append(dict(commun, action='facture_portail'))
            elif cat == 'pub':
                if not sim:
                    corbeille.append(uid)
                compter('pub'); evts.append(dict(commun, action='pub', detail={'score': det.get('score'), 'raisons': det.get('raisons')}))
            else:
                compter('autre'); evts.append(dict(commun, action='autre', detail={'libelle': ''}))
        except Exception as e:
            compter('erreur'); evts.append({'action': 'erreur', 'fil': uid, 'detail': 'mail : ' + type(e).__name__ + ' ' + str(e)[:200]})

    # les déplacements se font à la fin (les numéros UID restent valables pendant le passage)
    for lib, u in rangements.items():
        try:
            boite.deplacer(u, boite.dossier(lib))
        except Exception as e:
            compter('erreur'); evts.append({'action': 'erreur', 'detail': 'rangement : ' + type(e).__name__})
    if corbeille:
        boite.deplacer(corbeille, boite.speciaux['\\Trash'])

    if stats.get('purge'):
        evts.append({'action': 'purge', 'detail': {'nombre': stats['purge']}})
    evts.append({'action': 'passage', 'detail': stats})
    dossiers = sorted(d for d in boite.dossiers if d.upper() not in ('INBOX',) and d not in (
        utf7_decoder(boite.speciaux['\\Trash']), utf7_decoder(boite.speciaux['\\Junk'])))
    etat = {'uid': max(traite_jusqu, derniere), 'uidvalidity': validite, 'adresse': adresse}
    return stats, evts, etat, dossiers


def envoyer_rapport(url, cle, evts, etat, dossiers):
    # les PDF peuvent être lourds : on envoie par petits paquets
    paquet, taille = [], 0
    for e in evts:
        t = sum(len(p['contenu']) for p in e.get('pdfs') or [])
        if paquet and taille + t > 8 * 1024 * 1024:
            appel_google(url, cle, 'yahooRapport', {'evenements': paquet})
            paquet, taille = [], 0
        paquet.append(e); taille += t
    appel_google(url, cle, 'yahooRapport', {'evenements': paquet, 'etat': etat, 'dossiers': dossiers})


def main():
    adresse = os.environ.get('YAHOO_ADRESSE', '').strip()
    mdp = os.environ.get('YAHOO_MOT_DE_PASSE', '').replace(' ', '').strip()
    url = os.environ.get('TRIMAIL_URL', '').strip()
    cle = os.environ.get('TRIMAIL_CLE_YAHOO', '').strip()
    if not (adresse and mdp and url and cle):
        print('Secrets manquants : YAHOO_ADRESSE, YAHOO_MOT_DE_PASSE, TRIMAIL_URL, TRIMAIL_CLE_YAHOO')
        return 1
    cfg = appel_google(url, cle, 'yahooConfig')
    if cfg.get('pause'):
        print('Tri Yahoo en pause (appli).')
        return 0
    try:
        imap = imaplib.IMAP4_SSL(SERVEUR, 993, timeout=60)
        imap.login(adresse, mdp)
    except Exception as e:
        appel_google(url, cle, 'yahooRapport', {'evenements': [{'action': 'erreur',
                     'detail': 'connexion à Yahoo impossible (' + type(e).__name__ + ' : ' + str(e)[:200] + ') : vérifier le mot de passe d\'application'}]})
        # le message du serveur Yahoo ne contient pas l'adresse : on peut l'afficher
        print('Connexion Yahoo impossible :', type(e).__name__, re.sub(r'\S+@\S+', '[adresse]', str(e))[:200])
        return 1
    try:
        stats, evts, etat, dossiers = passage(imap, cfg, adresse)
    finally:
        try:
            imap.logout()
        except Exception:
            pass
    envoyer_rapport(url, cle, evts, etat, dossiers)
    print('Passage terminé :', json.dumps(stats), '(simulation)' if cfg.get('simulation', True) else '(réel)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
