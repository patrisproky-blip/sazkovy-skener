#!/usr/bin/env python3
"""
Sázkový skener – jádro aplikace (model, zdroje dat, webové rozhraní, aktualizace).

Běžně ho spouští launcher.py (okno aplikace). Pro vývoj jde spustit i samostatně:
    python app_core.py      ->  http://localhost:8000
Aktualizace tlačítkem fungují jen v aplikaci spuštěné přes launcher.py / SazkovySkener.exe.

Princip modelu:
  1. Z výsledků aktuální + minulé sezóny spočítá sílu útoku a obrany každého týmu
     (novější zápasy mají větší váhu).
  2. Poissonovým modelem (s Dixon-Coles korekcí) odhadne pravděpodobnosti
     1/X/2, Over/Under 2.5 a BTTS. U evropských pohárů vychází z Elo ratingu (ClubElo).
  3. Porovná je s kurzy sázkových kanceláří. Pokud pravděpodobnost × kurz > 1,
     jde o "value bet" (kladná očekávaná hodnota, EV).
"""
import csv
import difflib
import hashlib
import io
import json
import math
import os
import re
import secrets
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from datetime import datetime, date, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BASE = "https://www.football-data.co.uk"
APP_VERSION = "1.1.0"
DATA_DIR = os.environ.get("SAZKOVY_DATA") or os.path.dirname(os.path.abspath(__file__))
CACHE_DIR = os.path.join(DATA_DIR, "cache")
CONFIG_PATH = os.path.join(DATA_DIR, "config.json")
UPDATE_DIR = os.path.join(DATA_DIR, "core")
DEFAULT_UPDATE_URL = "https://raw.githubusercontent.com/patrisproky-blip/sazkovy-skener/main/version.json"
MAX_CODE_BYTES = 2_000_000
TOKEN = secrets.token_urlsafe(24)  # chrání API před cizími stránkami v prohlížeči
CACHE_TTL = 6 * 3600  # data se znovu stáhnou po 6 hodinách

LEAGUES = {
    "E0": "Anglie – Premier League",
    "E1": "Anglie – Championship",
    "D1": "Německo – Bundesliga",
    "D2": "Německo – 2. Bundesliga",
    "SP1": "Španělsko – La Liga",
    "SP2": "Španělsko – Segunda",
}

# Evropské poháry v The Odds API
CUPS = {
    "soccer_uefa_champs_league": "Liga mistrů",
    "soccer_uefa_europa_league": "Evropská liga",
    "soccer_uefa_europa_conference_league": "Konferenční liga",
}
ODDS_API = "https://api.the-odds-api.com/v4"
ODDS_TTL = 3 * 3600       # kurzy se cachují 3 hodiny (šetří limit zdarma)
ELO_HFA = 65              # výhoda domácího prostředí v Elo bodech
ELO_GOALS_PER_POINT = 0.0058  # rozdíl gólů na 1 bod Elo (nakalibrováno na Elo očekávání)
CUP_TOTAL_GOALS = 2.75
CUP_MARKET_WEIGHT = 0.5   # u pohárů víc věřit trhu (Elo model je hrubší)

# Parametry modelu
HALF_LIFE_DAYS = 200      # po kolika dnech klesne váha zápasu na polovinu
SHRINK_K = 5.0            # "pseudo-zápasy" stahující týmy k průměru ligy
RHO = -0.08               # Dixon-Coles korekce nízkých skóre
MARKET_WEIGHT = 0.30      # podíl tržní pravděpodobnosti v konečném odhadu (konzervativnost)
MIN_GAMES = 5             # minimum zápasů týmu, aby model dával smysl
SUSPICIOUS_EV = 0.20      # EV nad 20 % je podezřelé (model nejspíš něco neví)
MAX_GOALS = 10
CARD_LINES = (3.5, 4.5, 5.5)       # hranice pro Over/Under žlutých karet
CORNER_LINES = (8.5, 9.5, 10.5)    # hranice pro Over/Under rohů
# Zóny tabulky (orientační): first = počet míst "titul / přímý postup", mid = poslední příčka
# evropských pohárů / baráže o postup, rel = počet sestupových (a barážových) míst, second = druhá liga
ZONES = {
    "E0": {"first": 1, "mid": 7, "rel": 3, "second": False},
    "E1": {"first": 2, "mid": 6, "rel": 3, "second": True},
    "D1": {"first": 1, "mid": 6, "rel": 3, "second": False},
    "D2": {"first": 2, "mid": 3, "rel": 3, "second": True},
    "SP1": {"first": 1, "mid": 7, "rel": 3, "second": False},
    "SP2": {"first": 2, "mid": 6, "rel": 4, "second": True},
}


# ----------------------------------------------------------------- data ----
def fetch(url, ttl=CACHE_TTL):
    """Stáhne URL s cache na disku. Při chybě sítě použije starou cache."""
    os.makedirs(CACHE_DIR, exist_ok=True)
    path = os.path.join(CACHE_DIR, hashlib.md5(url.encode()).hexdigest() + ".csv")
    fresh = os.path.exists(path) and time.time() - os.path.getmtime(path) < ttl
    if not fresh:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (value-scanner)"})
            with urllib.request.urlopen(req, timeout=25) as r:
                data = r.read()
            with open(path, "wb") as f:
                f.write(data)
        except Exception as e:  # noqa
            print(f"[!] Nepodařilo se stáhnout {url.split('?')[0]}: {e}", file=sys.stderr)
            if not os.path.exists(path):
                return None
    with open(path, "rb") as f:
        raw = f.read()
    for enc in ("utf-8-sig", "latin-1"):
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            continue
    return None


def parse_date(s):
    s = (s or "").strip()
    for fmt in ("%d/%m/%Y", "%d/%m/%y"):
        try:
            return datetime.strptime(s, fmt).date()
        except ValueError:
            pass
    return None


def read_csv(text):
    if not text:
        return []
    return list(csv.DictReader(io.StringIO(text)))


def season_codes(today):
    start = today.year if today.month >= 7 else today.year - 1
    code = lambda y: f"{y % 100:02d}{(y + 1) % 100:02d}"
    return [code(start), code(start - 1)]  # aktuální, minulá


def _int(r, key):
    try:
        return int(float(r[key]))
    except (KeyError, TypeError, ValueError):
        return None


def load_results(div, today):
    matches = []
    codes = season_codes(today)
    for code in codes:
        rows = read_csv(fetch(f"{BASE}/mmz4281/{code}/{div}.csv"))
        for r in rows:
            d = parse_date(r.get("Date"))
            h, a = (r.get("HomeTeam") or "").strip(), (r.get("AwayTeam") or "").strip()
            try:
                hg, ag = int(r["FTHG"]), int(r["FTAG"])
            except (KeyError, TypeError, ValueError):
                continue
            if d and h and a and d <= today:
                matches.append({"date": d, "home": h, "away": a, "hg": hg, "ag": ag,
                                "hy": _int(r, "HY"), "ay": _int(r, "AY"),   # žluté karty
                                "hc": _int(r, "HC"), "ac": _int(r, "AC"),   # rohy
                                "cur": code == codes[0]})                   # aktuální sezóna
    matches.sort(key=lambda m: m["date"])
    return matches


# ---------------------------------------------------------------- model ----
def build_model(matches, today):
    if len(matches) < 30:
        return None
    sw = shg = sag = 0.0
    for m in matches:
        w = 0.5 ** ((today - m["date"]).days / HALF_LIFE_DAYS)
        m["w"] = w
        sw += w
        shg += w * m["hg"]
        sag += w * m["ag"]
    avg_h, avg_a = shg / sw, sag / sw
    avg_team = (avg_h + avg_a) / 2

    acc = {}
    hist = {}
    for m in matches:
        for team, gf, ga, home, yc, yca, co, coa in (
                (m["home"], m["hg"], m["ag"], True, m["hy"], m["ay"], m["hc"], m["ac"]),
                (m["away"], m["ag"], m["hg"], False, m["ay"], m["hy"], m["ac"], m["hc"])):
            t = acc.setdefault(team, {"w": 0.0, "gf": 0.0, "ga": 0.0, "n": 0})
            t["w"] += m["w"]
            t["gf"] += m["w"] * gf
            t["ga"] += m["w"] * ga
            t["n"] += 1
            hist.setdefault(team, []).append({"date": m["date"], "gf": gf, "ga": ga, "home": home,
                                              "yc": yc, "yca": yca, "cor": co, "cora": coa})

    att, deff, games = {}, {}, {}
    for team, t in acc.items():
        att[team] = ((t["gf"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team
        deff[team] = ((t["ga"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team
        games[team] = t["n"]
    return {"avg_h": avg_h, "avg_a": avg_a, "att": att, "def": deff, "games": games, "hist": hist,
            "cards": rate_model(matches, today, "hy", "ay"),
            "corners": rate_model(matches, today, "hc", "ac"),
            "table": build_table(matches)}


def poisson(k, lam):
    return math.exp(-lam) * lam ** k / math.factorial(k)


def score_matrix(lh, la):
    def tau(i, j):
        if i == 0 and j == 0:
            return 1 - lh * la * RHO
        if i == 0 and j == 1:
            return 1 + lh * RHO
        if i == 1 and j == 0:
            return 1 + la * RHO
        if i == 1 and j == 1:
            return 1 - RHO
        return 1.0

    m = [[poisson(i, lh) * poisson(j, la) * tau(i, j) for j in range(MAX_GOALS + 1)] for i in range(MAX_GOALS + 1)]
    s = sum(map(sum, m))
    return [[v / s for v in row] for row in m]


def rate_model(matches, today, fh, fa):
    """Síla týmů pro libovolný počet (karty, rohy): kolik jich tým způsobuje a kolik jich mají soupeři proti němu."""
    rows = [m for m in matches if m.get(fh) is not None and m.get(fa) is not None]
    if len(rows) < 30:
        return None
    sw = sh = sa = 0.0
    for m in rows:
        w = 0.5 ** ((today - m["date"]).days / HALF_LIFE_DAYS)
        m["_w"] = w
        sw += w
        sh += w * m[fh]
        sa += w * m[fa]
    avg_h, avg_a = sh / sw, sa / sw
    avg_team = (avg_h + avg_a) / 2
    if avg_team <= 0:
        return None
    acc = {}
    for m in rows:
        for team, own, opp in ((m["home"], m[fh], m[fa]), (m["away"], m[fa], m[fh])):
            t = acc.setdefault(team, {"w": 0.0, "own": 0.0, "opp": 0.0})
            t["w"] += m["_w"]
            t["own"] += m["_w"] * own
            t["opp"] += m["_w"] * opp
    own_f = {k: ((t["own"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team for k, t in acc.items()}
    opp_f = {k: ((t["opp"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team for k, t in acc.items()}
    return {"avg_h": avg_h, "avg_a": avg_a, "for": own_f, "against": opp_f}


def poisson_over(mean, line):
    """P(X > line) pro Poissonovo rozdělení (line je např. 3.5)."""
    k = int(line)
    cdf = sum(poisson(i, mean) for i in range(k + 1))
    return max(0.0, min(1.0, 1 - cdf))


def count_markets(model, home, away):
    """Trhy na žluté karty a rohy + očekávané počty. Vrací (seznam trhů, očekávané počty)."""
    out, means = [], {}
    for key, lines, tag, name in (("cards", CARD_LINES, "yc", "Žluté karty"),
                                  ("corners", CORNER_LINES, "co", "Rohy")):
        rm = model.get(key)
        if not rm or home not in rm["for"] or away not in rm["for"]:
            continue
        mean = (rm["avg_h"] * rm["for"][home] * rm["against"][away]
                + rm["avg_a"] * rm["for"][away] * rm["against"][home])
        means[key] = mean
        for line in lines:
            po = poisson_over(mean, line)
            out.append((f"{tag}_over{line}", f"{name}: Over {line}", name, po))
            out.append((f"{tag}_under{line}", f"{name}: Under {line}", name, 1 - po))
    return out, means


def build_table(matches):
    """Tabulka aktuální sezóny z odehraných zápasů."""
    rows = {}
    for m in matches:
        if not m.get("cur"):
            continue
        for team, gf, ga in ((m["home"], m["hg"], m["ag"]), (m["away"], m["ag"], m["hg"])):
            r = rows.setdefault(team, {"p": 0, "pts": 0, "gf": 0, "ga": 0})
            r["p"] += 1
            r["gf"] += gf
            r["ga"] += ga
            r["pts"] += 3 if gf > ga else (1 if gf == ga else 0)
    order = sorted(rows, key=lambda k: (-rows[k]["pts"], -(rows[k]["gf"] - rows[k]["ga"]), -rows[k]["gf"], k))
    for i, k in enumerate(order, 1):
        rows[k]["rank"] = i
    return {"rows": rows, "order": order}


def motivation(table, team, div):
    """Orientační odhad motivace z pozice v tabulce (nezná zranění, rotace ani jiné cíle klubu)."""
    z = ZONES.get(div)
    if not table or not z or team not in table["rows"]:
        return None
    rows, order = table["rows"], table["order"]
    n = len(order)
    r = rows[team]
    p, g, rank = r["pts"], r["p"], r["rank"]
    pts = lambda k: rows[order[min(max(k, 1), n) - 1]]["pts"]
    remaining = max(2 * (n - 1) - g, 0)
    gap_leader = pts(1) - p
    gap_first = pts(z["first"]) - p
    gap_europe = p - pts(z["mid"])
    gap_safe = p - pts(n - z["rel"])

    parts = [f"{rank}. místo z {n}, {p} b. po {g} zápasech"]
    parts.append("vede tabulku" if rank == 1 else f"{gap_leader} b. za lídrem")
    parts.append("na hranici záchrany" if gap_safe == 0
                 else f"{abs(gap_safe)} b. {'nad' if gap_safe > 0 else 'pod'} hranicí záchrany")
    parts.append(f"zbývá {remaining} zápasů")
    detail = " · ".join(parts)

    if g < 6:
        return {"label": "Začátek sezóny, tabulka zatím nevypovídá", "level": None, "detail": detail}
    thr = 6 if z["first"] == 1 else 4
    if rank <= z["first"] + 2 and gap_first <= thr:
        label = "Boj o přímý postup" if z["second"] else "Boj o titul"
        return {"label": label, "level": "vysoká", "detail": detail}
    if gap_safe <= 4 and rank >= n - z["rel"] - 2:
        if gap_safe <= -8:
            return {"label": "Hluboko v sestupové zóně, záchrana je daleko", "level": "střední", "detail": detail}
        return {"label": "Boj o záchranu", "level": "vysoká", "detail": detail}
    if z["first"] < rank <= z["mid"] + 2 and abs(gap_europe) <= 4:
        label = "Boj o baráž o postup" if z["second"] else "Boj o evropské poháry"
        return {"label": label, "level": "vysoká" if abs(gap_europe) <= 2 else "střední", "detail": detail}
    if rank <= z["first"]:
        return {"label": "Vede s náskokem, motivace udržet pozici", "level": "střední", "detail": detail}
    return {"label": "Střed tabulky, bez velkého tlaku", "level": "nízká", "detail": detail}


def pred_from_xg(lh, la):
    m = score_matrix(lh, la)
    p = dict.fromkeys(("home", "draw", "away", "over15", "over25", "over35", "btts_yes"), 0.0)
    for i, row in enumerate(m):
        for j, v in enumerate(row):
            if i > j:
                p["home"] += v
            elif i == j:
                p["draw"] += v
            else:
                p["away"] += v
            t = i + j
            if t >= 2:
                p["over15"] += v
            if t >= 3:
                p["over25"] += v
            if t >= 4:
                p["over35"] += v
            if i > 0 and j > 0:
                p["btts_yes"] += v
    for line in ("15", "25", "35"):
        p["under" + line] = 1 - p["over" + line]
    p["btts_no"] = 1 - p["btts_yes"]
    p["dc1x"] = p["home"] + p["draw"]
    p["dcx2"] = p["draw"] + p["away"]
    p["dc12"] = p["home"] + p["away"]
    return {"xg": (lh, la), "p": p, "extra": [], "counts": {}}


def predict(model, home, away):
    if home not in model["att"] or away not in model["att"]:
        return None
    if model["games"][home] < MIN_GAMES or model["games"][away] < MIN_GAMES:
        return None
    lh = model["avg_h"] * model["att"][home] * model["def"][away]
    la = model["avg_a"] * model["att"][away] * model["def"][home]
    pred = pred_from_xg(lh, la)
    pred["extra"], pred["counts"] = count_markets(model, home, away)
    return pred


def _avg(vals):
    vals = [v for v in vals if v is not None]
    return round(sum(vals) / len(vals), 2) if vals else None


def team_stats(model, team, target=None):
    h = model["hist"].get(team, [])
    last5, last10 = h[-5:], h[-10:]
    form = ""
    for x in last5:
        form += "V" if x["gf"] > x["ga"] else ("R" if x["gf"] == x["ga"] else "P")
    n10 = max(len(last10), 1)
    pct = lambda cond: round(sum(1 for x in last10 if cond(x)) / n10, 2)
    return {
        "form": form,
        "points5": sum(3 if x["gf"] > x["ga"] else (1 if x["gf"] == x["ga"] else 0) for x in last5),
        "gf10": _avg([x["gf"] for x in last10]),
        "ga10": _avg([x["ga"] for x in last10]),
        "cs10": pct(lambda x: x["ga"] == 0),
        "fts10": pct(lambda x: x["gf"] == 0),
        "over25_10": pct(lambda x: x["gf"] + x["ga"] >= 3),
        "btts10": pct(lambda x: x["gf"] > 0 and x["ga"] > 0),
        "yc10": _avg([x["yc"] for x in last10]),
        "yca10": _avg([x["yca"] for x in last10]),
        "cor10": _avg([x["cor"] for x in last10]),
        "cora10": _avg([x["cora"] for x in last10]),
        "rest_days": (target - h[-1]["date"]).days if (h and target) else None,
        "games": len(h),
        "n10": len(last10),
    }


# ---------------------------------------------------------------- kurzy ----
def _f(v):
    try:
        x = float(v)
        return x if x > 1.0 else None
    except (TypeError, ValueError):
        return None


def get_1x2(row):
    for pre in ("Avg", "BbAv", "B365", "PS", "P"):
        h, d, a = _f(row.get(pre + "H")), _f(row.get(pre + "D")), _f(row.get(pre + "A"))
        if h and d and a:
            return {"home": h, "draw": d, "away": a}
    return None


def get_ou(row):
    for pre in ("Avg", "BbAv", "B365", "P"):
        o, u = _f(row.get(pre + ">2.5")), _f(row.get(pre + "<2.5"))
        if o and u:
            return {"over25": o, "under25": u}
    return None


def fair_probs(odds):
    inv = {k: 1 / v for k, v in odds.items()}
    s = sum(inv.values())
    return {k: v / s for k, v in inv.items()}


MARKETS = [  # (klíč, popis, skupina)
    ("home", "Výhra domácích (1)", "Výsledek"),
    ("draw", "Remíza (X)", "Výsledek"),
    ("away", "Výhra hostů (2)", "Výsledek"),
    ("dc1x", "Domácí neprohrají (1X)", "Výsledek"),
    ("dcx2", "Hosté neprohrají (X2)", "Výsledek"),
    ("dc12", "Nebude remíza (12)", "Výsledek"),
    ("over15", "Over 1.5 gólu", "Góly"),
    ("under15", "Under 1.5 gólu", "Góly"),
    ("over25", "Over 2.5 gólu", "Góly"),
    ("under25", "Under 2.5 gólu", "Góly"),
    ("over35", "Over 3.5 gólu", "Góly"),
    ("under35", "Under 3.5 gólu", "Góly"),
    ("btts_yes", "Oba týmy skórují", "Góly"),
    ("btts_no", "Aspoň jeden neskóruje", "Góly"),
]
LABELS = {k: label for k, label, _ in MARKETS}


def evaluate(pred, row, mw=MARKET_WEIGHT):
    odds = {}
    o1 = get_1x2(row)
    ou = get_ou(row)
    if o1:
        odds.update(o1)
    if ou:
        odds.update(ou)

    fair = {}
    if o1:
        fair.update(fair_probs(o1))
    if ou:
        fair.update(fair_probs(ou))

    items = [(k, label, group, pred["p"][k]) for k, label, group in MARKETS] + list(pred.get("extra", []))
    markets = []
    for key, label, group, prob in items:
        item = {"key": key, "label": label, "group": group, "model": round(prob, 4), "odds": None,
                "market": None, "ev": None, "stake": None, "suspicious": False,
                "fair": round(1 / prob, 2) if prob > 0.001 else None}
        if key in odds:
            used = prob
            if key in fair:
                used = (1 - mw) * prob + mw * fair[key]
            o = odds[key]
            ev = used * o - 1
            kelly = max(0.0, ev / (o - 1))
            item.update({
                "odds": round(o, 2),
                "market": round(fair.get(key, 0), 4),
                "used": round(used, 4),
                "ev": round(ev, 4),
                "stake": round(min(3.0, 25 * kelly), 1),  # čtvrtinový Kelly, max 3 % banku
                "suspicious": ev > SUSPICIOUS_EV,
            })
        markets.append(item)
    return markets


# ------------------------------------------------------- evropské poháry ----
_STOP = {"fc", "cf", "sc", "ac", "as", "afc", "ssc", "sk", "fk", "bk", "kv", "rsc", "ud", "cd", "sv", "vfb", "vfl", "tsg"}
ALIASES = {
    "manchester city": "Man City", "manchester united": "Man United",
    "paris saint germain": "Paris SG", "inter milan": "Inter", "internazionale": "Inter",
    "atletico madrid": "Atletico", "bayern munich": "Bayern", "borussia dortmund": "Dortmund",
    "bayer leverkusen": "Leverkusen", "eintracht frankfurt": "Frankfurt",
    "sporting lisbon": "Sporting", "sporting cp": "Sporting", "red bull salzburg": "Salzburg",
    "fc copenhagen": "Kobenhavn", "copenhagen": "Kobenhavn", "slavia prague": "Slavia Praha",
    "sparta prague": "Sparta Praha", "viktoria plzen": "Plzen", "tottenham hotspur": "Tottenham",
    "newcastle united": "Newcastle", "brighton and hove albion": "Brighton", "west ham united": "West Ham",
    "wolverhampton wanderers": "Wolves", "nottingham forest": "Forest", "athletic bilbao": "Athletic",
    "real sociedad": "Sociedad", "real betis": "Betis", "borussia monchengladbach": "Gladbach",
    "olympique lyonnais": "Lyon", "olympique marseille": "Marseille", "psv eindhoven": "PSV",
    "sl benfica": "Benfica", "shakhtar donetsk": "Shakhtar", "dynamo kyiv": "Dynamo Kyiv",
    "crvena zvezda": "Crvena Zvezda", "red star belgrade": "Crvena Zvezda", "club brugge kv": "Club Brugge",
    "union saint gilloise": "St Gilloise", "olympiakos piraeus": "Olympiakos", "ferencvarosi tc": "Ferencvaros",
    "qarabag": "Qarabag", "bodo glimt": "Bodo/Glimt", "fk bodo glimt": "Bodo/Glimt",
}


def norm_name(name):
    s_ = unicodedata.normalize("NFKD", name or "").encode("ascii", "ignore").decode().lower()
    s_ = re.sub(r"[^a-z0-9 ]+", " ", s_)
    return " ".join(w for w in s_.split() if w not in _STOP)


def odds_api_key():
    key = os.environ.get("ODDS_API_KEY", "").strip()
    if not key:
        key = str(load_config().get("odds_api_key", "")).strip()
    return key


def prague_dt(utc_dt):
    """UTC (naive) -> pražský čas (CET/CEST), bez závislosti na tzdata."""
    def last_sunday(year, month):
        d = date(year, month, 31)
        while d.weekday() != 6:
            d -= timedelta(days=1)
        return d
    y = utc_dt.year
    start = datetime(y, 3, last_sunday(y, 3).day, 1, 0)
    end = datetime(y, 10, last_sunday(y, 10).day, 1, 0)
    return utc_dt + timedelta(hours=2 if start <= utc_dt < end else 1)


def load_elo(today):
    text = None
    for u in (f"http://api.clubelo.com/{today.isoformat()}", f"https://api.clubelo.com/{today.isoformat()}"):
        text = fetch(u)
        if text:
            break
    elo = {}
    for r in read_csv(text):
        try:
            elo[norm_name(r["Club"])] = (r["Club"], float(r["Elo"]))
        except (KeyError, TypeError, ValueError):
            continue
    return elo


def find_elo(elo, name):
    n = norm_name(name)
    if n in ALIASES:
        n = norm_name(ALIASES[n])
    if n in elo:
        return elo[n]
    toks = set(n.split())
    cands = [k for k in elo if k and set(k.split()) <= toks]
    if cands:
        best = max(len(k.split()) for k in cands)
        top = [k for k in cands if len(k.split()) == best]
        if len(top) == 1:
            return elo[top[0]]
    close = difflib.get_close_matches(n, list(elo), n=1, cutoff=0.85)
    return elo[close[0]] if close else None


def predict_elo(eh, ea):
    dr = eh + ELO_HFA - ea
    sup = ELO_GOALS_PER_POINT * dr
    lh = max(0.15, (CUP_TOTAL_GOALS + sup) / 2)
    la = max(0.15, (CUP_TOTAL_GOALS - sup) / 2)
    return pred_from_xg(lh, la)


def cup_events(sport, api_key):
    url = (f"{ODDS_API}/sports/{sport}/odds?regions=eu&markets=h2h,totals&oddsFormat=decimal"
           f"&dateFormat=iso&apiKey={urllib.parse.quote(api_key)}")
    text = fetch(url, ttl=ODDS_TTL)
    try:
        return json.loads(text) if text else None
    except ValueError:
        return None


def odds_row(ev):
    """Průměr kurzů přes sázkovky -> řádek ve stejném formátu jako football-data (AvgH...)."""
    acc = {}
    for b in ev.get("bookmakers", []):
        for mk in b.get("markets", []):
            for o in mk.get("outcomes", []):
                try:
                    price = float(o["price"])
                except (KeyError, TypeError, ValueError):
                    continue
                if mk.get("key") == "h2h":
                    k = "AvgH" if o.get("name") == ev.get("home_team") else (
                        "AvgA" if o.get("name") == ev.get("away_team") else "AvgD")
                elif mk.get("key") == "totals" and abs(float(o.get("point", 0)) - 2.5) < 1e-9:
                    k = "Avg>2.5" if o.get("name") == "Over" else "Avg<2.5"
                else:
                    continue
                acc.setdefault(k, []).append(price)
    return {k: sum(v) / len(v) for k, v in acc.items()}


def market_only(row):
    """Když tým nemá Elo rating: jen kurzy a pravděpodobnosti trhu bez marže."""
    o1, ou = get_1x2(row), get_ou(row)
    odds = dict(o1 or {})
    odds.update(ou or {})
    fair = {}
    if o1:
        fair.update(fair_probs(o1))
    if ou:
        fair.update(fair_probs(ou))
    return [{"key": k, "label": LABELS[k], "group": "Výsledek" if k in ("home", "draw", "away") else "Góly",
             "model": round(fair[k], 4), "odds": round(odds[k], 2), "market": round(fair[k], 4),
             "fair": round(1 / fair[k], 2), "ev": None, "stake": None, "suspicious": False}
            for k in ("home", "draw", "away", "over25", "under25") if k in odds]


def cup_matches(target, today):
    key = odds_api_key()
    if not key:
        return [], 0, ["Evropské poháry: chybí klíč k The Odds API (zdarma na the-odds-api.com). "
                       "Vlož ho v Nastavení (⚙) nahoře."]
    out, skipped, notes = [], 0, []
    elo = None
    no_elo = 0
    for sport, name in CUPS.items():
        events = cup_events(sport, key)
        if events is None:
            notes.append(f"{name}: nepodařilo se načíst kurzy (zkontroluj klíč a limit požadavků).")
            continue
        for ev in events:
            try:
                utc = datetime.strptime(ev["commence_time"], "%Y-%m-%dT%H:%M:%SZ")
            except (KeyError, ValueError):
                continue
            loc = prague_dt(utc)
            if loc.date() != target:
                continue
            row = odds_row(ev)
            if not get_1x2(row):
                skipped += 1
                continue
            if elo is None:
                elo = load_elo(today)
            h, a = ev.get("home_team", ""), ev.get("away_team", "")
            eh, ea = find_elo(elo, h), find_elo(elo, a)
            item = {"league": name, "time": loc.strftime("%H:%M"), "home": h, "away": a,
                    "has_odds": True, "stats": None, "approx": True}
            if eh and ea:
                pred = predict_elo(eh[1], ea[1])
                markets = []
                for x in evaluate(pred, row, CUP_MARKET_WEIGHT):
                    # Elo model nezná počet gólů ani karty -> u pohárů jen výsledek a Over/Under 2.5 z trhu
                    if x["key"] not in ("home", "draw", "away", "over25", "under25"):
                        continue
                    if x["key"] in ("over25", "under25"):
                        if x["market"] is None:
                            continue
                        x.update({"model": x["market"], "ev": None, "stake": None, "suspicious": False})
                    markets.append(x)
                item.update({"xg": [round(pred["xg"][0], 2), round(pred["xg"][1], 2)],
                             "markets": markets,
                             "elo": [round(eh[1]), round(ea[1])]})
            else:
                no_elo += 1
                item.update({"xg": None, "elo": None, "market_only": True, "markets": market_only(row)})
            out.append(item)
    if no_elo:
        notes.append(f"{no_elo} pohárových zápasů nemá Elo rating (název týmu se nepodařilo spárovat), "
                     "zobrazeny jsou jen kurzy.")
    return out, skipped, notes


# ------------------------------------------------------------- hlavní API ---
_models = {}
_lock = threading.Lock()


def get_model(div, today):
    key = (div, today.isoformat())
    with _lock:
        if key not in _models:
            _models[key] = build_model(load_results(div, today), today)
        return _models[key]


def local_time(d, t):
    try:
        dt = datetime.strptime(f"{d.isoformat()} {t}", "%Y-%m-%d %H:%M") + timedelta(hours=1)
        return dt.strftime("%H:%M")  # zdroj uvádí britský čas, CET = +1 h
    except (ValueError, TypeError):
        return t or ""


def tips_for(target):
    today = date.today()
    notes, out, avail = [], [], []
    skipped = 0

    fixtures = read_csv(fetch(f"{BASE}/fixtures.csv"))
    if not fixtures:
        notes.append("Nepodařilo se stáhnout seznam ligových zápasů z football-data.co.uk. "
                     "Zkontroluj připojení k internetu.")
    else:
        avail = sorted({parse_date(r.get("Date")) for r in fixtures if parse_date(r.get("Date"))})
        day_rows = [r for r in fixtures if parse_date(r.get("Date")) == target and r.get("Div") in LEAGUES]
        for r in day_rows:
            div = r["Div"]
            model = get_model(div, today)
            home, away = r["HomeTeam"].strip(), r["AwayTeam"].strip()
            pred = predict(model, home, away) if model else None
            if not pred:
                skipped += 1
                continue
            out.append({
                "league": LEAGUES[div],
                "time": local_time(target, r.get("Time")),
                "home": home,
                "away": away,
                "xg": [round(pred["xg"][0], 2), round(pred["xg"][1], 2)],
                "markets": evaluate(pred, r),
                "has_odds": bool(get_1x2(r) or get_ou(r)),
                "counts": {k: round(v, 1) for k, v in pred.get("counts", {}).items()},
                "stats": {"home": team_stats(model, home, target), "away": team_stats(model, away, target)},
                "motivation": {"home": motivation(model.get("table"), home, div),
                               "away": motivation(model.get("table"), away, div)},
            })

    cup_out, cup_skipped, cup_notes = cup_matches(target, today)
    out += cup_out
    skipped += cup_skipped
    notes += cup_notes

    out.sort(key=lambda m: m["time"])
    order = list(LEAGUES.values()) + list(CUPS.values())
    res = {"matches": out, "skipped": skipped, "date": target.isoformat(), "notes": notes,
           "competitions": [c for c in order if any(m["league"] == c for m in out)]}
    if not out:
        res["message"] = "Pro tento den nejsou ve zdrojích žádné zápasy z podporovaných soutěží."
        res["available_dates"] = [d.isoformat() for d in avail if d >= today][:14]
    return res


# ------------------------------------------------- nastavení a aktualizace ----
class UpdateError(Exception):
    pass


def load_config():
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            cfg = json.load(f)
        return cfg if isinstance(cfg, dict) else {}
    except (OSError, ValueError):
        return {}


def save_config(cfg):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = CONFIG_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)
    os.replace(tmp, CONFIG_PATH)


def parse_version(v):
    if not isinstance(v, str) or not re.fullmatch(r"\d+(\.\d+){0,3}", v):
        raise UpdateError("Neplatné číslo verze v aktualizaci.")
    return tuple(int(x) for x in v.split("."))


class _HttpsOnly(urllib.request.HTTPRedirectHandler):
    """Nepustí přesměrování z HTTPS na nešifrované HTTP."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not newurl.lower().startswith("https://"):
            raise urllib.error.HTTPError(newurl, code, "přesměrování na HTTP je zakázáno", headers, fp)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _https_get(url, max_bytes):
    if not isinstance(url, str) or not url.lower().startswith("https://"):
        raise UpdateError("Adresa aktualizací musí začínat https://")
    opener = urllib.request.build_opener(_HttpsOnly)
    req = urllib.request.Request(url, headers={"User-Agent": f"SazkovySkener/{APP_VERSION}",
                                               "Cache-Control": "no-cache"})
    try:
        with opener.open(req, timeout=20) as r:
            data = r.read(max_bytes + 1)
    except (urllib.error.URLError, OSError) as e:
        raise UpdateError(f"Nepodařilo se spojit se serverem aktualizací: {e}")
    if len(data) > max_bytes:
        raise UpdateError("Stažený soubor je příliš velký.")
    return data


def fetch_manifest():
    url = str(load_config().get("update_url", "")).strip() or DEFAULT_UPDATE_URL
    if not url:
        raise UpdateError("Nejdřív vyplň adresu aktualizací v Nastavení (⚙).")
    try:
        m = json.loads(_https_get(url, 20_000).decode("utf-8"))
    except (ValueError, UnicodeDecodeError):
        raise UpdateError("Soubor version.json je poškozený.")
    if not isinstance(m, dict):
        raise UpdateError("Soubor version.json je poškozený.")
    parse_version(m.get("version"))
    if not re.fullmatch(r"[0-9a-fA-F]{64}", str(m.get("sha256", ""))):
        raise UpdateError("Ve version.json chybí platný kontrolní součet (sha256).")
    if not str(m.get("url", "")).lower().startswith("https://"):
        raise UpdateError("Ve version.json chybí platná https adresa souboru.")
    m["sha256"] = m["sha256"].lower()
    return m


def check_update():
    m = fetch_manifest()
    return {"current": APP_VERSION, "latest": m["version"],
            "available": parse_version(m["version"]) > parse_version(APP_VERSION),
            "notes": str(m.get("notes", ""))[:300]}


def install_update():
    """Stáhne novou verzi jádra, ověří ji a uloží do složky s daty. Vrátí číslo verze."""
    m = fetch_manifest()
    if parse_version(m["version"]) <= parse_version(APP_VERSION):
        raise UpdateError("Už máš nejnovější verzi.")
    code = _https_get(m["url"], MAX_CODE_BYTES)
    if hashlib.sha256(code).hexdigest() != m["sha256"]:
        raise UpdateError("Kontrolní součet stažené aktualizace nesedí, aktualizace byla zamítnuta.")
    try:
        text = code.decode("utf-8")
        compile(text, "app_core.py", "exec")
    except (UnicodeDecodeError, SyntaxError, ValueError):
        raise UpdateError("Stažený soubor není platný program, aktualizace byla zamítnuta.")
    mv = re.search(r'^APP_VERSION\s*=\s*"([0-9.]+)"', text, re.M)
    if not mv or mv.group(1) != m["version"]:
        raise UpdateError("Verze uvnitř souboru nesedí s oznámenou verzí, aktualizace byla zamítnuta.")
    os.makedirs(UPDATE_DIR, exist_ok=True)
    target = os.path.join(UPDATE_DIR, "app_core.py")
    tmp = target + ".new"
    with open(tmp, "wb") as f:
        f.write(code)
    if os.path.exists(target):
        os.replace(target, target + ".prev")  # záloha pro případ, že by nová verze nešla spustit
    os.replace(tmp, target)
    return m["version"]


# ------------------------------------------------------------------ web ----
HTML = r"""<!doctype html>
<html lang="cs">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Sázkový skener</title>
<style>
  :root{--bg:#0f1419;--card:#18202a;--line:#263241;--txt:#e6edf3;--mut:#8b9bb0;--ok:#2ecc71;--warn:#f5a623;--bad:#e5534b;--acc:#4c9aff}
  *{box-sizing:border-box}
  body{margin:0;background:var(--bg);color:var(--txt);font:15px/1.45 system-ui,-apple-system,Segoe UI,Roboto,sans-serif}
  .wrap{max-width:980px;margin:0 auto;padding:16px}
  h1{font-size:22px;margin:4px 0 2px}
  .sub{color:var(--mut);margin-bottom:14px}
  .bar{display:flex;flex-wrap:wrap;gap:8px;align-items:center;background:var(--card);border:1px solid var(--line);border-radius:12px;padding:12px;margin-bottom:12px}
  input,select,button{background:#0f1419;color:var(--txt);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font:inherit}
  button{cursor:pointer}
  button.primary{background:var(--acc);border-color:var(--acc);color:#fff;font-weight:600}
  label{color:var(--mut);display:flex;gap:6px;align-items:center}
  .card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px;margin-bottom:12px}
  .head{display:flex;justify-content:space-between;color:var(--mut);font-size:13px}
  .teams{font-size:18px;font-weight:700;margin:4px 0 8px}
  .xg{color:var(--mut);font-size:13px;margin-bottom:8px}
  .bars{display:flex;height:22px;border-radius:6px;overflow:hidden;font-size:12px;margin-bottom:10px}
  .bars div{display:flex;align-items:center;justify-content:center;color:#fff;min-width:0;overflow:hidden}
  .b1{background:#3b82f6}.bx{background:#6b7280}.b2{background:#ef4444}
  .tw{overflow-x:auto}
  table{width:100%;border-collapse:collapse;font-size:13px}
  th{color:var(--mut);font-weight:500;text-align:right;padding:4px 6px;font-size:12px;white-space:nowrap}
  td{padding:5px 6px;text-align:right;border-top:1px solid var(--line);white-space:nowrap}
  th:first-child,td:first-child{text-align:left}
  tr.grp td{text-align:left;color:var(--acc);font-weight:600;border-top:2px solid var(--line);padding-top:10px}
  .pos{color:var(--ok);font-weight:700}.neg{color:var(--mut)}
  .tag{display:inline-block;padding:2px 8px;border-radius:999px;font-size:12px;margin:0 6px 6px 0}
  .tag.v{background:rgba(46,204,113,.15);color:var(--ok);border:1px solid rgba(46,204,113,.4)}
  .tag.s{background:rgba(245,166,35,.15);color:var(--warn);border:1px solid rgba(245,166,35,.4)}
  .stats{display:grid;grid-template-columns:1fr 1fr;gap:12px;margin:10px 0 4px;font-size:13px}
  @media (max-width:640px){.stats{grid-template-columns:1fr}}
  .tb{background:#121922;border:1px solid var(--line);border-radius:10px;padding:10px}
  .tb h4{margin:0 0 6px;font-size:14px}
  .tb div{color:var(--mut);margin-bottom:2px}
  .tb b{color:var(--txt)}
  .mot{margin-top:8px;padding-top:8px;border-top:1px dashed var(--line);color:var(--txt)}
  .lv{display:inline-block;padding:1px 8px;border-radius:999px;font-size:12px;margin-right:6px}
  .lv-hi{background:rgba(46,204,113,.15);color:var(--ok);border:1px solid rgba(46,204,113,.4)}
  .lv-mid{background:rgba(245,166,35,.15);color:var(--warn);border:1px solid rgba(245,166,35,.4)}
  .lv-lo{background:rgba(139,155,176,.15);color:var(--mut);border:1px solid var(--line)}
  .f{display:inline-block;width:18px;height:18px;border-radius:4px;text-align:center;line-height:18px;font-size:11px;color:#fff;margin-right:2px}
  .fV{background:#22a05a}.fR{background:#6b7280}.fP{background:#c0392b}
  details{margin-top:8px}summary{cursor:pointer;color:var(--acc);font-size:13px}
  .msg{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px;color:var(--mut);margin-bottom:12px}
  .foot{color:var(--mut);font-size:12px;margin:18px 0}
  .dates button{margin:4px 4px 0 0}
  .top{display:flex;justify-content:space-between;align-items:flex-start;gap:10px;flex-wrap:wrap}
  .topbtns{display:flex;gap:8px;align-items:center;padding-top:4px}
  .ver{color:var(--mut);font-size:13px}
  #upd{margin-bottom:12px}
  #upd button{margin-left:8px}
  .row{display:block;margin-bottom:10px;color:var(--mut)}
  .row input{display:block;width:100%;margin-top:4px}
  .tabs{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:12px}
  .tab{border-radius:999px;padding:6px 12px;font-size:14px}
  .tab.on{background:var(--acc);border-color:var(--acc);color:#fff;font-weight:600}
  .cnt{opacity:.8;font-size:12px;margin-left:4px}
  .dot{color:var(--ok);font-size:12px;margin-left:4px}
  .oddin{width:72px;padding:3px 6px;text-align:right}
  .hint{color:var(--mut);font-size:12px;margin-top:6px}
</style>
</head>
<body>
<div class="wrap">
  <div class="top">
    <div>
      <h1>⚽ Sázkový skener</h1>
      <div class="sub">Statistický model vs. kurzy sázkových kanceláří</div>
    </div>
    <div class="topbtns">
      <span id="ver" class="ver"></span>
      <button onclick="toggleSettings()">⚙ Nastavení</button>
      <button onclick="checkUpdate()">⟳ Aktualizovat</button>
    </div>
  </div>

  <div id="upd" class="msg" style="display:none"></div>
  <div id="settings" class="card" style="display:none">
    <label class="row">Klíč The Odds API (pro Ligu mistrů, Evropskou a Konferenční ligu)
      <input type="password" id="oddsKey" autocomplete="off"></label>
    <label class="row">Adresa aktualizací (odkaz na version.json)
      <input type="text" id="updUrl" placeholder="https://raw.githubusercontent.com/…/version.json"></label>
    <button class="primary" onclick="saveSettings()">Uložit</button> <span id="setMsg" class="ver"></span>
  </div>

  <div class="bar">
    <input type="date" id="date">
    <button onclick="setDay(0)">Dnes</button>
    <button onclick="setDay(1)">Zítra</button>
    <label>Min. EV
      <select id="minEdge" onchange="render()">
        <option value="0">0 %</option>
        <option value="0.03" selected>3 %</option>
        <option value="0.05">5 %</option>
        <option value="0.08">8 %</option>
      </select>
    </label>
    <label>Řadit
      <select id="sortBy" onchange="render()">
        <option value="best">podle nejlepšího tipu</option>
        <option value="time">podle času</option>
      </select>
    </label>
    <label><input type="checkbox" id="onlyTips" onchange="render()"> jen zápasy s tipem</label>
    <button class="primary" onclick="load()">Najít příležitosti</button>
  </div>

  <div id="status" class="msg" style="display:none"></div>
  <div id="tabs" class="tabs"></div>
  <div id="list"></div>

  <div class="foot">
    Model je jednoduchý odhad z historických výsledků. Nezná zranění, rotace ani skutečné cíle klubů a sázkové kanceláře
    mají obvykle lepší informace. Motivace je jen odhad z pozice v tabulce. Kurzy zdarma máme jen pro výsledek a Over/Under 2.5,
    u ostatních trhů (rohy, karty, další góly) je pravděpodobnost z modelu a férový kurz: sázka dává smysl, jen když je
    kurz sázkovky vyšší (zadej ho do pole a uvidíš EV). Žádný tip není jistota, vsázej jen to, o co se nebojíš přijít.
    EV = očekávaný zisk na 1 Kč sázky při správnosti modelu. Čas zápasu je v pražském čase.
  </div>
</div>

<script>
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const pct = x => (x*100).toFixed(0) + ' %';
const num = (x, d) => (x === null || x === undefined) ? '–' : Number(x).toFixed(d === undefined ? 1 : d);
const TOKEN = '__TOKEN__';
let DATA = null, CFG = {}, TAB = 'all';

async function api(path, body){
  const opt = {headers: {'X-Token': TOKEN}};
  if(body !== undefined){ opt.method = 'POST'; opt.headers['Content-Type'] = 'application/json'; opt.body = JSON.stringify(body); }
  try{ const r = await fetch(path, opt); return await r.json(); }
  catch(e){ return {error: 'Chyba spojení s aplikací.'}; }
}

function showUpd(html){const u=$('#upd');u.style.display=html?'block':'none';u.innerHTML=html||'';}
function toggleSettings(){const s=$('#settings');s.style.display=s.style.display==='none'?'block':'none';}

function applyCfg(){
  $('#ver').textContent = 'v' + CFG.version;
  $('#updUrl').value = CFG.update_url || '';
  $('#oddsKey').placeholder = CFG.odds_key_set ? 'uloženo (…' + CFG.odds_key_hint + ') – nech prázdné pro zachování' : 'vlož klíč z the-odds-api.com';
}

async function saveSettings(){
  const body = {update_url: $('#updUrl').value.trim()};
  const k = $('#oddsKey').value.trim();
  if(k) body.odds_key = k;
  const r = await api('/api/settings', body);
  $('#setMsg').textContent = r.error ? '⚠ ' + r.error : 'Uloženo ✓';
  if(r.error) return;
  $('#oddsKey').value = '';
  CFG = await api('/api/settings'); applyCfg();
  if(k) load();
}

async function checkUpdate(silent){
  if(!silent) showUpd('Kontroluji aktualizace…');
  if(CFG.can_update === false){ if(!silent) showUpd('Aktualizace tlačítkem fungují jen v aplikaci (SazkovySkener.exe).'); return; }
  const r = await api('/api/update/check', {});
  if(r.error){ showUpd(silent ? '' : '⚠ ' + esc(r.error)); return; }
  if(r.available){
    showUpd('Je dostupná nová verze <b>' + esc(r.latest) + '</b> (máš ' + esc(r.current) + ')' + (r.notes ? ' – ' + esc(r.notes) : '') +
      ' <button class="primary" onclick="installUpdate()">Nainstalovat</button>');
  } else if(!silent){ showUpd('✓ Máš nejnovější verzi (' + esc(r.current) + ').'); }
  else showUpd('');
}

async function installUpdate(){
  showUpd('Stahuji a instaluji aktualizaci…');
  const r = await api('/api/update/install', {});
  if(r.error){ showUpd('⚠ ' + esc(r.error)); return; }
  showUpd('✓ Nainstalována verze ' + esc(r.version) + '. Aplikace se restartuje…');
}

function iso(d){const p=n=>String(n).padStart(2,'0');return d.getFullYear()+'-'+p(d.getMonth()+1)+'-'+p(d.getDate());}
function setDay(n){const d=new Date();d.setDate(d.getDate()+n);$('#date').value=iso(d);load();}

function showStatus(html){const s=$('#status');s.style.display=html?'block':'none';s.innerHTML=html||'';}

async function load(){
  const d = $('#date').value;
  $('#list').innerHTML = ''; $('#tabs').innerHTML = '';
  showStatus('Načítám data a počítám… (poprvé to může trvat několik sekund)');
  DATA = await api('/api/tips?date=' + encodeURIComponent(d));
  render();
}

function bestEv(m, min){
  return m.markets.filter(x => x.ev !== null && x.ev >= min).sort((a, b) => b.ev - a.ev);
}

function formHtml(f){return f.split('').map(c => '<span class="f f' + c + '">' + c + '</span>').join('') || '–';}

function levelCls(l){return l === 'vysoká' ? 'lv-hi' : (l === 'střední' ? 'lv-mid' : 'lv-lo');}

function motHtml(mo){
  if(!mo) return '<div class="mot">Motivace: bez dat z tabulky</div>';
  return '<div class="mot"><span class="lv ' + levelCls(mo.level) + '">Motivace: ' + esc(mo.level || 'neznámá') + '</span>' +
    esc(mo.label) + '<div>' + esc(mo.detail) + '</div></div>';
}

function statBlock(name, s, mo){
  let h = '<div class="tb"><h4>' + esc(name) + '</h4>';
  h += '<div>Forma: ' + formHtml(s.form) + ' (' + s.points5 + ' b. z 5)</div>';
  h += '<div>Góly za / proti za posledních ' + s.n10 + ' zápasů: <b>' + num(s.gf10) + ' / ' + num(s.ga10) + '</b></div>';
  h += '<div>Čisté konto: ' + pct(s.cs10) + ' · Bez vstřeleného gólu: ' + pct(s.fts10) + '</div>';
  h += '<div>Over 2.5: ' + pct(s.over25_10) + ' · Oba skórují: ' + pct(s.btts10) + '</div>';
  if(s.yc10 != null) h += '<div>Žluté karty (vlastní / soupeř): <b>' + num(s.yc10) + ' / ' + num(s.yca10) + '</b></div>';
  if(s.cor10 != null) h += '<div>Rohy (vlastní / soupeř): <b>' + num(s.cor10) + ' / ' + num(s.cora10) + '</b></div>';
  if(s.rest_days != null) h += '<div>Od posledního zápasu: ' + s.rest_days + ' dní</div>';
  h += motHtml(mo);
  return h + '</div>';
}

function marketsTable(m){
  let rows = '', last = '';
  m.markets.forEach(x => {
    if(x.group !== last){ rows += '<tr class="grp"><td colspan="6">' + esc(x.group) + '</td></tr>'; last = x.group; }
    const oddCell = x.odds === null
      ? '<input class="oddin" type="number" step="0.01" min="1.01" placeholder="kurz" data-p="' + x.model + '" oninput="calcEv(this)">'
      : x.odds.toFixed(2);
    rows += '<tr><td>' + esc(x.label) + '</td><td>' + pct(x.model) + '</td><td>' +
      (x.market ? pct(x.market) : '–') + '</td><td>' + (x.fair ? x.fair.toFixed(2) : '–') + '</td><td>' + oddCell +
      '</td><td class="evc ' + (x.ev !== null && x.ev > 0 ? 'pos' : 'neg') + '">' +
      (x.ev !== null ? (x.ev * 100).toFixed(1) + ' %' : '–') + '</td></tr>';
  });
  return '<div class="tw"><table><tr><th>Trh</th><th>Model</th><th>Trh (bez marže)</th><th>Férový kurz</th><th>Kurz</th><th>EV</th></tr>' +
    rows + '</table></div>';
}

function calcEv(inp){
  const p = parseFloat(inp.dataset.p), o = parseFloat(inp.value);
  const c = inp.closest('tr').querySelector('.evc');
  if(o > 1){ const ev = p * o - 1; c.textContent = (ev * 100).toFixed(1) + ' %'; c.className = 'evc ' + (ev > 0 ? 'pos' : 'neg'); }
  else { c.textContent = '–'; c.className = 'evc neg'; }
}

function seg(cls, p){
  return '<div class="' + cls + '" style="width:' + p * 100 + '%">' + (p >= 0.08 ? pct(p) : '') + '</div>';
}

function cardHtml(m, min){
  const g = k => m.markets.find(x => x.key === k);
  const h = g('home'), d = g('draw'), a = g('away');
  const tips = bestEv(m, min);
  const tags = tips.map(t => '<span class="tag ' + (t.suspicious ? 's' : 'v') + '">' + esc(t.label) + ' @ ' + t.odds.toFixed(2) +
    ' · EV ' + (t.ev * 100).toFixed(1) + ' %' + (t.stake ? ' · vsadit ' + t.stake + ' % banku' : '') +
    (t.suspicious ? ' ⚠ podezřele vysoké' : '') + '</span>').join('');
  let info = m.xg ? 'Očekávané góly: ' + m.xg[0] + ' : ' + m.xg[1] : 'Bez modelu – jen kurzy trhu';
  if(m.counts && m.counts.cards != null) info += ' · žluté karty ≈ ' + m.counts.cards;
  if(m.counts && m.counts.corners != null) info += ' · rohy ≈ ' + m.counts.corners;
  if(m.approx) info += ' · hrubý odhad z Elo ratingu' + (m.elo ? ' (' + m.elo[0] + ' vs ' + m.elo[1] + ')' : '');
  if(!m.has_odds) info += ' · kurzy zatím nejsou k dispozici';
  const stats = m.stats
    ? '<div class="stats">' + statBlock(m.home, m.stats.home, m.motivation && m.motivation.home) +
      statBlock(m.away, m.stats.away, m.motivation && m.motivation.away) + '</div>'
    : '<div class="hint">U pohárových zápasů nejsou k dispozici statistiky týmů ani motivace, jen Elo rating a kurzy.</div>';
  return '<div class="card">' +
    '<div class="head"><span>' + esc(m.league) + '</span><span>' + esc(m.time) + '</span></div>' +
    '<div class="teams">' + esc(m.home) + ' – ' + esc(m.away) + '</div>' +
    '<div class="xg">' + esc(info) + '</div>' +
    '<div class="bars">' + seg('b1', h.model) + seg('bx', d.model) + seg('b2', a.model) + '</div>' +
    (tags ? '<div>' + tags + '</div>' : '') + stats +
    '<details><summary>Všechny trhy (výsledek, góly, rohy, karty)</summary>' + marketsTable(m) + '</details>' +
    '</div>';
}

function renderTabs(all, min){
  const comps = DATA.competitions || [];
  if(TAB !== 'all' && !comps.includes(TAB)) TAB = 'all';
  const nTips = c => all.filter(m => m.league === c).reduce((n, m) => n + bestEv(m, min).length, 0);
  let h = '<button class="tab' + (TAB === 'all' ? ' on' : '') + '" data-tab="all">Vše<span class="cnt">' + all.length + '</span></button>';
  comps.forEach(c => {
    const t = nTips(c);
    h += '<button class="tab' + (TAB === c ? ' on' : '') + '" data-tab="' + esc(c) + '">' + esc(c) +
      '<span class="cnt">' + all.filter(m => m.league === c).length + '</span>' + (t ? '<span class="dot">● ' + t + '</span>' : '') + '</button>';
  });
  $('#tabs').innerHTML = h;
}

function render(){
  if(!DATA) return;
  const notesHtml = (DATA.notes || []).map(n => '<div>⚠ ' + esc(n) + '</div>').join('');
  if(DATA.error){ showStatus(esc(DATA.error)); return; }
  const min = parseFloat($('#minEdge').value);
  const only = $('#onlyTips').checked;
  const all = DATA.matches;
  if(!all.length){
    let h = esc(DATA.message || 'Žádné zápasy.') + notesHtml;
    if(DATA.available_dates && DATA.available_dates.length){
      h += '<div class="dates">Dostupné dny: ' + DATA.available_dates.map(d => '<button data-date="' + esc(d) + '">' + esc(d) + '</button>').join('') + '</div>';
    }
    showStatus(h); $('#list').innerHTML = ''; $('#tabs').innerHTML = ''; return;
  }
  const nTips = all.reduce((n, m) => n + bestEv(m, min).length, 0);
  showStatus('Zápasů: ' + all.length + ' · nalezených tipů: ' + nTips +
    (DATA.skipped ? ' · ' + DATA.skipped + ' zápasů vynecháno (málo dat o týmu)' : '') + notesHtml);
  renderTabs(all, min);

  let ms = TAB === 'all' ? all.slice() : all.filter(m => m.league === TAB);
  if(only) ms = ms.filter(m => bestEv(m, min).length);
  if($('#sortBy').value === 'best'){
    ms.sort((a, b) => {
      const ea = (bestEv(a, min)[0] || {ev: -9}).ev, eb = (bestEv(b, min)[0] || {ev: -9}).ev;
      return eb - ea || a.time.localeCompare(b.time);
    });
  } else {
    ms.sort((a, b) => a.time.localeCompare(b.time));
  }
  $('#list').innerHTML = ms.map(m => cardHtml(m, min)).join('') ||
    '<div class="msg">V této záložce nejsou žádné zápasy s tipem. Zkus snížit Min. EV nebo vypnout filtr.</div>';
}

$('#tabs').addEventListener('click', e => {
  const b = e.target.closest('button'); if(!b) return;
  TAB = b.dataset.tab; render();
});
$('#status').addEventListener('click', e => {
  const b = e.target.closest('button[data-date]'); if(!b) return;
  $('#date').value = b.dataset.date; load();
});

async function initApp(){
  $('#date').value = iso(new Date());
  load();
  CFG = await api('/api/settings');
  if(CFG.error) return;
  applyCfg();
  if(CFG.note) showUpd('⚠ ' + esc(CFG.note));
  else if(CFG.can_update && CFG.update_url) checkUpdate(true);
}
initApp();
</script>
</body>
</html>
"""


class Handler(BaseHTTPRequestHandler):
    server_version = "SazkovySkener"

    def _send(self, code, body, ctype="application/json; charset=utf-8"):
        data = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        if ctype.startswith("text/html"):
            self.send_header("Content-Security-Policy",
                             "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; "
                             "connect-src 'self'; frame-ancestors 'none'")
        self.end_headers()
        self.wfile.write(data)

    def _json(self, code, obj):
        self._send(code, json.dumps(obj, ensure_ascii=False))

    def _allowed(self, api):
        """Ochrana proti cizím webům (DNS rebinding, CSRF): host, původ a token."""
        port = self.server.server_address[1]
        if self.headers.get("Host", "") not in (f"127.0.0.1:{port}", f"localhost:{port}"):
            self._json(403, {"error": "Zakázaný host."})
            return False
        if api:
            tok = self.headers.get("X-Token", "").encode("utf-8")
            if not secrets.compare_digest(tok, TOKEN.encode("utf-8")):
                self._json(403, {"error": "Neplatný token, restartuj aplikaci."})
                return False
            origin = self.headers.get("Origin")
            if origin and origin not in (f"http://127.0.0.1:{port}", f"http://localhost:{port}"):
                self._json(403, {"error": "Zakázaný původ požadavku."})
                return False
        return True

    def do_GET(self):
        url = urllib.parse.urlparse(self.path)
        if url.path == "/":
            if self._allowed(False):
                self._send(200, HTML.replace("__TOKEN__", TOKEN), "text/html; charset=utf-8")
        elif url.path == "/api/tips":
            if not self._allowed(True):
                return
            qs = urllib.parse.parse_qs(url.query)
            try:
                target = datetime.strptime(qs.get("date", [""])[0], "%Y-%m-%d").date()
            except ValueError:
                self._json(400, {"error": "Neplatné datum."})
                return
            try:
                res = tips_for(target)
            except Exception as e:  # noqa
                import traceback
                traceback.print_exc()
                res = {"error": f"Chyba při výpočtu: {e}", "matches": []}
            self._json(200, res)
        elif url.path == "/api/settings":
            if not self._allowed(True):
                return
            key = odds_api_key()
            self._json(200, {
                "version": APP_VERSION,
                "odds_key_set": bool(key),
                "odds_key_hint": key[-4:] if key else "",
                "update_url": str(load_config().get("update_url", "")).strip() or DEFAULT_UPDATE_URL,
                "note": os.environ.get("SAZKOVY_NOTE", ""),
                "can_update": getattr(self.server, "on_reload", None) is not None,
            })
        else:
            self._send(404, "Not found", "text/plain")

    def do_POST(self):
        path = urllib.parse.urlparse(self.path).path
        if not self._allowed(True):
            return
        try:
            n = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            n = -1
        if n < 0 or n > 10_000:
            self._json(400, {"error": "Neplatný požadavek."})
            return
        try:
            body = json.loads(self.rfile.read(n) or b"{}")
            if not isinstance(body, dict):
                raise ValueError
        except ValueError:
            self._json(400, {"error": "Neplatný požadavek."})
            return
        try:
            if path == "/api/settings":
                cfg = load_config()
                if "update_url" in body:
                    u = str(body["update_url"]).strip()
                    if u and not u.lower().startswith("https://"):
                        raise UpdateError("Adresa aktualizací musí začínat https://")
                    cfg["update_url"] = u[:500]
                if body.get("odds_key"):
                    k = str(body["odds_key"]).strip()
                    if not re.fullmatch(r"[A-Za-z0-9_-]{8,80}", k):
                        raise UpdateError("Klíč má neplatný tvar.")
                    cfg["odds_api_key"] = k
                save_config(cfg)
                self._json(200, {"ok": True})
            elif path == "/api/update/check":
                self._json(200, check_update())
            elif path == "/api/update/install":
                cb = getattr(self.server, "on_reload", None)
                if cb is None:
                    raise UpdateError("Aktualizace tlačítkem fungují jen v aplikaci (SazkovySkener.exe).")
                version = install_update()
                self._json(200, {"ok": True, "version": version})
                threading.Timer(0.8, cb).start()  # restart jádra po odeslání odpovědi
            else:
                self._send(404, "Not found", "text/plain")
        except UpdateError as e:
            self._json(200, {"error": str(e)})
        except Exception as e:  # noqa
            import traceback
            traceback.print_exc()
            self._json(200, {"error": f"Chyba: {e}"})

    def log_message(self, *a):
        pass


def make_server(port=0):
    """Vytvoří HTTP server jen pro tento počítač. port=0 = volný port vybere systém."""
    server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    server.daemon_threads = True
    server.on_reload = None  # launcher sem vloží funkci, která restartuje jádro po aktualizaci
    return server


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
    server = make_server(port)
    url = f"http://localhost:{port}"
    print(f"Sázkový skener běží na {url}  (ukončení: Ctrl+C)")
    try:
        webbrowser.open(url)
    except Exception:  # noqa
        pass
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nKonec.")


if __name__ == "__main__":
    main()
