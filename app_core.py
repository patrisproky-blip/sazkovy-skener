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
import zipfile
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from datetime import datetime, date, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BASE = "https://www.football-data.co.uk"
APP_VERSION = "2.8.0"
DATA_DIR = os.environ.get("SAZKOVY_DATA") or os.path.dirname(os.path.abspath(__file__))
CACHE_DIR = os.path.join(DATA_DIR, "cache")
CONFIG_PATH = os.path.join(DATA_DIR, "config.json")
TICKETS_PATH = os.path.join(DATA_DIR, "tickets.json")
WALLET_PATH = os.path.join(DATA_DIR, "wallet.json")
ODDS_HIST_PATH = os.path.join(DATA_DIR, "odds_hist.json")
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
    "I1": "Itálie – Serie A",
    "I2": "Itálie – Serie B",
    "F1": "Francie – Ligue 1",
    "N1": "Nizozemsko – Eredivisie",
    "P1": "Portugalsko – Primeira Liga",
    "B1": "Belgie – Pro League",
    "T1": "Turecko – Süper Lig",
    "SC0": "Skotsko – Premiership",
    "G1": "Řecko – Super League",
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
CARD_LINES = (1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5)       # hranice pro Over/Under žlutých karet
CORNER_LINES = (6.5, 7.5, 8.5, 9.5, 10.5, 11.5, 12.5, 13.5)    # hranice pro Over/Under rohů
FOUL_LINES = (17.5, 19.5, 21.5, 23.5, 25.5, 27.5, 29.5)    # hranice pro Over/Under faulů

# Hokej: česká extraliga z TheSportsDB (zdarma, bez kurzů)
HOCKEY_NAME = "Hokej – Česká extraliga"
SPORTSDB = "https://www.thesportsdb.com/api/v1/json/123"
HOCKEY_LEAGUE_ID = 4923
HOCKEY_TTL = 3 * 3600
HOCKEY_LINES = (4.5, 5.5, 6.5)
HOCKEY_PATH = os.path.join(DATA_DIR, "hockey_history.json")
HOCKEY_INFO = []   # řádky diagnostiky posledního načtení hokeje
# Zóny tabulky (orientační): first = počet míst "titul / přímý postup", mid = poslední příčka
# evropských pohárů / baráže o postup, rel = počet sestupových (a barážových) míst, second = druhá liga
ZONES = {
    "E0": {"first": 1, "mid": 7, "rel": 3, "second": False},
    "E1": {"first": 2, "mid": 6, "rel": 3, "second": True},
    "D1": {"first": 1, "mid": 6, "rel": 3, "second": False},
    "D2": {"first": 2, "mid": 3, "rel": 3, "second": True},
    "SP1": {"first": 1, "mid": 7, "rel": 3, "second": False},
    "SP2": {"first": 2, "mid": 6, "rel": 4, "second": True},
    "I2": {"first": 2, "mid": 8, "rel": 4, "second": True},
    "G1": {"first": 1, "mid": 4, "rel": 2, "second": False},
    "I1": {"first": 1, "mid": 6, "rel": 3, "second": False},
    "F1": {"first": 1, "mid": 5, "rel": 3, "second": False},
    "N1": {"first": 1, "mid": 5, "rel": 3, "second": False},
    "P1": {"first": 1, "mid": 5, "rel": 3, "second": False},
    "B1": {"first": 1, "mid": 4, "rel": 2, "second": False},
    "T1": {"first": 1, "mid": 5, "rel": 3, "second": False},
    "SC0": {"first": 1, "mid": 6, "rel": 2, "second": False, "total": 38},
}
EXTRA_STAT_LEAGUES = {}   # dřív ligy jen pro statistiky z pohárů, teď jsou všechny mezi LEAGUES
ALL_LEAGUES = {**LEAGUES, **EXTRA_STAT_LEAGUES}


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
                                "hf": _int(r, "HF"), "af": _int(r, "AF"),   # fauly
                                "odds": get_1x2(r), "ou": get_ou(r),        # kurzy (pro zpětný test)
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
        for team, gf, ga, home, yc, yca, co, coa, fo, foa in (
                (m["home"], m["hg"], m["ag"], True, m["hy"], m["ay"], m["hc"], m["ac"], m["hf"], m["af"]),
                (m["away"], m["ag"], m["hg"], False, m["ay"], m["hy"], m["ac"], m["hc"], m["af"], m["hf"])):
            t = acc.setdefault(team, {"w": 0.0, "gf": 0.0, "ga": 0.0, "n": 0})
            t["w"] += m["w"]
            t["gf"] += m["w"] * gf
            t["ga"] += m["w"] * ga
            t["n"] += 1
            hist.setdefault(team, []).append({"date": m["date"], "gf": gf, "ga": ga, "home": home,
                                              "yc": yc, "yca": yca, "cor": co, "cora": coa, "fo": fo, "foa": foa})

    att, deff, games = {}, {}, {}
    for team, t in acc.items():
        att[team] = ((t["gf"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team
        deff[team] = ((t["ga"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team
        games[team] = t["n"]
    return {"avg_h": avg_h, "avg_a": avg_a, "att": att, "def": deff, "games": games, "hist": hist,
            "cards": rate_model(matches, today, "hy", "ay"),
            "corners": rate_model(matches, today, "hc", "ac"),
            "fouls": rate_model(matches, today, "hf", "af"),
            "table": build_table(matches),
            "n_matches": len(matches), "last_date": matches[-1]["date"].isoformat()}


def poisson(k, lam):
    return math.exp(-lam) * lam ** k / math.factorial(k)


def score_matrix(lh, la, rho=None):
    RHO = globals()["RHO"] if rho is None else rho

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
    # Rozptyl počtů je větší než u Poissonova rozdělení (rozhodčí, průběh zápasu). Odhadneme ho z chyb modelu.
    num = den = 0.0
    for m in rows:
        mu = avg_h * own_f[m["home"]] * opp_f[m["away"]] + avg_a * own_f[m["away"]] * opp_f[m["home"]]
        if mu > 0:
            num += m["_w"] * (m[fh] + m[fa] - mu) ** 2
            den += m["_w"] * mu
    disp = min(2.0, max(1.0, num / den)) if den > 0 else 1.0
    return {"avg_h": avg_h, "avg_a": avg_a, "for": own_f, "against": opp_f, "disp": disp}


def poisson_over(mean, line):
    """P(X > line) pro Poissonovo rozdělení (line je např. 3.5)."""
    k = int(line)
    cdf = sum(poisson(i, mean) for i in range(k + 1))
    return max(0.0, min(1.0, 1 - cdf))


def count_over(mean, line, disp=1.0):
    """P(X > line). Při větším rozptylu (disp > 1) záporné binomické rozdělení, jinak Poisson."""
    if disp <= 1.02 or mean <= 0:
        return poisson_over(mean, line)
    r = mean / (disp - 1)
    p = r / (r + mean)
    cdf = 0.0
    for k in range(int(line) + 1):
        cdf += math.exp(math.lgamma(k + r) - math.lgamma(r) - math.lgamma(k + 1) + r * math.log(p) + k * math.log(1 - p))
    return max(0.0, min(1.0, 1 - cdf))


def count_markets(model, home, away):
    """Trhy na žluté karty a rohy + očekávané počty. Vrací (seznam trhů, očekávané počty)."""
    out, means = [], {}
    for key, lines, tag, name in (("cards", CARD_LINES, "yc", "Žluté karty"),
                                  ("corners", CORNER_LINES, "co", "Rohy"),
                                  ("fouls", FOUL_LINES, "fo", "Fauly")):
        rm = model.get(key)
        if not rm or home not in rm["for"] or away not in rm["for"]:
            continue
        mean = (rm["avg_h"] * rm["for"][home] * rm["against"][away]
                + rm["avg_a"] * rm["for"][away] * rm["against"][home])
        means[key] = mean
        for line in lines:
            po = count_over(mean, line, rm.get("disp", 1.0))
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
    remaining = max(z.get("total", 2 * (n - 1)) - g, 0)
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
    p = dict.fromkeys(("home", "draw", "away", "over15", "over25", "over35", "over45", "btts_yes",
                       "h_o05", "h_o15", "a_o05", "a_o15", "h_m15", "a_m15", "h_wtn", "a_wtn"), 0.0)
    for i, row in enumerate(m):
        for j, v in enumerate(row):
            if i >= 1: p["h_o05"] += v
            if i >= 2: p["h_o15"] += v
            if j >= 1: p["a_o05"] += v
            if j >= 2: p["a_o15"] += v
            if i - j >= 2: p["h_m15"] += v      # domácí vyhrají aspoň o 2
            if j - i >= 2: p["a_m15"] += v      # hosté vyhrají aspoň o 2
            if i >= 1 and j == 0: p["h_wtn"] += v   # domácí vyhrají bez obdrženého gólu
            if j >= 1 and i == 0: p["a_wtn"] += v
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
            if t >= 5:
                p["over45"] += v
            if i > 0 and j > 0:
                p["btts_yes"] += v
    for line in ("15", "25", "35", "45"):
        p["under" + line] = 1 - p["over" + line]
    p["btts_no"] = 1 - p["btts_yes"]
    p["dc1x"] = p["home"] + p["draw"]
    p["dcx2"] = p["draw"] + p["away"]
    p["dc12"] = p["home"] + p["away"]
    dec = p["home"] + p["away"]
    p["dnb_home"] = p["home"] / dec
    p["dnb_away"] = p["away"] / dec
    p["ah_h_p15"] = 1 - p["a_m15"]   # domácí s handicapem +1.5 (neprohrají o 2 a více)
    p["ah_a_p15"] = 1 - p["h_m15"]   # hosté s handicapem +1.5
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
        "fo10": _avg([x["fo"] for x in last10]),
        "foa10": _avg([x["foa"] for x in last10]),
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


def get_best(row):
    """Nejvyšší kurz mezi sázkovkami (sloupce Max*), pokud je ve zdroji."""
    out = {}
    for pre in ("Max", "BbMx"):
        for key, col in (("home", "H"), ("draw", "D"), ("away", "A")):
            v = _f(row.get(pre + col))
            if v and key not in out:
                out[key] = v
        for key, col in (("over25", ">2.5"), ("under25", "<2.5")):
            v = _f(row.get(pre + col))
            if v and key not in out:
                out[key] = v
    return out


BOOKMAKER = "best"      # best = nejvyšší kurz na trhu, avg = průměr, B365, PS = Pinnacle
BOOKMAKERS = ("best", "avg", "B365", "PS")


def get_book(row, bm):
    """Kurzy jedné konkrétní sázkovky (jen 1X2 a Over/Under 2.5, víc zdroj nemá)."""
    if bm not in ("B365", "PS"):
        return {}
    ou = "B365" if bm == "B365" else "P"
    out = {}
    for key, col in (("home", bm + "H"), ("draw", bm + "D"), ("away", bm + "A"),
                     ("over25", ou + ">2.5"), ("under25", ou + "<2.5")):
        v = _f(row.get(col))
        if v:
            out[key] = v
    return out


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
    ("over45", "Over 4.5 gólu", "Góly"),
    ("under45", "Under 4.5 gólu", "Góly"),
    ("btts_yes", "Oba týmy skórují", "Góly"),
    ("btts_no", "Aspoň jeden neskóruje", "Góly"),
    ("dnb_home", "Domácí, remíza vrací sázku", "Sázka bez remízy"),
    ("dnb_away", "Hosté, remíza vrací sázku", "Sázka bez remízy"),
    ("h_o05", "Domácí dají aspoň 1 gól", "Góly týmů"),
    ("h_o15", "Domácí dají aspoň 2 góly", "Góly týmů"),
    ("a_o05", "Hosté dají aspoň 1 gól", "Góly týmů"),
    ("a_o15", "Hosté dají aspoň 2 góly", "Góly týmů"),
    ("h_wtn", "Domácí vyhrají a neinkasují", "Góly týmů"),
    ("a_wtn", "Hosté vyhrají a neinkasují", "Góly týmů"),
    ("ah_h_p15", "Domácí s handicapem +1,5", "Handicap"),
    ("ah_a_p15", "Hosté s handicapem +1,5", "Handicap"),
    ("h_m15", "Domácí s handicapem −1,5 (výhra o 2+)", "Handicap"),
    ("a_m15", "Hosté s handicapem −1,5 (výhra o 2+)", "Handicap"),
]
LABELS = {k: label for k, label, _ in MARKETS}


def evaluate(pred, row, mw=None):
    if mw is None:
        mw = calib_weight()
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
    best = get_best(row)
    book = get_book(row, BOOKMAKER)

    items = [(k, label, group, pred["p"][k]) for k, label, group in pred.get("market_list", MARKETS)] + list(pred.get("extra", []))
    markets = []
    for key, label, group, prob in items:
        item = {"key": key, "label": label, "group": group, "model": round(prob, 4), "odds": None,
                "market": None, "ev": None, "stake": None, "suspicious": False,
                "fair": round(1 / prob, 2) if prob > 0.001 else None}
        if key in odds:
            used = prob
            if key in fair:
                used = (1 - mw) * prob + mw * fair[key]
            if BOOKMAKER == "avg":
                o = odds[key]
            elif BOOKMAKER in ("B365", "PS") and key in book:
                o = book[key]                       # kurz zvolené sázkovky
            else:
                o = max(odds[key], best.get(key, 0))   # nejlepší kurz, který na trhu je
            ev = used * o - 1
            kelly = max(0.0, ev / (o - 1))
            item.update({
                "odds": round(o, 2),
                "odds_avg": round(odds[key], 2),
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


FD_ALIASES = {
    # Anglie
    "manchester city": "Man City", "manchester united": "Man United", "newcastle united": "Newcastle",
    "tottenham hotspur": "Tottenham", "wolverhampton wanderers": "Wolves", "brighton and hove albion": "Brighton",
    "west ham united": "West Ham", "nottingham forest": "Nott'm Forest", "leeds united": "Leeds",
    "leicester city": "Leicester", "ipswich town": "Ipswich", "west bromwich albion": "West Brom",
    "norwich city": "Norwich", "coventry city": "Coventry", "stoke city": "Stoke", "swansea city": "Swansea",
    "cardiff city": "Cardiff", "hull city": "Hull", "blackburn rovers": "Blackburn", "preston north end": "Preston",
    "derby county": "Derby", "birmingham city": "Birmingham", "luton town": "Luton", "queens park rangers": "QPR",
    "sheffield wednesday": "Sheffield Weds", "oxford united": "Oxford", "plymouth argyle": "Plymouth",
    "charlton athletic": "Charlton",
    # Německo
    "bayer leverkusen": "Leverkusen", "borussia dortmund": "Dortmund", "eintracht frankfurt": "Ein Frankfurt",
    "borussia monchengladbach": "M'gladbach", "1 union berlin": "Union Berlin", "1 koln": "FC Koln",
    "fsv mainz 05": "Mainz", "1 heidenheim": "Heidenheim", "hamburger": "Hamburg", "bayern munchen": "Bayern Munich",
    # Španělsko
    "atletico madrid": "Ath Madrid", "athletic bilbao": "Ath Bilbao", "athletic club": "Ath Bilbao",
    "real sociedad": "Sociedad", "real betis": "Betis", "celta vigo": "Celta", "rayo vallecano": "Vallecano",
    "deportivo alaves": "Alaves", "rcd mallorca": "Mallorca", "rcd espanyol": "Espanol", "ca osasuna": "Osasuna",
    "real oviedo": "Oviedo",
    # Itálie
    "inter milan": "Inter", "internazionale": "Inter", "atalanta bc": "Atalanta", "hellas verona": "Verona",
    "bologna 1909": "Bologna",
    # Francie
    "paris saint germain": "Paris SG", "olympique marseille": "Marseille", "olympique de marseille": "Marseille",
    "olympique lyonnais": "Lyon", "olympique lyon": "Lyon", "lille osc": "Lille", "ogc nice": "Nice",
    "stade rennais": "Rennes", "rc lens": "Lens", "stade brestois 29": "Brest", "rc strasbourg alsace": "Strasbourg",
    "angers sco": "Angers", "aj auxerre": "Auxerre", "stade de reims": "Reims", "montpellier hsc": "Montpellier",
    # Portugalsko
    "sporting cp": "Sporting", "sporting lisbon": "Sporting", "sl benfica": "Benfica", "braga": "Sp Braga",
    "vitoria guimaraes": "Guimaraes",
    # Nizozemsko, Belgie
    "ajax amsterdam": "Ajax", "feyenoord rotterdam": "Feyenoord", "union saint gilloise": "St. Gilloise",
    "krc genk": "Genk", "royal antwerp": "Antwerp", "kaa gent": "Gent", "cercle brugge ksv": "Cercle Brugge",
    # Turecko, Skotsko
    "besiktas jk": "Besiktas", "heart of midlothian": "Hearts",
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


def _lookup(index, n):
    """Najde klíč n v indexu: přesně, podle slov, nakonec podle podobnosti názvu."""
    if n in index:
        return index[n]
    toks = set(n.split())
    cands = [k for k in index if k and set(k.split()) <= toks]
    if cands:
        best = max(len(k.split()) for k in cands)
        top = [k for k in cands if len(k.split()) == best]
        if len(top) == 1:
            return index[top[0]]
    close = difflib.get_close_matches(n, list(index), n=1, cutoff=0.85)
    return index[close[0]] if close else None


def find_elo(elo, name):
    n = norm_name(name)
    if n in ALIASES:
        n = norm_name(ALIASES[n])
    return _lookup(elo, n)


def find_team(index, name):
    n = norm_name(name)
    if n in FD_ALIASES:
        n = norm_name(FD_ALIASES[n])
    return _lookup(index, n)


def predict_elo(eh, ea, total=CUP_TOTAL_GOALS):
    dr = eh + ELO_HFA - ea
    sup = ELO_GOALS_PER_POINT * dr
    lh = max(0.15, (total + sup) / 2)
    la = max(0.15, (total - sup) / 2)
    return pred_from_xg(lh, la)


def build_stat_index(today):
    """Index týmů ze všech ligových dat: normalizovaný název -> (kód ligy, název v datech)."""
    idx = {}
    for div in ALL_LEAGUES:
        model = get_model(div, today)
        if not model:
            continue
        for team, n in model["games"].items():
            if n >= MIN_GAMES:
                idx.setdefault(norm_name(team), (div, team))
    return idx


def cup_team_info(hit, target, today):
    """hit = (kód ligy, název týmu) -> (statistiky, motivace) z jeho domácí ligy, jinak (None, None)."""
    if not hit:
        return None, None
    div, team = hit
    model = get_model(div, today)
    if not model:
        return None, None
    st = team_stats(model, team, target)
    st["league"] = ALL_LEAGUES.get(div, div)
    mo = motivation(model.get("table"), team, div)
    if mo:
        mo = dict(mo, league=st["league"])
    return st, mo


def cup_counts(sh, sa):
    """Odhad karet a rohů z průměrů posledních 10 ligových zápasů obou týmů."""
    out, means = [], {}
    if not sh or not sa:
        return out, means
    for key, own, opp, lines, tag, name in (("cards", "yc10", "yca10", CARD_LINES, "yc", "Žluté karty"),
                                            ("corners", "cor10", "cora10", CORNER_LINES, "co", "Rohy"),
                                            ("fouls", "fo10", "foa10", FOUL_LINES, "fo", "Fauly")):
        vals = [sh[own], sh[opp], sa[own], sa[opp]]
        if any(v is None for v in vals):
            continue
        mean = (sh[own] + sa[opp]) / 2 + (sa[own] + sh[opp]) / 2
        means[key] = mean
        for line in lines:
            po = poisson_over(mean, line)
            out.append((f"{tag}_over{line}", f"{name}: Over {line}", name, po))
            out.append((f"{tag}_under{line}", f"{name}: Under {line}", name, 1 - po))
    return out, means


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
    stat_idx = None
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
            if stat_idx is None:
                stat_idx = build_stat_index(today)  # poprvé stáhne i další ligy, pak je v cache
            h, a = ev.get("home_team", ""), ev.get("away_team", "")
            eh, ea = find_elo(elo, h), find_elo(elo, a)
            st_h, mo_h = cup_team_info(find_team(stat_idx, h), target, today)
            st_a, mo_a = cup_team_info(find_team(stat_idx, a), target, today)
            have_stats = st_h is not None and st_a is not None
            item = {"league": name, "time": loc.strftime("%H:%M"), "home": h, "away": a,
                    "has_odds": True, "approx": True, "counts": {},
                    "stats": {"home": st_h, "away": st_a} if (st_h or st_a) else None,
                    "motivation": {"home": mo_h, "away": mo_a} if (st_h or st_a) else None}
            if eh and ea:
                total = CUP_TOTAL_GOALS
                if have_stats and None not in (st_h["gf10"], st_h["ga10"], st_a["gf10"], st_a["ga10"]):
                    mean_total = ((st_h["gf10"] + st_h["ga10"]) + (st_a["gf10"] + st_a["ga10"])) / 2
                    total = min(3.8, max(1.8, 0.5 * CUP_TOTAL_GOALS + 0.5 * mean_total))
                pred = predict_elo(eh[1], ea[1], total)
                pred["extra"], pred["counts"] = cup_counts(st_h, st_a)
                markets = []
                for x in evaluate(pred, row, CUP_MARKET_WEIGHT):
                    if not have_stats:
                        # bez ligových dat o obou týmech neznáme góly ani karty -> jen výsledek a O/U 2.5 z trhu
                        if x["key"] not in ("home", "draw", "away", "over25", "under25"):
                            continue
                        if x["key"] in ("over25", "under25"):
                            if x["market"] is None:
                                continue
                            x.update({"model": x["market"], "ev": None, "stake": None, "suspicious": False})
                    markets.append(x)
                item.update({"xg": [round(pred["xg"][0], 2), round(pred["xg"][1], 2)],
                             "counts": {k: round(v, 1) for k, v in pred["counts"].items()},
                             "markets": markets, "have_stats": have_stats,
                             "elo": [round(eh[1]), round(ea[1])]})
            else:
                no_elo += 1
                item.update({"xg": None, "elo": None, "market_only": True, "markets": market_only(row)})
            out.append(item)
    if no_elo:
        notes.append(f"{no_elo} pohárových zápasů nemá Elo rating (název týmu se nepodařilo spárovat), "
                     "zobrazeny jsou jen kurzy.")
    return out, skipped, notes



# ------------------------------------------------------------------ hokej ----
def hockey_season(today):
    y = today.year if today.month >= 8 else today.year - 1
    return f"{y}-{y + 1}", f"{y - 1}-{y}"


def _sportsdb(path):
    text = fetch(f"{SPORTSDB}/{path}", ttl=HOCKEY_TTL)
    try:
        data = json.loads(text) if text else None
    except ValueError:
        return None
    return data


def _event_utc(ev):
    ts = (ev.get("strTimestamp") or "").strip()
    for fmt, val in (("%Y-%m-%dT%H:%M:%S", ts[:19]),
                     ("%Y-%m-%d %H:%M:%S", f"{ev.get('dateEvent') or ''} {ev.get('strTime') or '00:00:00'}"[:19])):
        try:
            return datetime.strptime(val, fmt)
        except ValueError:
            pass
    return None


def _score(v):
    try:
        return int(v)
    except (TypeError, ValueError):
        return None


def load_hockey(today):
    """Vrací (zápasy, události, poznámky). Historie se průběžně ukládá do souboru, protože zdarma API dává jen výřez."""
    notes = []
    store = {}
    try:
        with open(HOCKEY_PATH, encoding="utf-8") as f:
            store = json.load(f)
    except (OSError, ValueError):
        store = {}
    got, seen_any = {}, False
    HOCKEY_INFO.clear()
    cur, prev = hockey_season(today)
    for path in (f"eventsseason.php?id={HOCKEY_LEAGUE_ID}&s={cur}", f"eventsseason.php?id={HOCKEY_LEAGUE_ID}&s={prev}",
                 f"eventspastleague.php?id={HOCKEY_LEAGUE_ID}", f"eventsnextleague.php?id={HOCKEY_LEAGUE_ID}"):
        data = _sportsdb(path)
        label = path.split("?")[0] + ("" if "season" not in path else " " + path.split("s=")[-1])
        if not data:
            HOCKEY_INFO.append(f"{label}: bez odpovědi / není JSON")
            continue
        evs = data.get("events") or data.get("results") or []
        HOCKEY_INFO.append(f"{label}: {len(evs)} událostí" + ("" if evs else f" (odpověď: {str(data)[:120]})"))
        for ev in evs:
            if not isinstance(ev, dict) or not ev.get("idEvent"):
                continue
            seen_any = True
            utc = _event_utc(ev)
            if not utc or not ev.get("strHomeTeam") or not ev.get("strAwayTeam"):
                continue
            got[str(ev["idEvent"])] = {"t": utc.strftime("%Y-%m-%dT%H:%M:%S"), "h": ev["strHomeTeam"].strip(),
                                       "a": ev["strAwayTeam"].strip(),
                                       "hg": _score(ev.get("intHomeScore")), "ag": _score(ev.get("intAwayScore"))}
    if not seen_any:
        notes.append("Hokej: nepodařilo se načíst data z TheSportsDB, použita jen dříve uložená historie.")
    store.update(got)
    if got:
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            with open(HOCKEY_PATH, "w", encoding="utf-8") as f:
                json.dump(store, f)
        except OSError:
            pass
    matches, events = [], []
    for e in store.values():
        try:
            utc = datetime.strptime(e["t"], "%Y-%m-%dT%H:%M:%S")
        except (KeyError, ValueError):
            continue
        events.append({"utc": utc, "home": e["h"], "away": e["a"]})
        if e.get("hg") is not None and e.get("ag") is not None and utc.date() <= today:
            matches.append({"date": utc.date(), "home": e["h"], "away": e["a"], "hg": e["hg"], "ag": e["ag"]})
    matches.sort(key=lambda m: m["date"])
    HOCKEY_INFO.append(f"uloženo celkem {len(events)} zápasů, odehraných {len(matches)}")
    return matches, events, notes


def hockey_model(matches, today):
    if not matches:
        return {"avg_h": 3.1, "avg_a": 2.8, "att": {}, "def": {}, "games": {}, "hist": {}, "n_matches": 0,
                "last_date": None, "prior": True}
    sw = shg = sag = 0.0
    for m in matches:
        m["w"] = 0.5 ** ((today - m["date"]).days / HALF_LIFE_DAYS)
        sw += m["w"]
        shg += m["w"] * m["hg"]
        sag += m["w"] * m["ag"]
    avg_h, avg_a = shg / sw, sag / sw
    avg_team = (avg_h + avg_a) / 2
    acc, hist = {}, {}
    for m in matches:
        for team, gf, ga, home in ((m["home"], m["hg"], m["ag"], True), (m["away"], m["ag"], m["hg"], False)):
            t = acc.setdefault(team, {"w": 0.0, "gf": 0.0, "ga": 0.0, "n": 0})
            t["w"] += m["w"]; t["gf"] += m["w"] * gf; t["ga"] += m["w"] * ga; t["n"] += 1
            hist.setdefault(team, []).append({"date": m["date"], "gf": gf, "ga": ga, "home": home})
    att, deff, games = {}, {}, {}
    for team, t in acc.items():
        att[team] = ((t["gf"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team
        deff[team] = ((t["ga"] + SHRINK_K * avg_team) / (t["w"] + SHRINK_K)) / avg_team
        games[team] = t["n"]
    return {"avg_h": avg_h, "avg_a": avg_a, "att": att, "def": deff, "games": games, "hist": hist,
            "n_matches": len(matches), "last_date": matches[-1]["date"].isoformat(), "prior": len(matches) < 30}


HOCKEY_MARKETS = [
    ("home", "Výhra domácích v základní hrací době (1)", "Výsledek (60 min)"),
    ("draw", "Remíza po 60 minutách (X)", "Výsledek (60 min)"),
    ("away", "Výhra hostů v základní hrací době (2)", "Výsledek (60 min)"),
    ("dc1x", "Domácí neprohrají za 60 min (1X)", "Výsledek (60 min)"),
    ("dcx2", "Hosté neprohrají za 60 min (X2)", "Výsledek (60 min)"),
    ("ml_home", "Vítěz zápasu: domácí (vč. prodloužení)", "Vítěz zápasu"),
    ("ml_away", "Vítěz zápasu: hosté (vč. prodloužení)", "Vítěz zápasu"),
] + [(f"{k}{str(l).replace('.', '')}", f"{n} {l} gólu", "Góly")
     for l in HOCKEY_LINES for k, n in (("over", "Over"), ("under", "Under"))] + [
    ("btts_yes", "Oba týmy skórují", "Góly"),
]


def hockey_pred(lh, la):
    m = score_matrix(lh, la, rho=0.0)
    p = dict.fromkeys(("home", "draw", "away"), 0.0)
    tot = {}
    btts = 0.0
    for i, row in enumerate(m):
        for j, v in enumerate(row):
            p["home" if i > j else ("draw" if i == j else "away")] += v
            tot[i + j] = tot.get(i + j, 0.0) + v
            if i and j:
                btts += v
    for l in HOCKEY_LINES:
        o = sum(v for t, v in tot.items() if t > l)
        p[f"over{str(l).replace('.', '')}"] = o
        p[f"under{str(l).replace('.', '')}"] = 1 - o
    p["btts_yes"] = btts
    p["dc1x"] = p["home"] + p["draw"]
    p["dcx2"] = p["draw"] + p["away"]
    dec = p["home"] + p["away"]
    p["ml_home"] = p["home"] + p["draw"] * (p["home"] / dec)
    p["ml_away"] = 1 - p["ml_home"]
    # rozdělení celkového počtu gólů: nejpravděpodobnější a očekávaný počet
    return {"xg": (lh, la), "p": p, "extra": [], "counts": {}, "market_list": HOCKEY_MARKETS}


def hockey_stats(model, team, target):
    h = model["hist"].get(team, [])
    l5, l10 = h[-5:], h[-10:]
    n10 = max(len(l10), 1)
    pct = lambda c: round(sum(1 for x in l10 if c(x)) / n10, 2)
    form = "".join("V" if x["gf"] > x["ga"] else "P" for x in l5)  # hokej nemá remízy po prodloužení
    return {"form": form, "points5": None, "gf10": _avg([x["gf"] for x in l10]),
            "ga10": _avg([x["ga"] for x in l10]), "cs10": pct(lambda x: x["ga"] == 0),
            "fts10": pct(lambda x: x["gf"] == 0), "over25_10": None, "btts10": pct(lambda x: x["gf"] > 0 and x["ga"] > 0),
            "over55_10": pct(lambda x: x["gf"] + x["ga"] >= 6), "tot10": _avg([x["gf"] + x["ga"] for x in l10]),
            "rest_days": (target - h[-1]["date"]).days if h else None, "games": len(h), "n10": len(l10),
            "league": "Extraliga"}


def hockey_matches(target, today):
    matches, events, notes = load_hockey(today)
    day = []
    for e in events:
        loc = prague_dt(e["utc"])
        if loc.date() == target:
            day.append((loc, e))
    if not day:
        notes.append(f"Hokej: ve zdroji (TheSportsDB) není pro tento den žádný zápas extraligy "
                     f"(uloženo {len(events)} zápasů, z toho {len(matches)} odehraných).")
        return [], 0, notes
    model = hockey_model(matches, today)
    out = []
    low = model["prior"] or len(matches) < 30
    for loc, e in sorted(day, key=lambda x: x[0]):
        home, away = e["home"], e["away"]
        lh = model["avg_h"] * model["att"].get(home, 1.0) * model["def"].get(away, 1.0)
        la = model["avg_a"] * model["att"].get(away, 1.0) * model["def"].get(home, 1.0)
        known = home in model["hist"] and away in model["hist"]
        pred = hockey_pred(lh, la)
        stats = None
        if known:
            stats = {"home": hockey_stats(model, home, target), "away": hockey_stats(model, away, target)}
        out.append({"league": HOCKEY_NAME, "time": loc.strftime("%H:%M"), "home": home, "away": away,
                    "xg": [round(lh, 2), round(la, 2)], "markets": evaluate(pred, {}), "has_odds": False,
                    "counts": {"goals": round(lh + la, 2)}, "low_data": low or not known,
                    "stats": stats, "motivation": None})
    if low:
        notes.append(f"Hokej: v uložené historii je zatím jen {len(matches)} odehraných zápasů, odhady jsou "
                     "hrubé (blízko průměru ligy). Zpřesní se, jak se historie doplňuje.")
    return out, 0, notes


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


def skip_reason(model, home, away):
    if not model:
        return "chybí historické výsledky ligy (nepodařilo se je stáhnout, nebo jich je málo)"
    for t in (home, away):
        if t not in model["att"]:
            return f"tým „{t}“ není v historii výsledků"
        if model["games"][t] < MIN_GAMES:
            return f"tým „{t}“ má jen {model['games'][t]} odehraných zápasů"
    return "model se nepodařilo spočítat"


def tips_for(target):
    global BOOKMAKER
    bm = load_config().get("bookmaker", "best")
    BOOKMAKER = bm if bm in BOOKMAKERS else "best"
    today = date.today()
    notes, out, avail = [], [], []
    skipped = 0
    all_day, day_supported = [], []
    diag = {"source_rows": 0, "source_dates": [], "day_total": 0, "unsupported": {}, "leagues": []}

    fixtures = read_csv(fetch(f"{BASE}/fixtures.csv"))
    if not fixtures:
        notes.append("Nepodařilo se stáhnout seznam ligových zápasů z football-data.co.uk. "
                     "Zkontroluj připojení k internetu.")
    else:
        avail = sorted({parse_date(r.get("Date")) for r in fixtures if parse_date(r.get("Date"))})
        diag["source_rows"] = len(fixtures)
        diag["source_dates"] = [d.isoformat() for d in avail][:20]
        all_day = [r for r in fixtures if parse_date(r.get("Date")) == target]
        day_supported = [r for r in all_day if r.get("Div") in LEAGUES]
        diag["day_total"] = len(all_day)
        for r in all_day:
            if r.get("Div") not in LEAGUES:
                code = (r.get("Div") or "?").strip() or "?"
                diag["unsupported"][code] = diag["unsupported"].get(code, 0) + 1
        per = {}
        for r in day_supported:
            div = r["Div"]
            model = get_model(div, today)
            home, away = (r.get("HomeTeam") or "").strip(), (r.get("AwayTeam") or "").strip()
            info = per.setdefault(div, {"league": LEAGUES[div], "fixtures": 0, "modeled": 0,
                                        "results": model["n_matches"] if model else 0,
                                        "last_result": model["last_date"] if model else None, "skipped": []})
            info["fixtures"] += 1
            pred = predict(model, home, away) if (model and home and away) else None
            if not pred:
                skipped += 1
                info["skipped"].append({"match": f"{home} – {away}", "reason": skip_reason(model, home, away)})
                continue
            info["modeled"] += 1
            out.append({
                "league": LEAGUES[div],
                "div": div,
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
        diag["leagues"] = list(per.values())

    cup_out, cup_skipped, cup_notes = cup_matches(target, today)
    out += cup_out
    skipped += cup_skipped
    notes += cup_notes
    try:
        h_out, h_skipped, h_notes = hockey_matches(target, today)
    except Exception as e:  # noqa - hokej nesmí shodit fotbal
        h_out, h_skipped, h_notes = [], 0, [f"Hokej: chyba při zpracování ({type(e).__name__})."]
    out += h_out
    skipped += h_skipped
    HOCKEY_INFO.extend(h_notes)   # hokej hlásí jen v technických podrobnostech

    for m in out:
        m["date"] = target.isoformat()
    if target >= datetime.now().date():
        record_odds(out, target.isoformat())
    out.sort(key=lambda m: m["time"])
    order = list(LEAGUES.values()) + list(CUPS.values()) + [HOCKEY_NAME]
    diag["hockey"] = list(HOCKEY_INFO)
    res = {"matches": out, "skipped": skipped, "date": target.isoformat(), "notes": notes, "diag": diag,
           "competitions": [c for c in order if any(m["league"] == c for m in out)]}
    if not out:
        if not fixtures:
            res["message"] = "Seznam zápasů se nepodařilo načíst, zkontroluj připojení k internetu."
        elif day_supported:
            res["message"] = (f"Zdroj má pro tento den {len(day_supported)} zápasů z podporovaných lig, "
                              "ale u žádného se nepodařilo spočítat model (podrobnosti níže).")
        elif all_day:
            codes = ", ".join(f"{k} ({v})" for k, v in diag["unsupported"].items())
            res["message"] = (f"Zdroj má pro tento den {len(all_day)} zápasů, ale jen z lig, které aplikace "
                              f"nezobrazuje: {codes}.")
        else:
            res["message"] = "Zdroj dat nemá pro tento den žádné zápasy z podporovaných lig."
        res["available_dates"] = [d.isoformat() for d in avail if d >= today][:14]
    return res



# ------------------------------------------------------------ zpětný test ----
BT_STATE = {"running": False, "progress": "", "error": None}
BT_LOCK = threading.Lock()


def calib_weight():
    """Váha trhu: výsledek zpětného testu, pokud je z dost zápasů, jinak výchozí hodnota."""
    try:
        c = load_config().get("calib")
        if isinstance(c, dict) and int(c.get("n", 0)) >= 150:
            return min(0.95, max(0.2, float(c["w"])))
    except (TypeError, ValueError):
        pass
    return MARKET_WEIGHT


def _roi(bets):
    n = len(bets)
    return {"n": n, "roi": round(sum(b[1] for b in bets) / n, 4) if n else None}


def run_backtest(today, progress=lambda t: None):
    """Projde odehrané zápasy aktuální sezóny. Model se pro každý zápas počítá jen z dat před ním.
    Hledá váhu trhu s nejnižší chybou a ukáže, jak by dopadly sázky podle našich pravidel."""
    samples = []
    for k, (div, name) in enumerate(LEAGUES.items(), 1):
        progress(f"Počítám {name} ({k}/{len(LEAGUES)})…")
        ms = load_results(div, today)
        idx = [i for i, m in enumerate(ms) if m["cur"] and m.get("odds")][-250:]
        model, last = None, None
        for i in idx:
            m = ms[i]
            if last is None or (m["date"] - last).days >= 7:
                model = build_model([x for x in ms[:i] if x["date"] < m["date"]], m["date"])
                last = m["date"]
            if not model:
                continue
            pred = predict(model, m["home"], m["away"])
            if not pred:
                continue
            fk = fair_probs(m["odds"])
            out3 = 0 if m["hg"] > m["ag"] else (1 if m["hg"] == m["ag"] else 2)
            row = {"m3": [pred["p"]["home"], pred["p"]["draw"], pred["p"]["away"]],
                   "k3": [fk["home"], fk["draw"], fk["away"]],
                   "o3": [m["odds"]["home"], m["odds"]["draw"], m["odds"]["away"]], "out3": out3, "ou": None}
            if m.get("ou"):
                fo = fair_probs(m["ou"])
                row["ou"] = {"m": [pred["p"]["over25"], pred["p"]["under25"]], "k": [fo["over25"], fo["under25"]],
                             "o": [m["ou"]["over25"], m["ou"]["under25"]], "out": 0 if m["hg"] + m["ag"] >= 3 else 1}
            samples.append(row)
    n = len(samples)
    if n < 60:
        raise UpdateError(f"Pro test je v datech málo odehraných zápasů s kurzy ({n}). Zkus to později nebo zkontroluj připojení.")

    def loss(w):
        t = 0.0
        for r in samples:
            t += -math.log(max((1 - w) * r["m3"][r["out3"]] + w * r["k3"][r["out3"]], 1e-9))
            if r["ou"]:
                o = r["ou"]
                t += -math.log(max((1 - w) * o["m"][o["out"]] + w * o["k"][o["out"]], 1e-9))
        return t / n

    grid = [i / 20 for i in range(21)]
    losses = {w: loss(w) for w in grid}
    best = min(grid, key=lambda w: losses[w])

    def bets_for(w):
        res = []
        for r in samples:
            legs = [(r["m3"][j], r["k3"][j], r["o3"][j], j == r["out3"]) for j in range(3)]
            if r["ou"]:
                o = r["ou"]
                legs += [(o["m"][j], o["k"][j], o["o"][j], j == o["out"]) for j in range(2)]
            for pm, pk, odds, won in legs:
                used = (1 - w) * pm + w * pk
                ev = used * odds - 1
                if 0.03 <= ev <= SUSPICIOUS_EV:
                    res.append((odds, (odds - 1) if won else -1.0))
        return res

    mine = bets_for(best)
    return {"n": n, "w": best, "date": today.isoformat(),
            "ll_model": round(losses[0.0], 4), "ll_market": round(losses[1.0], 4), "ll_best": round(losses[best], 4),
            "bets": _roi(mine), "bets_low": _roi([b for b in mine if b[0] <= 1.5]),
            "bets_model_only": _roi(bets_for(0.0))}


def _bt_thread():
    try:
        res = run_backtest(date.today(), lambda t: BT_STATE.update(progress=t))
        cfg = load_config()
        cfg["calib"] = res
        save_config(cfg)
        BT_STATE.update(error=None, progress="Hotovo.")
    except UpdateError as e:
        BT_STATE.update(error=str(e), progress="")
    except Exception as e:  # noqa
        BT_STATE.update(error=f"Test selhal: {e}", progress="")
    finally:
        BT_STATE["running"] = False


def start_backtest():
    with BT_LOCK:
        if BT_STATE["running"]:
            return False
        BT_STATE.update(running=True, error=None, progress="Stahuji data…")
    threading.Thread(target=_bt_thread, daemon=True).start()
    return True


def backtest_status():
    c = load_config().get("calib")
    return {"running": BT_STATE["running"], "progress": BT_STATE["progress"], "error": BT_STATE["error"],
            "result": c if isinstance(c, dict) else None, "weight": calib_weight(), "default": MARKET_WEIGHT}


# ----------------------------------------------------------- můj tiket ----
_TK_LOCK = threading.Lock()
LEG_STATES = ("open", "won", "lost", "void")


def leg_result(key, m):
    """Výsledek jedné sázky podle skutečného výsledku zápasu: won / lost / void, nebo None (neumíme poznat)."""
    try:
        hg, ag = int(m["hg"]), int(m["ag"])
    except (KeyError, TypeError, ValueError):
        return None
    t = hg + ag
    if key in ("dnb_home", "dnb_away"):
        if hg == ag:
            return "void"
        return "won" if (hg > ag) == (key == "dnb_home") else "lost"
    simple = {
        "home": hg > ag, "draw": hg == ag, "away": hg < ag,
        "dc1x": hg >= ag, "dcx2": ag >= hg, "dc12": hg != ag,
        "btts_yes": hg > 0 and ag > 0, "btts_no": not (hg > 0 and ag > 0),
        "h_o05": hg >= 1, "h_o15": hg >= 2, "a_o05": ag >= 1, "a_o15": ag >= 2,
        "h_wtn": hg > ag and ag == 0, "a_wtn": ag > hg and hg == 0,
        "ah_h_p15": hg - ag >= -1, "ah_a_p15": ag - hg >= -1,
        "h_m15": hg - ag >= 2, "a_m15": ag - hg >= 2,
    }
    if key in simple:
        return "won" if simple[key] else "lost"
    mo = re.fullmatch(r"(over|under)(\d)(\d)", key)
    if mo:
        line = float(f"{mo.group(2)}.{mo.group(3)}")
        return "won" if (t > line) == (mo.group(1) == "over") else "lost"
    mo = re.fullmatch(r"(yc|co|fo)_(over|under)(\d+(?:\.\d+)?)", key)
    if mo:
        a, b = {"yc": ("hy", "ay"), "co": ("hc", "ac"), "fo": ("hf", "af")}[mo.group(1)]
        if m.get(a) is None or m.get(b) is None:
            return None
        return "won" if (m[a] + m[b] > float(mo.group(3))) == (mo.group(2) == "over") else "lost"
    return None


def leg_actual(key, m):
    """Skutečný počet, o který se sázka opírala, např. „rohů: 11 (6:5)“ nebo „skóre 2:1“."""
    try:
        hg, ag = int(m["hg"]), int(m["ag"])
    except (KeyError, TypeError, ValueError):
        return ""
    mo = re.fullmatch(r"(yc|co|fo)_(?:over|under)\d+(?:\.\d+)?", key)
    if mo:
        a, b = {"yc": ("hy", "ay"), "co": ("hc", "ac"), "fo": ("hf", "af")}[mo.group(1)]
        if m.get(a) is None or m.get(b) is None:
            return f"skóre {hg}:{ag}"
        name = {"yc": "žlutých karet", "co": "rohů", "fo": "faulů"}[mo.group(1)]
        return f"{name}: {m[a] + m[b]} ({m[a]}:{m[b]})"
    if re.fullmatch(r"(over|under)\d\d", key):
        return f"gólů: {hg + ag} ({hg}:{ag})"
    return f"skóre {hg}:{ag}"


def _txt(v, n):
    return str(v if v is not None else "").strip()[:n]


def _num(v, lo, hi, what):
    try:
        x = float(v)
    except (TypeError, ValueError):
        raise ValueError(f"{what}: neplatné číslo.")
    if not math.isfinite(x) or x < lo or x > hi:
        raise ValueError(f"{what}: hodnota mimo rozsah.")
    return x


def clean_ticket(t):
    if not isinstance(t, dict):
        raise ValueError("Neplatný tiket.")
    legs = t.get("legs")
    if not isinstance(legs, list) or len(legs) > 30:
        raise ValueError("Tiket má neplatné sázky.")
    out_legs = []
    for l in legs:
        if not isinstance(l, dict):
            raise ValueError("Neplatná sázka.")
        odds = l.get("odds")
        odds = None if odds in (None, "") else round(_num(odds, 1.01, 1000, "Kurz"), 3)
        st = l.get("status") if l.get("status") in LEG_STATES else "open"
        out_legs.append({"div": _txt(l.get("div"), 8), "league": _txt(l.get("league"), 60),
                         "date": _txt(l.get("date"), 10), "time": _txt(l.get("time"), 6),
                         "home": _txt(l.get("home"), 80), "away": _txt(l.get("away"), 80),
                         "key": _txt(l.get("key"), 40), "label": _txt(l.get("label"), 120),
                         "odds": odds, "status": st, "auto": bool(l.get("auto")), "actual": _txt(l.get("actual"), 60),
                         "odds0": (round(_num(l["odds0"], 1.01, 1000, "Kurz"), 3) if l.get("odds0") not in (None, "") else None),
                         "edited": bool(l.get("edited")),
                         "p": (round(float(l["p"]), 4) if isinstance(l.get("p"), (int, float)) and not isinstance(l.get("p"), bool) and 0 < l["p"] < 1 else None)})
    stake = _num(t.get("stake") or 0, 0, 10_000_000, "Vklad")
    return {"id": _txt(t.get("id"), 40) or secrets.token_hex(6), "created": _txt(t.get("created"), 30),
            "placed": bool(t.get("placed")), "stake": round(stake, 2), "legs": out_legs,
            "note": _txt(t.get("note"), 200),
            "cashout": (round(_num(t["cashout"], 0, 10_000_000, "Výběr předem"), 2) if t.get("cashout") not in (None, "") else None)}


def ticket_calc(t):
    """Dopočítá celkový kurz, stav a výhru. Stav se nikdy nebere od klienta, vždy se počítá znovu."""
    live = [l for l in t["legs"] if l["status"] != "void"]
    odds = 1.0
    for l in live:
        odds *= l["odds"] or 0
    odds = round(odds, 3) if live and all(l["odds"] for l in live) else None
    if not t["placed"]:
        state = "draft"
    elif t.get("cashout") is not None:
        state = "cashout"
    elif any(l["status"] == "lost" for l in t["legs"]):
        state = "lost"
    elif any(l["status"] == "open" for l in t["legs"]):
        state = "open"
    elif not live:
        state = "void"
    else:
        state = "won"
    payout = {"won": (t["stake"] * odds if odds else 0), "void": t["stake"], "lost": 0, "cashout": t.get("cashout")}.get(state)
    return {**t, "odds_total": odds, "state": state,
            "payout": round(payout, 2) if payout is not None else None,
            "profit": round(payout - t["stake"], 2) if payout is not None else None}


def load_tickets():
    try:
        with open(TICKETS_PATH, encoding="utf-8") as f:
            raw = json.load(f)
        return [clean_ticket(t) for t in raw][:300] if isinstance(raw, list) else []
    except (OSError, ValueError):
        return []


def save_tickets(items):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = TICKETS_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(items, f, ensure_ascii=False, indent=1)
    os.replace(tmp, TICKETS_PATH)


def settle_tickets(items, today=None, loader=None):
    """Doplní výsledky u otevřených sázek na vsazených tiketech. Vrací počet změn."""
    today = today or datetime.now().date()
    loader = loader or load_results
    cache, changed = {}, 0
    for t in items:
        if not t["placed"]:
            continue
        for l in t["legs"]:
            if not l["div"] or not l["key"] or (l["status"] != "open" and not (l["auto"] and not l.get("actual"))):
                continue
            try:
                d = datetime.strptime(l["date"], "%Y-%m-%d").date()
            except ValueError:
                continue
            if d > today:
                continue
            if l["div"] not in cache:
                try:
                    cache[l["div"]] = loader(l["div"], today)
                except Exception:  # noqa - bez dat zůstane sázka otevřená
                    cache[l["div"]] = []
            for m in cache[l["div"]]:
                if m["date"] == d and m["home"] == l["home"] and m["away"] == l["away"]:
                    r = leg_result(l["key"], m)
                    if r:
                        if l["status"] == "open":
                            l["status"], l["auto"] = r, True
                        l["actual"] = leg_actual(l["key"], m)
                        changed += 1
                    break
    return changed


def tickets_payload(settle=False, today=None, loader=None):
    with _TK_LOCK:
        items = load_tickets()
    if settle:
        if settle_tickets(items, today=today, loader=loader):        # síť běží mimo zámek
            sig = lambda l: (l["key"], l["home"], l["away"], l["date"])
            with _TK_LOCK:
                cur = load_tickets()       # mezitím mohl uživatel tikety upravit, slučujeme do aktuálního stavu
                done = {t["id"]: t for t in items if t["placed"]}
                changed = False
                for t in cur:
                    src = done.get(t["id"])
                    if not (src and t["placed"]):
                        continue
                    for l in t["legs"]:
                        for sl in src["legs"]:
                            if sig(sl) != sig(l) or not sl["auto"]:
                                continue
                            if l["status"] == "open" and sl["status"] != "open":
                                l["status"], l["auto"] = sl["status"], True
                                changed = True
                            if sl.get("actual") and not l.get("actual") and l["auto"]:
                                l["actual"] = sl["actual"]
                                changed = True
                            break
                if changed:
                    save_tickets(cur)
                items = cur
    return [ticket_calc(t) for t in items]


def clean_wallet(raw):
    if not isinstance(raw, list) or len(raw) > 3000:
        raise ValueError("Neplatná historie konta.")
    out = []
    for x in raw:
        if not isinstance(x, dict) or x.get("type") not in ("deposit", "withdraw"):
            raise ValueError("Neplatný pohyb na kontě.")
        out.append({"id": _txt(x.get("id"), 40) or secrets.token_hex(6), "type": x["type"],
                    "amount": round(_num(x.get("amount"), 0.01, 10_000_000, "Částka"), 2),
                    "date": _txt(x.get("date"), 16), "note": _txt(x.get("note"), 60)})
    return out


def load_wallet():
    try:
        with open(WALLET_PATH, encoding="utf-8") as f:
            return clean_wallet(json.load(f))
    except (OSError, ValueError):
        return []


def save_wallet(items):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = WALLET_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(items, f, ensure_ascii=False, indent=1)
    os.replace(tmp, WALLET_PATH)


# ------------------------------------------------ pohyb kurzů, export, záloha ----
_OH_LOCK = threading.Lock()


def record_odds(matches, date_iso):
    """Zapamatuje si první kurz, který jsme u zápasu viděli, a ke každému trhu přidá `move` (změna od té doby)."""
    try:
        with _OH_LOCK:
            try:
                with open(ODDS_HIST_PATH, encoding="utf-8") as f:
                    hist = json.load(f)
            except (OSError, ValueError):
                hist = {}
            if not isinstance(hist, dict):
                hist = {}
            cutoff = (datetime.now().date() - timedelta(days=4)).isoformat()
            n0 = len(hist)
            hist = {k: v for k, v in hist.items() if isinstance(v, dict) and k[:10] >= cutoff}
            changed = len(hist) != n0
            for m in matches:
                first = hist.setdefault(f"{date_iso}|{m['league']}|{m['home']}|{m['away']}", {})
                for x in m.get("markets", []):
                    if not x.get("odds"):
                        continue
                    f0 = first.get(x["key"])
                    if f0 is None:
                        first[x["key"]] = x["odds"]
                        changed = True
                    elif f0 > 0:
                        x["move"] = round(x["odds"] / f0 - 1, 3)
            if changed:
                os.makedirs(DATA_DIR, exist_ok=True)
                tmp = ODDS_HIST_PATH + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(hist, f)
                os.replace(tmp, ODDS_HIST_PATH)
    except Exception:  # noqa - historie kurzů je jen bonus
        pass


def export_dir():
    d = os.environ.get("SAZKOVY_EXPORT")
    if not d:
        docs = os.path.join(os.path.expanduser("~"), "Documents")
        d = os.path.join(docs if os.path.isdir(docs) else DATA_DIR, "SazkovySkener")
    os.makedirs(d, exist_ok=True)
    return d


def _csv_cell(v):
    v = "" if v is None else str(v)
    if v[:1] in ("=", "+", "-", "@"):      # ochrana proti spuštění vzorce v Excelu
        v = "'" + v
    return v


def _write_csv(path, header, rows):
    with open(path, "w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(header)
        for r in rows:
            w.writerow([_csv_cell(x) if not isinstance(x, (int, float)) else str(x).replace(".", ",") for x in r])


def export_csv():
    d = export_dir()
    with _TK_LOCK:
        tks = [ticket_calc(t) for t in load_tickets()]
        wal = load_wallet()
    _write_csv(os.path.join(d, "tikety.csv"),
               ["Datum", "Stav", "Počet sázek", "Celkový kurz", "Vklad Kč", "Vyplaceno Kč", "Zisk Kč"],
               [[t["created"], t["state"], len(t["legs"]), t["odds_total"], t["stake"], t["payout"], t["profit"]] for t in tks])
    _write_csv(os.path.join(d, "sazky.csv"),
               ["Tiket", "Liga", "Datum zápasu", "Zápas", "Sázka", "Kurz", "Stav", "Model pravděpodobnost", "Skutečnost"],
               [[t["created"], l["league"], l["date"], f'{l["home"]} – {l["away"]}', l["label"], l["odds"], l["status"], l.get("p"), l.get("actual")]
                for t in tks for l in t["legs"]])
    _write_csv(os.path.join(d, "konto.csv"), ["Datum", "Typ", "Částka Kč"],
               [[x["date"], "vklad" if x["type"] == "deposit" else "výběr", x["amount"]] for x in wal])
    return d, ["tikety.csv", "sazky.csv", "konto.csv"]


BACKUP_RE = re.compile(r"zaloha-\d{8}-\d{4}(?:-\d+)?\.zip")


def make_backup():
    d = export_dir()
    name = datetime.now().strftime("zaloha-%Y%m%d-%H%M.zip")
    n = 1
    while os.path.exists(os.path.join(d, name)):
        n += 1
        name = datetime.now().strftime("zaloha-%Y%m%d-%H%M") + f"-{n}.zip"
    with _TK_LOCK, zipfile.ZipFile(os.path.join(d, name), "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("tickets.json", json.dumps(load_tickets(), ensure_ascii=False))
        z.writestr("wallet.json", json.dumps(load_wallet(), ensure_ascii=False))
    return d, name


def list_backups():
    try:
        return sorted((f for f in os.listdir(export_dir()) if BACKUP_RE.fullmatch(f)), reverse=True)[:20]
    except OSError:
        return []


def restore_backup(name):
    if not isinstance(name, str) or not BACKUP_RE.fullmatch(name):
        raise UpdateError("Neplatný název zálohy.")
    path = os.path.join(export_dir(), name)
    if not os.path.isfile(path):
        raise UpdateError("Záloha neexistuje.")
    try:
        with zipfile.ZipFile(path) as z:
            infos = {i.filename: i for i in z.infolist()}
            if set(infos) - {"tickets.json", "wallet.json"} or "tickets.json" not in infos or "wallet.json" not in infos:
                raise UpdateError("Záloha má neočekávaný obsah.")
            if any(i.file_size > 5_000_000 for i in infos.values()):
                raise UpdateError("Záloha je příliš velká.")
            tks = [clean_ticket(t) for t in json.loads(z.read("tickets.json"))][:300]
            wal = clean_wallet(json.loads(z.read("wallet.json")))
    except (zipfile.BadZipFile, ValueError, TypeError):
        raise UpdateError("Zálohu se nepodařilo přečíst.")
    make_backup()    # pojistka: nejdřív uložit současný stav
    with _TK_LOCK:
        save_tickets(tks)
        save_wallet(wal)
    return len(tks), len(wal)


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
<script>
  try{ const t = localStorage.getItem('theme'); if(t) document.documentElement.setAttribute('data-theme', t); }catch(e){}
</script>
<style>
  /* Černé pozadí, žlutá karta jako značka tipu. Domácí = tyrkysová, remíza = šedá, hosté = oranžová. */
  :root{
    color-scheme:dark;
    --bg:#070807; --surface:#101310; --raise:#181c19; --line:#262c28; --line2:#3d4841;
    --txt:#f3f6f4; --mut:#a0aea6; --faint:#6f7d75; --ink:#070807;
    --yellow:#f5d84a; --yellow-ink:#241d00; --red:#ff6b57; --ok:#6fe3a2;
    --home:#5fd3bd; --draw:#5b6f65; --away:#ff9a62; --stripe:transparent; --fgc:#f3f6f4; --bgc:#070807;
    --display:Bahnschrift,"Segoe UI Variable Display","Segoe UI",system-ui,sans-serif;
    --body:"Segoe UI Variable Text","Segoe UI",system-ui,-apple-system,Roboto,sans-serif;
  }
  :root[data-theme="light"]{
    color-scheme:light;
    --bg:#f1f4f2; --surface:#ffffff; --raise:#f5f8f6; --line:#d9e2dc; --line2:#bccbc2;
    --txt:#12251e; --mut:#4d645a; --faint:#7b9087; --ink:#ffffff;
    --yellow:#f0c928; --yellow-ink:#2b2400; --red:#c4412c; --ok:#14794a;
    --home:#12806b; --draw:#b5c2ba; --away:#c9631f; --fgc:#12251e; --bgc:#ffffff;
  }
  *{box-sizing:border-box}
  [hidden]{display:none !important}
  body{margin:0;color:var(--txt);font:15px/1.5 var(--body);background:var(--bg);-webkit-font-smoothing:antialiased}
  button,input,select{font:inherit;color:inherit}
  button{cursor:pointer}
  svg{flex:none}
  :focus-visible{outline:2px solid var(--yellow);outline-offset:2px;border-radius:6px}
  .wrap{max-width:1240px;margin:0 auto;padding:0 20px}

  /* ---- horní lišta s travnatými pruhy */
  .top{background:repeating-linear-gradient(90deg,var(--stripe) 0 64px,transparent 64px 128px),var(--surface);border-bottom:1px solid var(--line)}
  .topin{display:flex;align-items:center;gap:14px 20px;flex-wrap:wrap;padding-top:12px;padding-bottom:12px}
  .brand{display:flex;align-items:center;gap:10px;margin-right:auto}
  .brand svg{color:var(--home)}
  h1{margin:0;font:600 19px/1.1 var(--display);letter-spacing:.01em}
  .ver{display:block;color:var(--faint);font-size:12px;margin-top:2px}
  .daynav{display:flex;align-items:center;gap:6px}
  .tools{display:flex;gap:6px}
  .btn{display:inline-flex;align-items:center;gap:7px;background:var(--raise);border:1px solid var(--line);border-radius:9px;padding:7px 12px;
    transition:border-color .12s,background .12s}
  .btn:hover{border-color:var(--line2)}
  .btn.fill{background:var(--txt);border-color:var(--txt);color:var(--bg);font-weight:600}
  .btn.sq{padding:7px 9px}
  .btn.on{background:var(--txt);border-color:var(--txt);color:var(--bg);font-weight:600}
  .field{background:var(--raise);border:1px solid var(--line);border-radius:9px;padding:6px 9px;outline:none}
  .field:focus{border-color:var(--line2)}
  input[type=date]{min-width:140px}

  /* ---- upozornění a nastavení */
  .notice{display:flex;gap:10px;align-items:center;flex-wrap:wrap;padding:10px 14px;border-radius:10px;border:1px solid var(--line);
    background:var(--surface);margin:12px 0 0;font-size:14px}
  .notice.warn{border-color:color-mix(in srgb,var(--yellow) 55%,var(--line));background:color-mix(in srgb,var(--yellow) 8%,var(--surface))}
  .notice.warn svg{color:var(--yellow)}
  .notice.upd{border-color:var(--home)}
  .panel{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:16px;margin-top:12px}
  .grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px;margin-bottom:12px}
  @media (max-width:700px){.grid2{grid-template-columns:1fr}}
  .lbl{display:block;color:var(--mut);font-size:13px}
  .lbl .field{display:block;width:100%;margin-top:6px}
  .dim{color:var(--mut)}

  /* ---- ovládání: pohled + filtry */
  .bar{position:sticky;top:0;z-index:20;background:var(--bg);border-bottom:1px solid var(--line);margin:0 -16px;padding:10px 16px 0}
  .barrow{display:flex;flex-wrap:wrap;gap:10px 24px;align-items:center;justify-content:space-between}
  .views{display:flex;gap:2px;background:var(--surface);border:1px solid var(--line);border-radius:10px;padding:3px}
  .views button{background:transparent;border:0;border-radius:7px;padding:6px 16px;color:var(--mut);display:flex;gap:8px;align-items:center}
  .views button.on{background:var(--txt);color:var(--bg);font-weight:600}
  .n{font:600 12px var(--display);opacity:.8}
  .filters{display:flex;flex-wrap:wrap;gap:8px 22px}
  .fg{display:flex;align-items:center;gap:8px}
  .fl{color:var(--mut);font-size:13px}
  .chips{display:flex;gap:4px}
  .chip{background:transparent;border:1px solid var(--line);border-radius:999px;padding:3px 11px;color:var(--mut);font-size:13px}
  .chip:hover{border-color:var(--line2);color:var(--txt)}
  .chip[aria-pressed=true]{background:var(--txt);border-color:var(--txt);color:var(--bg);font-weight:600}
  .tabs{display:flex;gap:2px;overflow-x:auto;scrollbar-width:none;margin-top:8px}
  .tabs::-webkit-scrollbar{display:none}
  .tab{flex:none;background:transparent;border:0;border-bottom:3px solid transparent;padding:8px 12px 7px;color:var(--mut);white-space:nowrap;display:flex;gap:7px;align-items:center}
  .tab:hover{color:var(--txt)}
  .tab.on{color:var(--txt);border-bottom-color:var(--yellow);font-weight:600}
  .mark{display:inline-block;width:9px;height:13px;border-radius:2px;background:var(--yellow)}

  main{padding:18px 0 40px}
  .h2{font:600 22px/1.2 var(--display);margin:4px 0 2px;letter-spacing:.01em}
  .lead{color:var(--mut);margin:0 0 14px;font-size:14px}
  .sect{margin-top:26px}

  /* ---- řádky: tipy i zápasy */
  .list{display:flex;flex-direction:column;gap:8px}
  .row{background:var(--surface);border:1px solid var(--line);border-radius:12px;overflow:hidden}
  .row.open{border-color:var(--line2)}
  .head{display:grid;align-items:center;gap:6px 16px;width:100%;text-align:left;background:transparent;border:0;padding:12px 14px}
  .head:hover{background:var(--raise)}
  .chev{color:var(--faint);transition:transform .15s}
  .row.open .chev{transform:rotate(180deg)}
  .ycard{display:block;width:16px;height:22px;border-radius:3px;background:var(--yellow);box-shadow:0 1px 0 rgba(0,0,0,.25);transform:rotate(-6deg)}
  .ycard.s{background:var(--red)}

  /* řádek tipu */
  .head.t{grid-template-columns:22px minmax(0,1fr) auto auto auto 18px}
  .what b{display:block;font-size:16px;line-height:1.3}
  .what span{display:inline-block;color:var(--mut);font-size:13px;margin-right:12px}
  .fig{text-align:right;min-width:56px}
  .fig b{display:block;font:600 19px/1.15 var(--display);font-variant-numeric:tabular-nums}
  .fig small{display:block;color:var(--faint);font-size:11.5px}
  .fig.ev b{color:var(--ok)}
  .warnline{grid-column:2/-1;color:var(--red);font-size:12.5px}
  @media (max-width:680px){
    .head.t{grid-template-columns:22px minmax(0,1fr) auto 18px}
    .head.t .fig.ev,.head.t .fig.st{display:none}
  }

  /* řádek zápasu */
  .head.m{grid-template-columns:54px minmax(0,1fr) minmax(150px,230px) 34px 18px}
  .time{font:600 18px var(--display);font-variant-numeric:tabular-nums}
  .lg{display:block;color:var(--faint);font-size:11.5px;line-height:1.2;margin-top:1px}
  .teams b{display:block;font-weight:600;line-height:1.3;overflow-wrap:anywhere}
  .teams span{display:block;color:var(--mut);line-height:1.3;overflow-wrap:anywhere}
  .prob .bar3{display:flex;height:8px;gap:2px}
  .prob .bar3 i{display:block;border-radius:2px}
  .prob .nums{display:flex;justify-content:space-between;margin-top:4px;font:600 13px var(--display);font-variant-numeric:tabular-nums}
  .h{background:var(--home)}.d{background:var(--draw)}.a{background:var(--away)}
  .nums .nh{color:var(--home)}.nums .nd{color:var(--mut)}.nums .na{color:var(--away)}
  .flag{display:flex;justify-content:center}
  @media (max-width:680px){
    .head.m{grid-template-columns:46px minmax(0,1fr) 18px}
    .head.m .prob{grid-column:2/3}
    .head.m .flag{display:none}
  }

  /* ---- detail zápasu */
  .det{padding:4px 14px 16px;border-top:1px solid var(--line)}
  .det h3{font:600 15px var(--display);margin:18px 0 8px;letter-spacing:.01em}
  .figs{display:flex;flex-wrap:wrap;gap:8px}
  .box{background:var(--raise);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:110px}
  .box b{display:block;font:600 24px/1.15 var(--display);font-variant-numeric:tabular-nums}
  .box small{color:var(--mut);font-size:12.5px}
  .note{color:var(--mut);font-size:13px;margin:10px 0 0}
  .tipc{display:flex;gap:12px;align-items:center;padding:8px 0;border-bottom:1px solid var(--line)}
  .tipc:last-child{border-bottom:0}
  .tipc .tx{flex:1;min-width:0}
  .tipc .tx span{display:block;color:var(--mut);font-size:12.5px}
  .cand{display:flex;justify-content:space-between;gap:14px;padding:7px 0;border-bottom:1px solid var(--line);font-size:14px}
  .cand:last-child{border-bottom:0}
  .cand span:last-child{color:var(--mut);text-align:right}
  .cand b{font-family:var(--display);color:var(--txt)}

  .cmph,.cr{display:grid;grid-template-columns:1fr 150px 1fr;gap:12px;align-items:center}
  .cmph{font-weight:600;margin-bottom:4px}
  .cmph > div:last-child{text-align:right}
  .cmph small{display:block;color:var(--faint);font-weight:400;font-size:12px}
  .cr{padding:5px 0;border-top:1px solid var(--line)}
  .cl{text-align:center;color:var(--mut);font-size:13px}
  .cv b{font:600 15px var(--display);font-variant-numeric:tabular-nums;color:var(--mut)}
  .cv.win b{color:var(--txt)}
  .cv i{display:block;height:4px;border-radius:2px;background:var(--line2);margin-top:3px}
  .cv.win i{background:var(--yellow)}
  .cv.r{text-align:right}.cv.r i{margin-left:auto}
  .f{display:inline-block;width:20px;height:20px;border-radius:5px;text-align:center;line-height:20px;font-size:11px;font-weight:700;color:#fff;margin-right:3px}
  .cv.r .f{margin:0 0 0 3px}
  .fV{background:#238a55}.fR{background:#66756d}.fP{background:#c4412c}
  @media (max-width:560px){.cmph,.cr{grid-template-columns:1fr 96px 1fr;gap:8px}.cl{font-size:12px}}

  .mots{display:grid;grid-template-columns:1fr 1fr;gap:10px}
  @media (max-width:640px){.mots{grid-template-columns:1fr}}
  .mc{background:var(--raise);border:1px solid var(--line);border-radius:10px;padding:10px 12px}
  .mn{display:flex;justify-content:space-between;align-items:center;gap:8px;color:var(--mut);font-size:13px}
  .mt{font-weight:600;margin-top:3px}
  .md{color:var(--mut);font-size:12.5px;margin-top:2px}
  .lv{font-size:12px;border-radius:999px;padding:1px 9px;border:1px solid var(--line);white-space:nowrap}
  .lv-hi{color:var(--ok);border-color:currentColor}
  .lv-mid{color:var(--yellow);border-color:currentColor}
  .lv-lo{color:var(--mut)}

  details.more{margin-top:18px}
  details.more > summary{cursor:pointer;color:var(--txt);font-weight:600;padding:2px 0}
  .tw{overflow-x:auto;margin-top:8px}
  table{width:100%;border-collapse:collapse;font-size:13px}
  th{color:var(--faint);font-weight:500;text-align:right;padding:6px 8px;white-space:nowrap}
  td{padding:6px 8px;text-align:right;border-top:1px solid var(--line);white-space:nowrap;font-variant-numeric:tabular-nums}
  th:first-child,td:first-child{text-align:left}
  tr.gr td{text-align:left;font:600 14px var(--display);border-top:0;padding-top:14px}
  .pos{color:var(--ok);font-weight:700}.neg{color:var(--faint)}
  .oddin{width:78px;padding:3px 7px;text-align:right}

  /* ---- prázdné a načítací stavy */
  .empty{padding:36px 8px;max-width:520px}
  .empty .h2{margin-bottom:6px}
  .empty p{color:var(--mut);margin:6px 0 14px}
  .acts{display:flex;gap:8px;flex-wrap:wrap}
  .sk{background:linear-gradient(90deg,var(--surface),var(--raise),var(--surface));background-size:200% 100%;animation:sh 1.3s infinite linear;border-radius:12px;height:62px}
  @keyframes sh{to{background-position:-200% 0}}
  @media (prefers-reduced-motion:reduce){.sk{animation:none}.chev{transition:none}}

  footer{border-top:1px solid var(--line);padding:6px 0 40px;color:var(--mut);font-size:13px}
  footer details{margin-top:12px}
  footer summary{cursor:pointer;font-weight:600;color:var(--txt)}
  footer ul{margin:10px 0 0;padding-left:20px}
  footer li{margin-bottom:6px}
  .bt{border-top:1px solid var(--line);margin:4px 0 14px;padding-top:12px}
  .bt p{margin:4px 0 10px;font-size:13px}
  .btout{margin-top:10px;font-size:14px}
  .btout .box{margin:0 8px 8px 0}
  .diag{white-space:pre-wrap;word-break:break-word;font:12px/1.55 ui-monospace,Consolas,"Cascadia Mono",monospace;
    background:var(--surface);border:1px solid var(--line);border-radius:10px;padding:10px 12px;margin:10px 0}

  /* ---- dotažení */
  .top{background:var(--surface);border-bottom:1px solid var(--line)}
  .brand svg{color:var(--home)}
  .btn.fill,.btn.on,.views button.on,.chip[aria-pressed=true],.preset[aria-pressed=true]{background:var(--yellow);border-color:var(--yellow);color:var(--yellow-ink)}
  .chip[aria-pressed=true],.views button.on{font-weight:700}
  .tab.on{border-bottom-color:var(--yellow)}
  .mark{background:var(--yellow)}
  .h2{font:700 28px/1.15 var(--display)}
  .time{font:700 20px var(--display)}
  .teams b,.mt{font-weight:700}
  .fig b{font:700 20px/1.15 var(--display)}
  .fig.od{border:1.5px solid var(--yellow);color:var(--yellow);border-radius:8px;padding:4px 10px;min-width:70px;text-align:center}
  .fig.od b{font-size:22px;color:var(--yellow)}
  .fig.od small{color:var(--mut)}
  .fig.ev b{color:var(--ok)}
  .det h3{font:700 16px var(--display);margin:22px 0 8px}
  .notice.warn{border-color:color-mix(in srgb,var(--yellow) 55%,var(--line));background:color-mix(in srgb,var(--yellow) 8%,var(--surface))}
  .notice.warn svg{color:var(--yellow)}
  .ycard.s{background:var(--red)}
  .pos{color:var(--ok);font-weight:700}
  .lv-hi{color:var(--ok);border-color:currentColor}
  .lv-mid{color:var(--yellow);border-color:currentColor}
  .lv-lo{color:var(--mut)}
  .warnline{color:var(--red)}
  footer{border-top:1px solid var(--line)}
  /* ---- rozložení: seznam vlevo, detail vpravo */
  .strip{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;padding:16px 0 4px}
  .presets{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:8px;flex:1 1 520px;max-width:720px}
  .preset{display:block;text-align:left;border:1.5px solid var(--line2);background:var(--surface);border-radius:10px;padding:10px 14px}
  .preset b{display:block;font:700 18px/1.2 var(--display)}
  .preset span{color:var(--mut);font-size:13px}
  .preset:hover{border-color:var(--txt)}
  .preset[aria-pressed=true]{background:var(--yellow);border-color:var(--yellow);color:var(--yellow-ink)}
  .preset[aria-pressed=true] span{color:var(--yellow-ink);opacity:.8}
  .adv summary{cursor:pointer;color:var(--mut);font-size:14px;padding:4px 0}
  .advin{display:flex;flex-wrap:wrap;gap:8px 24px;padding:8px 0}
  .split{display:grid;grid-template-columns:minmax(300px,400px) minmax(0,1fr);gap:28px;align-items:start;padding:14px 0 40px}
  .side{position:sticky;top:12px;max-height:calc(100vh - 24px);overflow-y:auto;padding-right:4px;scrollbar-width:thin}
  .side .views{width:100%;margin-bottom:8px}
  .side .views button{flex:1;justify-content:center}
  .side .tabs{margin:0 0 8px;border-bottom:1px solid var(--line2)}
  .itl{display:flex;flex-direction:column;gap:6px}
  .sh{font:700 15px var(--display);margin:16px 0 6px;padding-bottom:4px;border-bottom:1px solid var(--line2);display:flex;justify-content:space-between}
  .sh:first-child{margin-top:4px}
  .sh small{font:500 12px var(--body);color:var(--mut)}
  .it{--a:0;display:grid;grid-template-columns:22px minmax(0,1fr) auto;align-items:center;gap:10px;width:100%;text-align:left;
    border:1px solid var(--line2);background:var(--surface);color:var(--txt);border-radius:8px;padding:9px 10px}
  .it:hover{border-color:var(--txt)}
  .it.sel{border:2px solid var(--yellow);background:var(--raise);padding:8.5px 9.5px}
  .itx b{display:block;line-height:1.25;overflow-wrap:anywhere}
  .itx span{display:block;font-size:12.5px;color:var(--mut);line-height:1.3;overflow-wrap:anywhere}
  .it.m{grid-template-columns:48px minmax(0,1fr) 84px 14px}
  .it .time{font-size:18px}
  .it .fig.od{padding:4px 8px;min-width:60px}
  .it .fig.od b{font-size:20px}
  .it .fig.pr b{font-size:18px}
  .it .bar3{height:8px}
  .it .nums{display:none}
  .it .flag{display:flex;justify-content:center}
  .lgh{font:600 13px var(--display);color:var(--mut);margin:14px 0 6px}
  .lgh:first-child{margin-top:2px}
  .pane{border:1px solid var(--line2);border-radius:12px;padding:22px 24px;min-height:320px;background:var(--surface)}
  .pane .det{padding:0;border:0}
  .plg{color:var(--mut);font-size:14px}
  .pt{font:700 34px/1.12 var(--display);margin:4px 0 14px;overflow-wrap:anywhere}
  .pt i{font-style:normal;color:var(--faint);font-weight:400;padding:0 6px}
  .pbar{max-width:560px}
  .pbar .bar3{height:16px;gap:4px}
  .pbar .nums{font-size:20px}
  .pbar .lgd{display:flex;justify-content:space-between;color:var(--mut);font-size:12.5px;margin-top:2px}
  .pick{margin:18px 0 4px;background:var(--yellow);color:var(--yellow-ink);border-radius:10px;padding:16px 18px;display:flex;flex-wrap:wrap;gap:12px 24px;align-items:center;justify-content:space-between}
  .pick .pl{font:700 24px/1.2 var(--display);flex:1 1 220px}
  .pick .pl small{display:block;font:500 13px var(--body);opacity:.75;margin-top:2px}
  .pick .pf{display:flex;gap:22px}
  .pick .pf div{text-align:center}
  .pick .pf b{display:block;font:700 30px/1.1 var(--display)}
  .pick .pf small{font-size:12px;opacity:.75}
  .pempty{padding:26px 4px;max-width:520px}
  .pempty p{color:var(--mut)}
  .side .empty{padding:8px 2px}
  /* ---- můj tiket */
  .side .views button{padding:6px 8px;font-size:14px}
  .addb{background:transparent;border:1px solid var(--line2);color:var(--txt);border-radius:8px;padding:5px 10px;font-size:13px;white-space:nowrap;cursor:pointer}
  .addb:hover{border-color:var(--yellow);color:var(--yellow)}
  .pick .addb{margin-top:10px}
  .leg{display:grid;grid-template-columns:1fr auto auto;gap:10px;align-items:center;padding:10px 0;border-bottom:1px solid var(--line)}
  .leg .tx b{display:block}
  .leg .tx span{display:block;color:var(--mut);font-size:13px}
  .leg .tx span.act{color:var(--txt)} .leg .tx span.act b{display:inline;color:var(--yellow)}
  .leg .tx span.badge{display:inline-block;color:inherit;margin-left:8px;vertical-align:2px}
  .leg input.oddin{width:84px;text-align:right}
  .leg input.bad{border-color:var(--red)}
  .leg.won .tx b{color:var(--ok)} .leg.lost .tx b{color:var(--red)} .leg.void .tx b{color:var(--mut);text-decoration:line-through}
  .lstat{display:flex;gap:6px;flex-wrap:wrap;grid-column:1/-1}
  .lstat .addb.w:hover{border-color:var(--ok);color:var(--ok)} .lstat .addb.l:hover{border-color:var(--red);color:var(--red)}
  .badge{display:inline-block;border:1px solid currentColor;border-radius:999px;padding:1px 10px;font-size:13px;font-weight:600}
  .st-cashout{color:var(--yellow)}
  .tkf{display:flex;gap:8px;margin:10px 0}.tkf .field{flex:1;min-width:0;font-size:14px}
  textarea.field{width:100%;resize:vertical;font:inherit}
  .st-won{color:var(--ok)} .st-lost{color:var(--red)} .st-open,.st-draft{color:var(--yellow)} .st-void{color:var(--mut)}
  .box.big b{font-size:24px} .box .pos{color:var(--ok)} .box .neg{color:var(--red)}
  .tkin{display:flex;align-items:center;gap:8px}
  .tkin .field{width:110px;text-align:right;font-size:18px;font-weight:600}
  #toast{position:fixed;left:50%;bottom:22px;transform:translateX(-50%);background:var(--yellow);color:var(--yellow-ink);font-weight:600;padding:9px 18px;border-radius:10px;box-shadow:0 6px 24px rgba(0,0,0,.5);z-index:50;transition:opacity .25s;opacity:0;pointer-events:none}
  #toast.on{opacity:1}
</style>
</head>
<body>
<header class="top">
  <div class="wrap topin">
    <div class="brand">
      <svg viewBox="0 0 32 32" width="30" height="30" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true"><rect x="2" y="5" width="28" height="22" rx="2"/><line x1="16" y1="5" x2="16" y2="27"/><circle cx="16" cy="16" r="4.5"/><rect x="2" y="11" width="4.5" height="10"/><rect x="25.5" y="11" width="4.5" height="10"/></svg>
      <div><h1>Sázkový skener</h1><span class="ver" id="ver"></span></div>
    </div>
    <div class="daynav" role="group" aria-label="Den zápasů">
      <button class="btn sq" onclick="shiftDay(-1)" aria-label="Předchozí den" title="Předchozí den"><svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><polyline points="15 5 8 12 15 19"/></svg></button>
      <button class="btn" id="bToday" onclick="setDay(0)">Dnes</button>
      <button class="btn" id="bTomorrow" onclick="setDay(1)">Zítra</button>
      <input class="field" type="date" id="date" onchange="load()" aria-label="Datum">
      <button class="btn sq" onclick="shiftDay(1)" aria-label="Další den" title="Další den"><svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><polyline points="9 5 16 12 9 19"/></svg></button>
    </div>
    <div class="tools">
      <button class="btn sq" onclick="load(true)" aria-label="Znovu načíst zápasy" title="Znovu načíst zápasy"><svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><polyline points="23 4 23 10 17 10"/><path d="M20.5 15a9 9 0 1 1-2.1-9.4L23 10"/></svg></button>
      <button class="btn" onclick="checkUpdate()" title="Zkontrolovat novou verzi aplikace"><svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><polyline points="7 10 12 15 17 10"/><line x1="12" y1="15" x2="12" y2="3"/></svg>Aktualizace</button>
      <button class="btn" onclick="openWallet()" title="Herní konto (tvoje virtuální peněženka pro tikety)">Konto <b id="walAmt">0 Kč</b></button>
      <button class="btn sq" onclick="toggleSettings()" aria-label="Nastavení" title="Nastavení"><svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><line x1="4" y1="6" x2="20" y2="6"/><line x1="4" y1="12" x2="20" y2="12"/><line x1="4" y1="18" x2="20" y2="18"/><circle cx="9" cy="6" r="2" fill="var(--surface)"/><circle cx="15" cy="12" r="2" fill="var(--surface)"/><circle cx="8" cy="18" r="2" fill="var(--surface)"/></svg></button>
      <button class="btn sq" onclick="toggleTheme()" aria-label="Světlý nebo tmavý vzhled" title="Světlý nebo tmavý vzhled"><svg viewBox="0 0 24 24" width="16" height="16" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 12.79A9 9 0 1 1 11.21 3 7 7 0 0 0 21 12.79z"/></svg></button>
    </div>
  </div>
</header>

<div class="wrap">
  <div id="upd" class="notice upd" hidden></div>
  <section id="settings" class="panel" hidden>
    <div class="grid2">
      <label class="lbl">Klíč The Odds API (potřeba jen pro Ligu mistrů, Evropskou a Konferenční ligu)
        <input class="field" type="password" id="oddsKey" autocomplete="off"></label>
      <label class="lbl">Adresa aktualizací (odkaz na version.json)
        <input class="field" type="text" id="updUrl" placeholder="https://raw.githubusercontent.com/…/version.json"></label>
    </div>
    <div class="grid2">
      <label class="lbl">Odkud brát kurzy u 1X2 a Over/Under 2.5 (jiné trhy zdroj nemá, ty si kurz zadáváš sám)
        <select class="field" id="bookmaker"><option value="best">Nejvyšší kurz na trhu</option><option value="avg">Průměr sázkovek</option><option value="B365">Bet365</option><option value="PS">Pinnacle</option></select></label>
    </div>
    <div class="grid2">
      <label class="lbl">Můj bank v Kč (u tipů pak uvidíš vklad v korunách, zůstává jen v tomto zařízení)
        <input class="field" type="number" min="0" step="100" id="bank" placeholder="např. 5000"></label>
    </div>
    <div class="bt">
      <b>Zpětný test modelu</b>
      <p class="dim">Projde odehrané zápasy této sezóny, pro každý spočítá model jen z dat před ním a porovná ho s kurzy sázkovek. Podle toho nastaví, nakolik aplikace věří modelu a nakolik trhu, a ukáže, jak by dopadly sázky podle jejích pravidel. Trvá několik minut.</p>
      <div class="acts"><button class="btn" id="btRun" onclick="runBacktest()">Spustit zpětný test</button>
        <button class="btn" id="btReset" onclick="resetBacktest()" hidden>Vrátit výchozí nastavení</button></div>
      <div id="btOut" class="btout"></div>
    </div>
    <button class="btn fill" onclick="saveSettings()">Uložit nastavení</button> <span id="setMsg" class="dim"></span>
  </section>

  <div class="strip">
    <div class="presets" id="presets" role="group" aria-label="Styl sázení"></div>
    <details class="adv">
      <summary>Upřesnit</summary>
      <div class="advin">
        <div class="fg"><span class="fl" title="Výhoda (EV) je očekávaný zisk na 1 Kč sázky, pokud má model pravdu">Výhoda aspoň</span><div class="chips" id="fEv" role="group" aria-label="Minimální výhoda"></div></div>
        <div class="fg"><span class="fl" title="Spojí 2 až 4 tipy z různých zápasů tak, aby celkový kurz dosáhl zvolené hodnoty">Tiket na kurz</span><div class="chips" id="fTgt" role="group" aria-label="Cílový kurz tiketu"></div></div>
      </div>
    </details>
  </div>
  <div id="status"></div>
  <div class="split" id="split">
    <aside class="side" id="side">
      <div class="views" role="group" aria-label="Zobrazení">
        <button id="vTips" onclick="setView('tips')">Tipy <span class="n" id="nTips"></span></button>
        <button id="vMatches" onclick="setView('matches')">Všechny zápasy <span class="n" id="nMatches"></span></button>
        <button id="vTickets" onclick="setView('tickets')">Moje tikety <span class="n" id="nTk"></span></button>
      </div>
      <div id="tabs" class="tabs"></div>
      <div id="list" aria-live="polite"></div>
    </aside>
    <section class="pane" id="pane" aria-live="polite"></section>
  </div>

  <div id="toast" role="status"></div>
  <footer>
    <details>
      <summary>Jak číst čísla</summary>
      <ul>
        <li><b>Výhoda (EV)</b> je očekávaný zisk na 1 Kč sázky, pokud má model pravdu. Kdo hledá nízké kurzy, nastaví „Kurz nejvýš“ na 1,50.</li>
        <li>Kurzy zdarma máme jen na výsledek a Over/Under 2.5. U ostatních trhů (rohy, karty, fauly, další góly) je jen pravděpodobnost z modelu a férový kurz. Sázka dává smysl, jen když je kurz sázkovky vyšší. Zadej ho do pole v detailu zápasu a uvidíš výhodu.</li>
        <li><b>Motivace</b> je odhad z pozice v tabulce. Model nezná zranění, rotace ani skutečné cíle klubů.</li>
        <li>U pohárů se statistiky týmů berou z jejich domácích lig, pokud je v datech najdeme.</li>
        <li>Model je jednoduchý a sázkové kanceláře mívají lepší informace. Žádný tip není jistota, vsázej jen to, o co se nebojíš přijít. Časy jsou pražské.</li>
      </ul>
    </details>
    <div id="diag"></div>
  </footer>
</div>

<script>
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fx = (x, d) => (x === null || x === undefined) ? '–' : Number(x).toFixed(d === undefined ? 1 : d).replace('.', ',');
const pct = x => Math.round(x * 100) + ' %';
const pl = (n, a, b, c) => n === 1 ? a : (n >= 2 && n <= 4 ? b : c);
const TOKEN = '__TOKEN__';
const ICON_WARN = '<svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M10.29 3.86L1.82 18a2 2 0 0 0 1.71 3h16.94a2 2 0 0 0 1.71-3L13.71 3.86a2 2 0 0 0-3.42 0z"/><line x1="12" y1="9" x2="12" y2="13"/><line x1="12" y1="17" x2="12.01" y2="17"/></svg>';
const CHEV = '<svg class="chev" viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><polyline points="6 9 12 15 18 9"/></svg>';
let DATA = null, CFG = {};
const S = {view: 'tips', tab: 'all', maxo: 1.5, minev: 0.03, tgt: 2, bank: 0, adj: 1, sel: null};
const normMax = v => v === 0 ? 0 : (v <= 1.5 ? 1.5 : (v <= 2.2 ? 2.2 : 0));
try{
  const p = JSON.parse(localStorage.getItem('prefs') || '{}');
  if(typeof p.maxo === 'number') S.maxo = normMax(p.maxo);
  if(typeof p.minev === 'number') S.minev = p.minev;
  if(typeof p.tgt === 'number') S.tgt = p.tgt;
  if(typeof p.bank === 'number') S.bank = p.bank;
}catch(e){}
function uiState(){ return {maxo: S.maxo, minev: S.minev, tgt: S.tgt, bank: S.bank, adj: S.adj, theme: document.documentElement.getAttribute('data-theme') || 'dark'}; }
let UITIMER = null;
function savePrefs(){
  try{ localStorage.setItem('prefs', JSON.stringify(uiState())); }catch(e){}
  clearTimeout(UITIMER); UITIMER = setTimeout(() => api('/api/settings', {ui: uiState()}), 400);
}

async function api(path, body){
  const opt = {headers: {'X-Token': TOKEN}};
  if(body !== undefined){ opt.method = 'POST'; opt.headers['Content-Type'] = 'application/json'; opt.body = JSON.stringify(body); }
  try{ const r = await fetch(path, opt); return await r.json(); }
  catch(e){ return {error: 'Chyba spojení s aplikací.'}; }
}

/* ---- vzhled, nastavení, aktualizace */
function toggleTheme(){
  const cur = document.documentElement.getAttribute('data-theme') || 'dark';
  const next = cur === 'dark' ? 'light' : 'dark';
  document.documentElement.setAttribute('data-theme', next);
  try{ localStorage.setItem('theme', next); }catch(e){}
  savePrefs();
}
function showUpd(html){ const u = $('#upd'); u.hidden = !html; u.innerHTML = html || ''; }
function toggleSettings(){ const s = $('#settings'); s.hidden = !s.hidden; if(!s.hidden) pollBacktest(); }
let BTTIMER = null;
function roiTxt(b){ return !b || !b.n ? 'žádné sázky' : b.n + ' ' + pl(b.n, 'sázka', 'sázky', 'sázek') + (b.roi >= 0 ? ', zisk +' : ', ztráta ') + fx(Math.abs(b.roi) * 100) + '\u00a0% z vkladu'; }
function btHtml(st){
  let h = '';
  if(st.running) h += '<p class="dim">' + esc(st.progress || 'Počítám…') + '</p>';
  if(st.error) h += '<p>' + esc(st.error) + '</p>';
  const r = st.result;
  if(r){
    const better = r.ll_best < r.ll_market - 1e-4;
    h += '<div class="figs"><div class="box"><b>' + r.n + '</b><small>otestovaných zápasů</small></div>' +
      '<div class="box"><b>' + Math.round(r.w * 100) + '\u00a0%</b><small>váha trhu, kterou teď aplikace používá</small></div></div>' +
      '<p>' + (better ? 'Mix modelu a trhu je přesnější než samotné kurzy.' : 'Samotné kurzy jsou přesnější než model, proto aplikace trhu věří víc.') +
      ' Chyba (nižší je lepší): model ' + fx(r.ll_model, 3) + ', kurzy ' + fx(r.ll_market, 3) + ', mix ' + fx(r.ll_best, 3) + '.</p>' +
      '<p>Kdybys vsázel tipy s výhodou aspoň 3\u00a0%: ' + roiTxt(r.bets) + '.<br>Z toho jen s kurzem do 1,50: ' + roiTxt(r.bets_low) +
      '.<br>Kdyby aplikace věřila jen modelu: ' + roiTxt(r.bets_model_only) + '.</p>' +
      '<p class="dim">Test z minulosti nic nezaručuje a je spočítaný na stejných datech, podle kterých se váha vybírala. Bere průměrné kurzy, ne nejvyšší.</p>';
  }
  return h;
}
async function pollBacktest(){
  const st = await api('/api/backtest');
  if(st.error && !st.running && !st.result && !st.progress && st.error === 'Chyba spojení s aplikací.') return;
  $('#btOut').innerHTML = btHtml(st);
  $('#btRun').disabled = !!st.running;
  $('#btReset').hidden = !(st.result);
  clearTimeout(BTTIMER);
  if(st.running) BTTIMER = setTimeout(pollBacktest, 1500);
  else if(st.result){ render(); }
}
async function runBacktest(){ $('#btOut').innerHTML = '<p class="dim">Spouštím…</p>'; $('#btRun').disabled = true; await api('/api/backtest/start', {}); pollBacktest(); }
async function resetBacktest(){ await api('/api/backtest/reset', {}); pollBacktest(); }
function applyCfg(){
  $('#ver').textContent = 'verze ' + CFG.version;
  $('#updUrl').value = CFG.update_url || '';
  if(S.bank) $('#bank').value = S.bank;
  $('#bookmaker').value = CFG.bookmaker || 'best';
  $('#oddsKey').placeholder = CFG.odds_key_set ? 'uloženo (…' + CFG.odds_key_hint + '), nech prázdné pro zachování' : 'vlož klíč z the-odds-api.com';
}
async function saveSettings(){
  const bk = parseFloat($('#bank').value);
  S.bank = bk > 0 ? Math.round(bk) : 0; savePrefs();
  const body = {update_url: $('#updUrl').value.trim(), bookmaker: $('#bookmaker').value};
  const k = $('#oddsKey').value.trim();
  if(k) body.odds_key = k;
  const oldBm = CFG.bookmaker || 'best';
  const r = await api('/api/settings', body);
  $('#setMsg').textContent = r.error ? r.error : 'Uloženo.';
  if(r.error) return;
  render();
  $('#oddsKey').value = '';
  CFG = await api('/api/settings'); applyCfg();
  if(k || oldBm !== body.bookmaker) load();
}
async function checkUpdate(silent){
  if(!silent) showUpd('Kontroluji novou verzi…');
  if(CFG.can_update === false){ if(!silent) showUpd('Aktualizace tlačítkem fungují jen v aplikaci (SazkovySkener.exe).'); return; }
  const r = await api('/api/update/check', {});
  if(r.error){ showUpd(silent ? '' : esc(r.error)); return; }
  if(r.available){
    showUpd('<span>Je nová verze <b>' + esc(r.latest) + '</b> (máš ' + esc(r.current) + ')' + (r.notes ? ': ' + esc(r.notes) : '') +
      '</span><button class="btn fill" onclick="installUpdate()">Nainstalovat</button>');
  } else if(!silent){ showUpd('Máš nejnovější verzi (' + esc(r.current) + ').'); }
  else showUpd('');
}
async function installUpdate(){
  showUpd('Stahuji a instaluji…');
  const r = await api('/api/update/install', {});
  if(r.error){ showUpd(esc(r.error)); return; }
  showUpd('Nainstalována verze ' + esc(r.version) + '. Aplikace se restartuje…');
}

/* ---- den a načtení */
function iso(d){ const p = n => String(n).padStart(2, '0'); return d.getFullYear() + '-' + p(d.getMonth() + 1) + '-' + p(d.getDate()); }
function parseIso(v){ const [y, m, d] = v.split('-').map(Number); return new Date(y, m - 1, d); }
function setDay(n){ const d = new Date(); d.setDate(d.getDate() + n); $('#date').value = iso(d); load(); }
function shiftDay(n){ const v = $('#date').value; const d = v ? parseIso(v) : new Date(); d.setDate(d.getDate() + n); $('#date').value = iso(d); load(); }
function dayWord(v){
  const t = new Date(), tm = new Date(); tm.setDate(tm.getDate() + 1);
  if(v === iso(t)) return 'dnes';
  if(v === iso(tm)) return 'zítra';
  const d = parseIso(v); return d.getDate() + '. ' + (d.getMonth() + 1) + '.';
}
function markDay(){
  const v = $('#date').value, t = new Date(), tm = new Date(); tm.setDate(tm.getDate() + 1);
  $('#bToday').classList.toggle('on', v === iso(t));
  $('#bTomorrow').classList.toggle('on', v === iso(tm));
}
function skeleton(){ return '<div class="list"><div class="sk"></div><div class="sk"></div><div class="sk"></div><div class="sk"></div></div>'; }
async function load(){
  markDay();
  const d = $('#date').value;
  if(!d) return;
  S.sel = null;
  $('#tabs').innerHTML = ''; $('#status').innerHTML = ''; $('#diag').innerHTML = ''; $('#list').innerHTML = skeleton(); $('#pane').innerHTML = '';
  DATA = await api('/api/tips?date=' + encodeURIComponent(d));
  render();
}

/* ---- výběr tipů */
let RINFO = {r: null, n: 0};
function computeRatio(){
  const rs = [];
  TK.forEach(t => t.legs.forEach(l => { if(l.edited && l.odds0 > 1 && l.odds > 1){ const r = l.odds / l.odds0; if(r > 0.5 && r < 1.5) rs.push(r); } }));
  if(rs.length < 5) return {r: null, n: rs.length};
  rs.sort((a, b) => a - b);
  const mid = rs.length >> 1, med = rs.length % 2 ? rs[mid] : (rs[mid - 1] + rs[mid]) / 2;
  return {r: med, n: rs.length};
}
function adjX(x){
  if(!x || !S.adj || !RINFO.r || x.odds === null || x.odds === undefined) return x;
  const o = Math.max(1.01, Math.round(x.odds * RINFO.r * 100) / 100), p = x.used !== undefined ? x.used : x.model, ev = p * o - 1;
  return Object.assign({}, x, {odds: o, odds_app: x.odds, ev, stake: Math.round(Math.min(3, 25 * Math.max(0, ev / (o - 1))) * 10) / 10, suspicious: ev > 0.2});
}
function tipsOf(m){
  return m.markets.map(adjX).filter(x => x.ev !== null && x.ev >= S.minev && (!S.maxo || x.odds <= S.maxo)).sort((a, b) => b.ev - a.ev);
}
function candsOf(m){
  if(!S.maxo) return [];
  const cnt = {};
  return m.markets.filter(x => x.odds === null && x.fair && x.fair <= S.maxo && x.fair >= 1.12 && x.model >= 0.7).sort((a, b) => b.model - a.model)
    .filter(x => (cnt[x.group] = (cnt[x.group] || 0) + 1) <= 2).slice(0, 6);
}
function bankVal(){ return S.bank || Math.max(0, Math.floor(balance())); }
function stakeSub(st){
  if(!st) return 'vklad';
  if(!bankVal()) return 'vklad z banku';
  const kc = Math.max(10, Math.round(bankVal() * st / 100 / 10) * 10);
  return 'vklad, asi ' + kc + ' Kč';
}
function allTips(){
  const out = [];
  DATA.matches.forEach((m, i) => tipsOf(m).forEach(t => out.push({m, i, t})));
  out.sort((a, b) => (a.t.suspicious - b.t.suspicious) || (b.t.ev - a.t.ev));
  return out;
}
function buildTickets(tips){
  if(!S.tgt) return [];
  const pool = tips.filter(x => !x.t.suspicious).slice(0, 14);
  const out = [];
  const rec = (start, legs, o, p) => {
    if(legs.length >= 2 && o >= S.tgt && p * o - 1 > 0) out.push({legs: legs.slice(), o, p, ev: p * o - 1});
    if(legs.length === 4) return;
    for(let k = start; k < pool.length; k++){
      const x = pool[k];
      if(legs.some(l => l.i === x.i)) continue;
      legs.push(x); rec(k + 1, legs, o * x.t.odds, p * (x.t.used || x.t.model)); legs.pop();
    }
  };
  rec(0, [], 1, 1);
  out.sort((a, b) => b.p - a.p);
  const res = [];
  out.forEach(t => { if(res.length < 3 && !res.some(r => r.legs.length === t.legs.length && r.legs.every(l => t.legs.includes(l)))) res.push(t); });
  return res;
}
function ticketHtml(t, ti){
  const st = Math.min(2, 25 * t.ev / (t.o - 1));
  return '<div class="row"><div class="det" style="border-top:0">' + t.legs.map(l =>
    '<div class="tipc"><span class="ycard"></span><div class="tx"><b>' + esc(l.t.label) + '</b><span>' + esc(l.m.home) + ' – ' + esc(l.m.away) + ', ' + esc(l.m.time) + '</span></div>' +
    '<div class="fig"><b>' + fx(l.t.odds, 2) + '</b><small>kurz</small></div></div>').join('') +
    '<div class="figs" style="margin-top:10px"><div class="box"><b>' + fx(t.o, 2) + '</b><small>celkový kurz</small></div>' +
    '<div class="box"><b>' + pct(t.p) + '</b><small>šance, že projde celý</small></div>' +
    '<div class="box"><b>+' + fx(t.ev * 100) + ' %</b><small>výhoda</small></div>' +
    '<div class="box"><b>' + fx(st) + ' %</b><small>' + stakeSub(st) + '</small></div></div><div class="acts" style="margin-top:10px"><button class="addb" data-addall="' + ti + '">Převzít do mého tiketu</button></div></div></div>';
}
function allCands(){
  const out = [];
  DATA.matches.forEach((m, i) => candsOf(m).forEach(c => out.push({m, i, c})));
  out.sort((a, b) => b.c.model - a.c.model);
  return out.slice(0, 12);
}

/* ---- dílčí části detailu */
function formHtml(f){ return (f || '').split('').map(c => '<span class="f f' + c + '">' + c + '</span>').join('') || '–'; }
function levelCls(l){ return l === 'vysoká' ? 'lv-hi' : (l === 'střední' ? 'lv-mid' : 'lv-lo'); }
const CMP = [
  ['Góly vstřelené', 'gf10', 'num', 'hi'], ['Góly inkasované', 'ga10', 'num', 'lo'], ['Čisté konto', 'cs10', 'pct', 'hi'],
  ['Over 2.5 gólu', 'over25_10', 'pct', null], ['Oba týmy skórují', 'btts10', 'pct', null],
  ['Over 5.5 gólu', 'over55_10', 'pct', null], ['Gólů v zápase celkem', 'tot10', 'num', null],
  ['Žluté karty', 'yc10', 'num', null], ['Rohy týmu', 'cor10', 'num', null], ['Rohy soupeřů proti němu', 'cora10', 'num', null],
  ['Fauly týmu', 'fo10', 'num', null], ['Fauly soupeřů proti němu', 'foa10', 'num', null], ['Dní od zápasu', 'rest_days', 'int', null]
];
function cmpRows(sh, sa){
  let out = '';
  CMP.forEach(c => {
    const label = c[0], key = c[1], kind = c[2], better = c[3];
    const a = sh ? sh[key] : null, b = sa ? sa[key] : null;
    if(a == null && b == null) return;
    const f = v => v == null ? '–' : (kind === 'pct' ? pct(v) : (kind === 'int' ? v : fx(v)));
    const mx = Math.max(a || 0, b || 0) || 1;
    const bar = v => kind === 'int' ? '' : '<i style="width:' + (v == null ? 0 : v / mx * 100) + '%"></i>';
    let wa = false, wb = false;
    if(better && a != null && b != null && a !== b){ const aw = better === 'hi' ? a > b : a < b; wa = aw; wb = !aw; }
    out += '<div class="cr"><div class="cv l' + (wa ? ' win' : '') + '"><b>' + f(a) + '</b>' + bar(a) + '</div><div class="cl">' + esc(label) +
      '</div><div class="cv r' + (wb ? ' win' : '') + '"><b>' + f(b) + '</b>' + bar(b) + '</div></div>';
  });
  return out;
}
function cmpHtml(m){
  if(!m.stats) return '<p class="note">U tohoto zápasu nemáme ligová data týmů, jen Elo rating a kurzy.</p>';
  const sh = m.stats.home, sa = m.stats.away;
  const cap = s => s ? (s.league ? '<small>' + esc(s.league) + '</small>' : '') : '<small>bez ligových dat</small>';
  return '<h3>Posledních 10 zápasů</h3><div class="cmph"><div>' + esc(m.home) + cap(sh) + '</div><div></div><div>' + esc(m.away) + cap(sa) + '</div></div>' +
    '<div class="cr"><div class="cv l">' + (sh ? formHtml(sh.form) : '–') + '</div><div class="cl">Forma v posledních 5</div><div class="cv r">' + (sa ? formHtml(sa.form) : '–') + '</div></div>' +
    cmpRows(sh, sa);
}
function motCard(name, mo){
  if(!mo) return '<div class="mc"><div class="mn"><span>' + esc(name) + '</span></div><div class="md">Bez dat z tabulky</div></div>';
  return '<div class="mc"><div class="mn"><span>' + esc(name) + (mo.league ? ' (' + esc(mo.league) + ')' : '') + '</span><span class="lv ' + levelCls(mo.level) + '">' +
    esc(mo.level || 'neznámá') + '</span></div><div class="mt">' + esc(mo.label) + '</div><div class="md">' + esc(mo.detail) + '</div></div>';
}
function motsHtml(m){
  if(!m.motivation) return '';
  return '<h3>Motivace týmů</h3><div class="mots">' + motCard(m.home, m.motivation.home) + motCard(m.away, m.motivation.away) + '</div>';
}
function marketsTable(m, mi){
  let rows = '', last = '';
  m.markets.forEach(x => {
    if(x.group !== last){ rows += '<tr class="gr"><td colspan="7">' + esc(x.group) + '</td></tr>'; last = x.group; }
    const oddCell = x.odds === null
      ? '<input class="field oddin" type="number" step="0.01" min="1.01" placeholder="tvůj kurz" aria-label="Tvůj kurz" data-p="' + x.model + '" oninput="calcEv(this)">'
      : fx(x.odds, 2);
    rows += '<tr><td>' + esc(x.label) + '</td><td>' + pct(x.model) + '</td><td>' + (x.market ? pct(x.market) : '–') + '</td><td>' +
      (x.fair ? fx(x.fair, 2) : '–') + '</td><td>' + oddCell + '</td><td class="evc ' + (x.ev !== null && x.ev > 0 ? 'pos' : 'neg') + '">' +
      (x.ev !== null ? fx(x.ev * 100) + ' %' : '–') + '</td><td>' + addBtn(mi, x.key) + '</td></tr>';
  });
  return '<div class="tw"><table><tr><th>Trh</th><th>Model</th><th>Trh bez marže</th><th>Férový kurz</th><th>Kurz</th><th>Výhoda</th><th></th></tr>' + rows + '</table></div>';
}
function calcEv(inp){
  const p = parseFloat(inp.dataset.p), o = parseFloat(inp.value);
  const c = inp.closest('tr').querySelector('.evc');
  if(o > 1){ const ev = p * o - 1; c.textContent = fx(ev * 100) + ' %'; c.className = 'evc ' + (ev > 0 ? 'pos' : 'neg'); }
  else { c.textContent = '–'; c.className = 'evc neg'; }
}

function figsHtml(m){
  const b = [];
  if(m.xg) b.push(['Očekávané góly', fx(m.xg[0] + m.xg[1]), fx(m.xg[0]) + ' : ' + fx(m.xg[1])]);
  else if(m.counts && m.counts.goals != null) b.push(['Očekávané góly', fx(m.counts.goals), '']);
  if(m.counts){
    if(m.counts.cards != null) b.push(['Žluté karty', fx(m.counts.cards), '']);
    if(m.counts.corners != null) b.push(['Rohy', fx(m.counts.corners), '']);
    if(m.counts.fouls != null) b.push(['Fauly', fx(m.counts.fouls), '']);
  }
  let out = b.length ? '<h3>Co model čeká</h3><div class="figs">' + b.map(x => '<div class="box"><b>' + x[1] + '</b><small>' + x[0] + (x[2] ? ' (' + x[2] + ')' : '') + '</small></div>').join('') + '</div>' : '';
  const n = [];
  if(m.low_data) n.push('Málo dat, jde o hrubý odhad blízko průměru ligy.');
  if(m.approx) n.push('Odhad z Elo ratingu' + (m.have_stats ? ' a ligových statistik' : '') + (m.elo ? ' (' + m.elo[0] + ' proti ' + m.elo[1] + ')' : '') + '.');
  if(m.market_only) n.push('Bez modelu, vidíš jen kurzy trhu.');
  if(!m.has_odds) n.push('Kurzy od sázkovek zatím nejsou, tipy se nepočítají.');
  return out + n.map(t => '<p class="note">' + esc(t) + '</p>').join('');
}

function addBtn(i, key, cls){ return i === undefined || i < 0 ? '' : '<button class="addb' + (cls || '') + '" data-add="' + i + '|' + esc(key) + '" title="Přidat do mého tiketu a doplnit si správný kurz">+ Do tiketu</button>'; }
function moveTxt(mv){ return mv && Math.abs(mv) >= 0.02 ? (mv > 0 ? ' ▲' : ' ▼') + fx(Math.abs(mv) * 100, 0) + '\u00a0%' : ''; }
function tipLines(tips, mi){
  return tips.map(t => '<div class="tipc"><span class="ycard' + (t.suspicious ? ' s' : '') + '"></span><div class="tx"><b>' + esc(t.label) + '</b><span>' +
    (t.suspicious ? 'Výhoda vypadá podezřele vysoká, model nejspíš něco neví (sestava, zranění). Ověř to.' : 'Při kurzu ' + fx(t.odds, 2) + ' model čeká výhodu ' + fx(t.ev * 100) + ' %.' + (t.odds_app ? ' Kurz je odhad pro tvou sázkovku (v datech je ' + fx(t.odds_app, 2) + ', tvé kurzy bývají o ' + fx(Math.abs(1 - RINFO.r) * 100, 0) + ' % ' + (RINFO.r < 1 ? 'nižší' : 'vyšší') + ').' : '') + (!t.odds_app && t.odds_avg && t.odds_avg < t.odds ? ' Je to nejvyšší kurz na trhu, průměr je ' + fx(t.odds_avg, 2) + '.' : '')) +
    '</span></div><div class="fig"><b>' + fx(t.odds, 2) + '</b><small>kurz' + moveTxt(t.move) + '</small></div>' +
    (t.stake ? '<div class="fig"><b>' + fx(t.stake) + ' %</b><small>' + stakeSub(t.stake) + '</small></div>' : '') + addBtn(mi, t.key) + '</div>').join('');
}
function candLines(cs, mi){
  return cs.map(c => '<div class="cand"><span>' + esc(c.label) + '</span><span><b>' + pct(c.model) + '</b> pravděpodobnost, férový kurz ' + fx(c.fair, 2) +
    ', vyplatí se od ' + fx(c.fair * 1.05, 2) + '</span>' + addBtn(mi, c.key) + '</div>').join('');
}

function detailHtml(m, mi){
  const tips = tipsOf(m), cands = candsOf(m);
  return '<div class="det">' +
    (tips.length ? '<h3>Tipy v tomto zápase</h3>' + tipLines(tips, mi) : '') +
    (cands.length ? '<h3>Jistější sázky bez kurzu od sázkovky</h3>' + candLines(cands, mi) +
      '<p class="note">Zjisti kurz u své sázkovky. Vyplatí se, jen když je aspoň tak vysoký, jak je uvedeno.</p>' : '') +
    figsHtml(m) + cmpHtml(m) + motsHtml(m) +
    '<details class="more"><summary>Všechny trhy a vlastní kurz</summary>' + marketsTable(m, mi) + '</details></div>';
}

/* ---- řádky */
function probBar(m, small){
  const g = k => m.markets.find(x => x.key === k);
  const h = g('home'), d = g('draw'), a = g('away');
  if(!h || !d || !a) return '';
  const w = p => 'width:' + Math.max(p * 100, 2) + '%';
  return '<div class="bar3"><i class="h" style="' + w(h.model) + '"></i><i class="d" style="' + w(d.model) + '"></i><i class="a" style="' + w(a.model) + '"></i></div>' +
    '<div class="nums"><span class="nh">' + pct(h.model) + '</span><span class="nd">' + pct(d.model) + '</span><span class="na">' + pct(a.model) + '</span></div>';
}
/* ---- položky seznamu */
function isSel(k){ return S.sel && S.sel.k === k ? ' sel' : ''; }
function tipItem(x){
  const {m, i, t} = x, k = 't' + i + t.key;
  return {k, i, key: t.key, kind: 't', html: '<button class="it' + isSel(k) + '" data-k="' + esc(k) + '"><span class="ycard' + (t.suspicious ? ' s' : '') + '"></span>' +
    '<span class="itx"><b>' + esc(t.label) + '</b><span>' + esc(m.home) + ' – ' + esc(m.away) + '</span><span>' + esc(m.time) + (t.suspicious ? ', podezřelá výhoda' : '') + '</span></span>' +
    '<span class="fig od"><b>' + fx(t.odds, 2) + '</b><small>kurz</small></span></button>'};
}
function candItem(x){
  const k = 'c' + x.i + x.c.key;
  return {k, i: x.i, key: x.c.key, kind: 'c', html: '<button class="it' + isSel(k) + '" data-k="' + esc(k) + '"><span></span>' +
    '<span class="itx"><b>' + esc(x.c.label) + '</b><span>' + esc(x.m.home) + ' – ' + esc(x.m.away) + '</span><span>' + esc(x.m.time) + '</span></span>' +
    '<span class="fig pr"><b>' + pct(x.c.model) + '</b><small>šance</small></span></button>'};
}
function matchItem(m, i){
  const k = 'm' + i, n = tipsOf(m).length;
  return {k, i, kind: 'm', html: '<button class="it m' + isSel(k) + '" data-k="' + k + '"><span class="time">' + esc(m.time) + '</span>' +
    '<span class="itx"><b>' + esc(m.home) + '</b><span>' + esc(m.away) + '</span></span>' +
    '<span class="prob">' + probBar(m, true) + '</span>' +
    '<span class="flag">' + (n ? '<span class="ycard" title="' + n + ' ' + pl(n, 'tip', 'tipy', 'tipů') + '"></span>' : '') + '</span></button>'};
}

/* ---- ovládací prvky */
function chips(el, opts, cur, onpick){
  $(el).innerHTML = opts.map(o => '<button class="chip" aria-pressed="' + (o[0] === cur) + '" data-v="' + o[0] + '">' + o[1] + '</button>').join('');
  $(el).onclick = e => { const b = e.target.closest('button'); if(!b) return; onpick(parseFloat(b.dataset.v)); };
}
function drawControls(){
  const pr = $('#presets');
  pr.innerHTML = PRESETS.map(p => '<button class="preset" aria-pressed="' + (p[0] === S.maxo) + '" data-v="' + p[0] + '"><b>' + p[1] + '</b><span>' + p[2] + '</span></button>').join('');
  pr.onclick = e => { const b = e.target.closest('button'); if(!b) return; S.maxo = parseFloat(b.dataset.v); S.sel = null; savePrefs(); render(); };
  chips('#fEv', [[0, 'jakákoli'], [0.03, '3 %'], [0.05, '5 %'], [0.08, '8 %']], S.minev, v => { S.minev = v; S.sel = null; savePrefs(); render(); });
  chips('#fTgt', [[0, 'ne'], [2, '2,00'], [3, '3,00'], [5, '5,00']], S.tgt, v => { S.tgt = v; S.sel = null; savePrefs(); render(); });
  $('#vTips').classList.toggle('on', S.view === 'tips');
  $('#vMatches').classList.toggle('on', S.view === 'matches');
  $('#vTickets').classList.toggle('on', S.view === 'tickets');
}
const PRESETS = [[1.5, 'Bezpečné', 'kurz do 1,50'], [2.2, 'Vyváženě', 'kurz do 2,20'], [0, 'Bez limitu', 'všechny kurzy']];
function setView(v){ S.view = v; S.sel = null; render(); if(v === 'tickets') tkRefresh(true); }

function renderTabs(all){
  const comps = DATA.competitions || [];
  if(S.view !== 'matches' || comps.length < 2){ $('#tabs').innerHTML = ''; S.tab = 'all'; return; }
  if(S.tab !== 'all' && !comps.includes(S.tab)) S.tab = 'all';
  const tips = c => all.filter(m => m.league === c).reduce((n, m) => n + tipsOf(m).length, 0);
  let h = '<button class="tab' + (S.tab === 'all' ? ' on' : '') + '" data-tab="all">Vše <span class="n">' + all.length + '</span></button>';
  comps.forEach(c => {
    h += '<button class="tab' + (S.tab === c ? ' on' : '') + '" data-tab="' + esc(c) + '">' + esc(c) + ' <span class="n">' +
      all.filter(m => m.league === c).length + '</span>' + (tips(c) ? '<span class="mark" title="Jsou tu tipy"></span>' : '') + '</button>';
  });
  $('#tabs').innerHTML = h;
}

/* ---- technické podrobnosti */
function diagText(){
  const g = DATA && DATA.diag; if(!g) return '';
  const L = [];
  L.push('Datum: ' + DATA.date);
  L.push('Zdroj football-data.co.uk/fixtures.csv: ' + g.source_rows + ' zápasů' + (g.source_dates.length ? ', dny: ' + g.source_dates.join(', ') : ''));
  L.push('Zápasů ve zdroji pro tento den: ' + g.day_total);
  const un = Object.keys(g.unsupported).map(k => k + ' (' + g.unsupported[k] + ')').join(', ');
  if(un) L.push('Z lig, které aplikace nezobrazuje: ' + un);
  g.leagues.forEach(l => {
    L.push(l.league + ': ve zdroji ' + l.fixtures + ', spočítáno ' + l.modeled + ', historie ' + l.results + ' zápasů' + (l.last_result ? ' (poslední ' + l.last_result + ')' : ''));
    l.skipped.forEach(s => L.push('   vynecháno: ' + s.match + ': ' + s.reason));
  });
  (g.hockey || []).forEach(x => L.push('Hokej: ' + x));
  (DATA.notes || []).forEach(n => L.push('Poznámka: ' + n));
  return L.join('\n');
}
function drawDiag(){
  const t = diagText();
  $('#diag').innerHTML = t ? '<details><summary>Technické podrobnosti o zdrojích dat</summary><pre class="diag" id="diagTxt">' + esc(t) +
    '</pre><button class="btn" onclick="copyDiag()">Kopírovat</button></details>' : '';
}
function copyDiag(){ try{ navigator.clipboard.writeText($('#diagTxt').textContent); }catch(e){} }

/* ---- hlavní vykreslení */
function emptyHtml(title, text, extra){
  return '<div class="empty"><div class="h2">' + title + '</div><p>' + text + '</p>' + (extra || '') + '</div>';
}
/* ---- pravý panel */
function paneHead(m){
  return '<div class="plg">' + esc(m.league) + ', ' + esc(m.time) + '</div>' +
    '<h2 class="pt">' + esc(m.home) + '<i>–</i>' + esc(m.away) + '</h2>' +
    (probBar(m) ? '<div class="pbar prob">' + probBar(m) + '<div class="lgd"><span>domácí vyhrají</span><span>remíza</span><span>vyhrají hosté</span></div></div>' : '');
}
function pickBlock(m){
  const sel = S.sel; if(!sel || !sel.key) return '';
  const x = adjX(m.markets.find(y => y.key === sel.key)); if(!x) return '';
  if(sel.kind === 't' && x.ev !== null){
    return '<div class="pick"><div class="pl">' + esc(x.label) + '<small>' + (x.suspicious ? 'Podezřele vysoká výhoda, ověř sestavy a zranění.' : 'Doporučená sázka podle modelu') + '</small></div><div class="pf">' +
      '<div><b>' + fx(x.odds, 2) + '</b><small>kurz</small></div><div><b>+' + fx(x.ev * 100) + ' %</b><small>výhoda</small></div>' +
      '<div><b>' + (x.stake ? fx(x.stake) + ' %' : '–') + '</b><small>' + stakeSub(x.stake) + '</small></div></div>' + addBtn(sel.i, x.key) + '</div>';
  }
  if(sel.kind === 'c'){
    return '<div class="pick"><div class="pl">' + esc(x.label) + '<small>Kurz od sázkovky ještě nemáme, zjisti ho a porovnej.</small></div><div class="pf">' +
      '<div><b>' + pct(x.model) + '</b><small>šance</small></div><div><b>' + fx(x.fair, 2) + '</b><small>férový kurz</small></div>' +
      '<div><b>' + fx(x.fair * 1.05, 2) + '</b><small>vyplatí se od</small></div></div>' + addBtn(sel.i, x.key) + '</div>';
  }
  return '';
}
function paneHtml(tips){
  const sel = S.sel;
  if(!sel) return '<div class="pempty"><div class="h2">Vyber sázku nebo zápas vlevo</div><p>Tady se ukážou podrobnosti.</p></div>';
  if(sel.k === 'tk'){
    const tk = buildTickets(tips);
    return '<h2 class="pt">Tiket na kurz kolem ' + fx(S.tgt, 2) + '</h2>' +
      (tk.length ? '<p class="lead">Spojené tipy z různých zápasů, seřazené podle šance, že projdou. Každá další sázka v tiketu šanci snižuje, vsázej méně než u jednotlivých tipů.</p><div class="list">' + tk.map((t, n) => ticketHtml(t, n)).join('') + '</div>'
        : '<p class="lead">Z dnešních tipů se kurz ' + fx(S.tgt, 2) + ' s kladnou výhodou složit nedá.</p>');
  }
  const m = DATA.matches[sel.i];
  return paneHead(m) + pickBlock(m) + detailHtml(m, sel.i);
}

/* ---- hlavní vykreslení */
function emptyHtml(title, text, extra){
  return '<div class="empty"><div class="h2">' + title + '</div><p>' + text + '</p>' + (extra || '') + '</div>';
}
function render(){
  if(!DATA && S.view !== 'tickets') return;
  drawControls();
  const split = $('#split');
  if(S.view === 'tickets'){ renderTickets(); return; }
  if(DATA.error){ $('#list').innerHTML = ''; $('#pane').innerHTML = ''; $('#status').innerHTML = '<div class="notice warn">' + ICON_WARN + '<div>' + esc(DATA.error) + '</div></div>'; return; }
  $('#status').innerHTML = (DATA.notes || []).map(n => '<div class="notice warn">' + ICON_WARN + '<div>' + esc(n) + '</div></div>').join('');
  drawDiag();
  const all = DATA.matches, word = dayWord(DATA.date);
  const tips = all.length ? allTips() : [];
  $('#nTips').textContent = tips.length || ''; $('#nMatches').textContent = all.length || '';

  if(!all.length){
    $('#tabs').innerHTML = ''; $('#list').innerHTML = '';
    let extra = '';
    if(DATA.available_dates && DATA.available_dates.length){
      extra = '<p>Zdroj má zápasy na tyto dny:</p><div class="acts">' + DATA.available_dates.map(d => '<button class="btn" data-date="' + esc(d) + '">' + esc(dayWord(d) === 'dnes' || dayWord(d) === 'zítra' ? dayWord(d) + ' (' + d + ')' : d) + '</button>').join('') + '</div>';
    }
    $('#pane').style.display = 'block'; $('#side').style.display = 'none';
    $('#pane').innerHTML = emptyHtml('Na ' + word + ' nemáme žádné zápasy', esc(DATA.message || '') +
      ' Aplikace zobrazuje anglické, německé, španělské, italské, francouzské, nizozemské, portugalské, belgické, turecké, skotské a řecké ligy a evropské poháry. Česká fotbalová liga zatím chybí.', extra);
    return;
  }
  $('#pane').style.display = ''; $('#side').style.display = '';
  renderTabs(all);

  let items = [], h = '';
  if(S.view === 'tips'){
    const cands = allCands();
    const tk = tips.length >= 2 ? buildTickets(tips) : [];
    const ti = tips.map(tipItem);
    h += '<div class="sh">Tipy <small>' + tips.length + ' z ' + all.length + ' ' + pl(all.length, 'zápasu', 'zápasů', 'zápasů') + ' ' + esc(word) + '</small></div>';
    if(ti.length) h += '<div class="itl">' + ti.map(x => x.html).join('') + '</div>';
    else h += '<div class="empty"><p>Zvolené nastavení teď nesplňuje žádná sázka.</p><div class="acts">' +
      (S.maxo && S.maxo < 2.2 ? '<button class="btn" data-set="maxo" data-v="2.2">Povolit kurz do 2,20</button>' : '') +
      (S.maxo ? '<button class="btn" data-set="maxo" data-v="0">Zrušit limit kurzu</button>' : '') +
      (S.minev > 0 ? '<button class="btn" data-set="minev" data-v="0">Nechtít žádnou výhodu</button>' : '') +
      '<button class="btn" data-go="matches">Projít všechny zápasy</button></div></div>';
    items = items.concat(ti);
    if(S.tgt && tips.length >= 2){
      const k = 'tk';
      h += '<div class="sh">Tiket</div><div class="itl"><button class="it' + isSel(k) + '" data-k="tk"><span class="ycard"></span><span class="itx"><b>Tiket na kurz kolem ' + fx(S.tgt, 2) +
        '</b><span>' + (tk.length ? tk.length + ' ' + pl(tk.length, 'návrh', 'návrhy', 'návrhů') : 'z dnešních tipů nejde složit') + '</span></span><span></span></button></div>';
      items.push({k, kind: 'tk', i: -1});
    }
    if(cands.length){
      const ci = cands.map(candItem);
      h += '<div class="sh">Jistější sázky bez kurzu <small>šance aspoň 70 %</small></div><div class="itl">' + ci.map(x => x.html).join('') + '</div>';
      items = items.concat(ci);
    }
  } else {
    let ms = (S.tab === 'all' ? all.map((m, i) => [m, i]) : all.map((m, i) => [m, i]).filter(p => p[0].league === S.tab));
    ms.sort((a, b) => a[0].league.localeCompare(b[0].league, 'cs') || a[0].time.localeCompare(b[0].time));
    let lg = null;
    h += '<p class="lead" style="margin:0 0 6px">Pruh: tyrkysová = domácí vyhrají, šedá = remíza, oranžová = vyhrají hosté.</p>';
    ms.forEach(p => {
      if(S.tab === 'all' && p[0].league !== lg){ if(lg !== null) h += '</div>'; lg = p[0].league; h += '<div class="lgh">' + esc(lg) + '</div><div class="itl">'; }
      else if(S.tab !== 'all' && lg === null){ lg = p[0].league; h += '<div class="itl">'; }
      const it = matchItem(p[0], p[1]); items.push(it); h += it.html;
    });
    if(lg !== null) h += '</div>';
  }
  // výchozí výběr: první položka (na mobilu se detail neotevře sám)
  if(!S.sel || !items.some(x => x.k === S.sel.k)){
    const f = items[0];
    S.sel = f ? {k: f.k, i: f.i, key: f.key, kind: f.kind} : null;
  }
  $('#list').innerHTML = h;
  document.querySelectorAll('#list .it').forEach(b => b.classList.toggle('sel', !!S.sel && b.dataset.k === S.sel.k));
  $('#pane').innerHTML = paneHtml(tips);
}


/* ---- můj tiket */
let TK = [], WL = [], TKBUSY = false, DELARM = null;
const nowIso = () => { const d = new Date(), p = n => String(n).padStart(2, '0'); return iso(d) + 'T' + p(d.getHours()) + ':' + p(d.getMinutes()); };
const newId = () => Math.random().toString(36).slice(2, 10) + Date.now().toString(36).slice(-4);
const num = v => parseFloat(String(v).replace(',', '.').replace(/\s/g, ''));
const kc = x => (x === null || x === undefined || isNaN(x)) ? '–' : fx(x, Math.abs(x - Math.round(x)) < 0.005 ? 0 : 2) + ' Kč';
const STATE_TXT = {draft: 'rozpracovaný', open: 'čeká se', won: 'vyšel', lost: 'nevyšel', void: 'vrácený', cashout: 'výběr předem'};
const LEG_TXT = {open: 'čeká se', won: 'vyšla', lost: 'nevyšla', void: 'vrácena'};
function toast(t){ const e = $('#toast'); e.textContent = t; e.classList.add('on'); clearTimeout(toast.t); toast.t = setTimeout(() => e.classList.remove('on'), 2200); }
function tkCalc(t){
  const live = t.legs.filter(l => l.status !== 'void');
  const full = live.length > 0 && live.every(l => l.odds > 1);
  const odds = full ? live.reduce((a, l) => a * l.odds, 1) : null;
  let state;
  if(!t.placed) state = 'draft';
  else if(t.cashout !== null && t.cashout !== undefined) state = 'cashout';
  else if(t.legs.some(l => l.status === 'lost')) state = 'lost';
  else if(t.legs.some(l => l.status === 'open')) state = 'open';
  else state = live.length ? 'won' : 'void';
  const payout = state === 'cashout' ? t.cashout : state === 'won' ? (odds ? t.stake * odds : 0) : state === 'void' ? t.stake : state === 'lost' ? 0 : null;
  return {odds, state, payout, profit: payout === null ? null : payout - t.stake};
}
const draftTk = () => TK.find(t => !t.placed);
function balance(){
  let b = 0;
  WL.forEach(x => { b += x.type === 'deposit' ? x.amount : -x.amount; });
  TK.filter(t => t.placed).forEach(t => { b -= t.stake; b += tkCalc(t).payout || 0; });
  return Math.round(b * 100) / 100;
}
function drawTkCount(){
  const d = draftTk(), open = TK.filter(t => t.placed && tkCalc(t).state === 'open').length;
  $('#nTk').textContent = (d ? d.legs.length : 0) + open || '';
  RINFO = computeRatio();
  const b = balance(), w = $('#walAmt'); w.textContent = kc(b); w.style.color = b > 0 ? 'var(--yellow)' : '';
}
async function walSave(){
  const r = await api('/api/wallet', {wallet: WL});
  if(r.error){ toast(r.error); return false; }
  return true;
}
function openWallet(){ S.view = 'tickets'; S.sel = {k: 'kwallet', kind: 'k', id: 'wallet'}; render(); tkRefresh(false); }
async function walMove(type){
  const inp = $('#walIn'), v = num(inp.value);
  if(!(v >= 0.01 && v <= 1e7)){ toast('Zadej částku v Kč.'); return; }
  if(type === 'withdraw' && v > balance() + 0.004){ toast('Na kontě je jen ' + kc(balance()) + '.'); return; }
  WL.push({id: newId(), type, amount: Math.round(v * 100) / 100, date: nowIso(), note: ''});
  await walSave(); drawTkCount(); render(); toast(type === 'deposit' ? 'Vloženo ' + kc(v) : 'Vybráno ' + kc(v));
}
function walDel(id){
  if(DELARM !== 'w' + id){ DELARM = 'w' + id; render(); return; }
  WL = WL.filter(x => x.id !== id); DELARM = null; walSave(); drawTkCount(); render();
}
function walLedger(){
  const e = WL.map(x => ({date: x.date, id: x.id, text: x.type === 'deposit' ? 'Vklad na konto' : 'Výběr z konta', amt: x.type === 'deposit' ? x.amount : -x.amount, tx: true}));
  TK.filter(t => t.placed).forEach(t => {
    const c = tkCalc(t), nm = t.legs.length + ' ' + pl(t.legs.length, 'sázka', 'sázky', 'sázek');
    e.push({date: t.created, text: 'Vsazen tiket (' + nm + ')', amt: -t.stake});
    const end = t.legs.map(l => l.date).filter(Boolean).sort().pop() || t.created;
    if(c.state === 'won') e.push({date: end + 'T23:59', text: 'Výhra tiketu (' + nm + ')', amt: c.payout});
    if(c.state === 'cashout') e.push({date: end + 'T23:59', text: 'Předčasný výběr tiketu (' + nm + ')', amt: c.payout});
    if(c.state === 'void') e.push({date: end + 'T23:59', text: 'Vrácený tiket (' + nm + ')', amt: t.stake});
  });
  return e.sort((a, b) => (b.date || '').localeCompare(a.date || ''));
}
function walletHtml(){
  const b = balance(), dep = WL.filter(x => x.type === 'deposit').reduce((a, x) => a + x.amount, 0), wd = WL.filter(x => x.type === 'withdraw').reduce((a, x) => a + x.amount, 0);
  let h = '<div class="plg">Virtuální peněženka pro tvoje tikety</div><h2 class="pt">Herní konto</h2>' +
    '<div class="figs"><div class="box big"><b class="' + (b > 0 ? 'pos' : '') + '">' + kc(b) + '</b><small>zůstatek</small></div>' +
    '<div class="box"><b>' + kc(dep) + '</b><small>vloženo celkem</small></div><div class="box"><b>' + kc(wd) + '</b><small>vybráno celkem</small></div></div>' +
    '<h3>Vklad a výběr</h3><div class="tkin"><input class="field" id="walIn" type="text" inputmode="decimal" placeholder="částka" aria-label="Částka v Kč"><b>Kč</b>' +
    '<button class="btn fill" onclick="walMove(\'deposit\')">Vložit na konto</button><button class="btn" onclick="walMove(\'withdraw\')">Vybrat z konta</button></div>' +
    '<p class="note">Je to jen evidence v aplikaci, žádné skutečné peníze se nepohybují. Vsazený tiket stáhne vklad z konta, výhra se připíše po vyhodnocení, vrácená sázka vrátí vklad.</p>' +
    guardHtml() + dataHtml() + '<h3>Pohyby na kontě</h3>';
  const led = walLedger();
  h += led.length ? led.map(x => '<div class="cand"><span>' + esc(x.text) + '<br><small class="dim">' + esc(dateCz((x.date || '').slice(0, 16))) + '</small></span><span class="' + (x.amt >= 0 ? 'st-won' : 'st-lost') + '"><b>' + (x.amt >= 0 ? '+' : '−') + kc(Math.abs(x.amt)) + '</b>' +
    (x.tx ? ' <button class="addb" data-wdel="' + esc(x.id) + '" title="Smazat pohyb">' + (DELARM === 'w' + x.id ? 'Opravdu?' : '×') + '</button>' : '') + '</span></div>').join('') : '<p class="lead">Zatím žádné pohyby. Vlož na konto částku, ze které budeš sázet.</p>';
  return h;
}
async function tkSave(){
  const r = await api('/api/tickets', {tickets: TK});
  if(r.error){ toast(r.error); return false; }
  return true;
}
async function tkRefresh(settle){
  api('/api/wallet').then(w => { if(w.wallet){ WL = w.wallet; drawTkCount(); } });
  api('/api/settings').then(c => { if(c && c.guard_pct !== undefined) GUARD = {pct: c.guard_pct, day: c.guard_day}; });
  api('/api/backups').then(c => { if(c && c.backups){ BK = c.backups; } });
  if(TKBUSY) return;
  TKBUSY = true;
  if(settle && S.view === 'tickets') $('#tkMsg') && ($('#tkMsg').textContent = 'Vyhodnocuji…');
  const r = await api('/api/tickets' + (settle ? '?settle=1' : ''));
  TKBUSY = false;
  if(!r.tickets) return;
  const d = draftTk();
  TK = r.tickets;
  if(d){ const i = TK.findIndex(t => t.id === d.id); if(i >= 0) TK[i] = d; else TK.unshift(d); }   // rozpracovaný tiket nepřepisovat
  const oldR = RINFO.r;
  drawTkCount();
  if(S.view === 'tickets' || (DATA && RINFO.r !== oldR)) render();
}
function addLeg(i, key, mine){
  const m = DATA && DATA.matches[i]; if(!m) return;
  const x = m.markets.find(y => y.key === key); if(!x) return;
  let t = draftTk();
  if(!t){ t = {id: newId(), created: nowIso(), placed: false, stake: 0, legs: []}; TK.unshift(t); }
  const date = m.date || DATA.date;
  if(t.legs.some(l => l.home === m.home && l.away === m.away && l.date === date && l.key === key)){ toast('Tahle sázka už v tiketu je.'); return false; }
  if(t.legs.length >= 30){ toast('Tiket může mít nejvýš 30 sázek.'); return false; }
  const o = mine > 1 ? mine : (x.odds > 1 ? adjX(x).odds : null);
  t.legs.push({div: m.div || '', league: m.league, date, time: m.time, home: m.home, away: m.away, key, label: x.label, odds: o, odds0: x.odds > 1 ? x.odds : null, edited: mine > 1, status: 'open', auto: false, p: x.model});
  tkSave(); drawTkCount();
  return true;
}
function addFromBtn(b){
  const [i, key] = b.dataset.add.split('|');
  const tr = b.closest('tr'), inp = tr && tr.querySelector('.oddin');
  if(addLeg(parseInt(i, 10), key, inp ? num(inp.value) : 0)) toast('Přidáno do tiketu (' + draftTk().legs.length + ' ' + pl(draftTk().legs.length, 'sázka', 'sázky', 'sázek') + ')');
}
function addAll(n){
  const tk = buildTickets(allTips())[n]; if(!tk) return;
  let c = 0;
  tk.legs.forEach(l => { if(addLeg(l.i, l.t.key, 0)) c++; });
  toast('Přidáno ' + c + ' ' + pl(c, 'sázka', 'sázky', 'sázek') + ' do tiketu');
}
function selTicket(id){ S.sel = {k: 'k' + id, kind: 'k', id}; DELARM = null; PLACE_ARM = false; render(); }
function tkStats(){
  let staked = 0, back = 0, won = 0, lost = 0, wait = 0;
  TK.filter(t => t.placed).forEach(t => {
    const c = tkCalc(t);
    if(c.state === 'won' || c.state === 'lost'){ staked += t.stake; back += c.payout; c.state === 'won' ? won++ : lost++; }
    else if(c.state === 'cashout'){ staked += t.stake; back += c.payout; }
    else if(c.state === 'open') wait += t.stake;
  });
  return {staked, back, profit: back - staked, won, lost, wait, rate: won + lost ? won / (won + lost) : null};
}
function walItem(){
  const k = 'kwallet', b = balance();
  return '<button class="it' + isSel(k) + '" data-k="kwallet"><span class="ycard" style="background:var(--home)"></span><span class="itx"><b>Herní konto</b><span>vklady, výběry a pohyby</span></span><span class="fig"><b class="' + (b > 0 ? 'st-won' : '') + '">' + kc(b) + '</b><small>zůstatek</small></span></button>';
}
function tkItem(t){
  const c = tkCalc(t), k = 'k' + t.id;
  const first = t.legs[0] ? t.legs[0].home + ' – ' + t.legs[0].away + (t.legs.length > 1 ? ' a další' : '') : 'zatím prázdný';
  const right = !t.placed ? '<span class="fig"><b>' + (c.odds ? fx(c.odds, 2) : '–') + '</b><small>kurz</small></span>'
    : (c.profit !== null ? '<span class="fig"><b class="st-' + (c.profit > 0 ? 'won' : (c.profit < 0 ? 'lost' : 'void')) + '">' + (c.profit > 0 ? '+' : '') + kc(c.profit) + '</b><small>' + STATE_TXT[c.state] + '</small></span>'
      : '<span class="fig"><b class="st-open">' + kc(t.stake) + '</b><small>čeká se</small></span>');
  return '<button class="it' + isSel(k) + '" data-k="' + esc(k) + '"><span class="ycard' + (c.state === 'lost' ? ' s' : '') + '"></span><span class="itx"><b>' +
    (t.placed ? t.legs.length + ' ' + pl(t.legs.length, 'sázka', 'sázky', 'sázek') + ', kurz ' + (c.odds ? fx(c.odds, 2) : '–') : 'Rozpracovaný tiket, ' + t.legs.length + ' ' + pl(t.legs.length, 'sázka', 'sázky', 'sázek')) +
    '</b><span>' + esc(first) + '</span><span>' + esc(dateCz(t.created)) + '</span></span>' + right + '</button>';
}
function dateCz(iso){ return iso && iso.length >= 10 ? Number(iso.slice(8, 10)) + '. ' + Number(iso.slice(5, 7)) + '. ' + (iso.length >= 16 ? iso.slice(11, 16) : '') : ''; }
let TF = {q: '', st: ''};
function tkMatch(t){
  const c = tkCalc(t);
  if(TF.st && c.state !== TF.st) return false;
  const q = TF.q.trim().toLowerCase(); if(!q) return true;
  return (t.note || '').toLowerCase().includes(q) || t.legs.some(l => (l.home + ' ' + l.away + ' ' + l.league + ' ' + l.label).toLowerCase().includes(q));
}
function tkListHtml(){
  const dr = draftTk(), all = TK.filter(t => t.placed).sort((a, b) => (b.created || '').localeCompare(a.created || '')), placed = all.filter(tkMatch);
  let h = '';
  if(dr) h += '<div class="sh">Rozpracovaný</div><div class="itl">' + tkItem(dr) + '</div>';
  if(placed.length) h += '<div class="sh">Vsazené tikety' + (placed.length !== all.length ? ' (' + placed.length + ' z ' + all.length + ')' : '') + '</div><div class="itl">' + placed.map(tkItem).join('') + '</div>';
  else if(all.length) h += '<div class="empty"><p>Žádný tiket nevyhovuje filtru.</p></div>';
  return h;
}
function renderTickets(){
  $('#tabs').innerHTML = ''; S.tab = 'all';
  $('#pane').style.display = ''; $('#side').style.display = '';
  const dr = draftTk(), placed = TK.filter(t => t.placed).sort((a, b) => (b.created || '').localeCompare(a.created || ''));
  const st = tkStats();
  let h = '<div class="sh">Souhrn <small id="tkMsg"></small></div><div class="figs">' +
    '<div class="box"><b>' + kc(st.staked) + '</b><small>vsazeno (vyhodnocené)</small></div>' +
    '<div class="box"><b class="' + (st.profit > 0 ? 'st-won' : (st.profit < 0 ? 'st-lost' : '')) + '">' + (st.profit > 0 ? '+' : '') + kc(st.profit) + '</b><small>zisk / ztráta</small></div>' +
    '<div class="box"><b>' + (st.rate === null ? '–' : pct(st.rate)) + '</b><small>úspěšnost (' + st.won + ' z ' + (st.won + st.lost) + ')</small></div>' +
    (st.wait ? '<div class="box"><b>' + kc(st.wait) + '</b><small>čeká na výsledek</small></div>' : '') + '</div>';
  const items = [];
  h += '<div class="itl" style="margin-top:12px">' + walItem() + statsItem() + '</div>';
  if(dr) items.push('k' + dr.id);
  placed.forEach(t => items.push('k' + t.id));
  if(placed.length) h += '<div class="tkf"><input class="field" id="tkQ" type="search" placeholder="Hledat tým, ligu, poznámku" aria-label="Hledat v tiketech" value="' + esc(TF.q) + '"><select class="field" id="tkS" aria-label="Stav tiketu" style="flex:0 0 120px">' +
    [['', 'Všechny'], ['open', 'Čeká se'], ['won', 'Vyšly'], ['lost', 'Nevyšly'], ['cashout', 'Vybrané']].map(([v, n]) => '<option value="' + v + '"' + (TF.st === v ? ' selected' : '') + '>' + n + '</option>').join('') + '</select></div>';
  h += '<div id="tkItems">' + tkListHtml() + '</div>';
  if(!dr && !placed.length) h += '<div class="empty"><p>Zatím tu nic není. U každé sázky v Tipech a v detailu zápasu je tlačítko „+ Do tiketu“.</p></div>';
  if(!S.sel || !(items.includes(S.sel.k) || S.sel.k === 'kwallet' || S.sel.k === 'kstats')){ const f = items[0] || 'kwallet'; S.sel = f ? {k: f, kind: 'k', id: f.slice(1)} : null; }
  $('#list').innerHTML = h;
  document.querySelectorAll('#list .it').forEach(b => b.classList.toggle('sel', !!S.sel && b.dataset.k === S.sel.k));
  const t = S.sel && TK.find(x => x.id === S.sel.id);
  if(S.sel && S.sel.k === 'kwallet'){ $('#pane').innerHTML = walletHtml(); return; }
  if(S.sel && S.sel.k === 'kstats'){ $('#pane').innerHTML = statsHtml(); return; }
  $('#pane').innerHTML = t ? (t.placed ? placedHtml(t) : draftHtml(t)) :
    '<div class="pempty"><div class="h2">Můj tiket</div><p>Vyber sázky v Tipech nebo v detailu zápasu (tlačítko „+ Do tiketu“), doplň si u nich kurz od své sázkovky a vklad. Po odehrání zápasů se tiket vyhodnotí sám, kde to jde.</p></div>';
  drawDraftSum();
}
function legMatch(l){ return esc(l.home) + ' – ' + esc(l.away) + ', ' + esc(l.league) + ', ' + esc(dateCz(l.date)) + ' ' + esc(l.time || ''); }
function draftHtml(t){
  let h = '<div class="plg">Rozpracovaný tiket</div><h2 class="pt">Můj tiket</h2>';
  if(!t.legs.length) return h + '<p class="lead">Tiket je prázdný. Přidej sázky tlačítkem „+ Do tiketu“.</p>';
  h += '<p class="lead">Doplň u každé sázky kurz přesně tak, jak ho vidíš u své sázkovky, a celkový vklad. Pak tiket uložíš jako vsazený.</p>';
  h += t.legs.map((l, j) => '<div class="leg"><div class="tx"><b>' + esc(l.label) + '</b><span>' + legMatch(l) + '</span></div>' +
    '<input class="field oddin' + (l.odds > 1 ? '' : ' bad') + '" type="text" inputmode="decimal" placeholder="kurz" aria-label="Kurz: ' + esc(l.label) + '" data-odds="' + j + '" value="' + (l.odds ? String(l.odds).replace('.', ',') : '') + '">' +
    '<button class="addb" data-rm="' + j + '" aria-label="Odebrat sázku" title="Odebrat">×</button></div>').join('');
  h += '<div class="figs" style="margin-top:14px"><div class="box big"><b id="sOdds">–</b><small>celkový kurz</small></div>' +
    '<div class="box"><div class="tkin"><input class="field" id="sStake" type="text" inputmode="decimal" placeholder="0" aria-label="Celkový vklad" value="' + (t.stake ? String(t.stake).replace('.', ',') : '') + '"><b>Kč</b></div><small>celkový vklad</small></div>' +
    '<div class="box big"><b id="sWin">–</b><small>možná výhra</small></div></div>' +
    '<p class="note" id="sNote"></p>' + noteHtml(t) +
    '<div class="acts" style="margin-top:12px"><button class="btn fill" id="sPlace" data-act="place">Uložit jako vsazený</button><button class="btn" data-act="del">Smazat tiket</button></div>';
  return h;
}
function drawDraftSum(){
  const t = S.view === 'tickets' && S.sel && TK.find(x => x.id === S.sel.id); if(!t || t.placed || !$('#sOdds')) return;
  const c = tkCalc(t), miss = t.legs.filter(l => !(l.odds > 1)).length;
  $('#sOdds').textContent = c.odds ? fx(c.odds, 2) : '–';
  $('#sWin').textContent = c.odds && t.stake > 0 ? kc(t.stake * c.odds) : '–';
  const bal = balance(), over = t.stake > bal + 0.004;
  const ok = t.legs.length > 0 && !miss && t.stake > 0 && !over;
  $('#sPlace').disabled = !ok; $('#sPlace').style.opacity = ok ? 1 : .5;
  $('#sNote').style.color = ''; $('#sPlace').textContent = 'Uložit jako vsazený';
  $('#sNote').textContent = miss ? 'Chybí kurz u ' + miss + ' ' + pl(miss, 'sázky', 'sázek', 'sázek') + '.' : (t.stake > 0 ? (over ? 'Na herním kontě máš jen ' + kc(bal) + '. Vlož peníze na konto (tlačítko Konto nahoře).' : 'Zůstatek konta po vsazení: ' + kc(bal - t.stake) + '.') : 'Doplň celkový vklad. Na kontě máš ' + kc(bal) + '.');
}
function legAutoHint(l){
  return l.status !== 'open' ? (l.auto ? 'vyhodnoceno automaticky z výsledku zápasu' : 'označeno ručně') :
    (l.div ? 'vyhodnotí se samo po zápase, nebo ji označ ručně' : 'u této soutěže nemáme výsledky, označ sázku ručně');
}
function noteHtml(t){ return '<h3>Poznámka</h3><textarea class="field" id="tkNote" rows="2" maxlength="200" placeholder="Proč jsi to vsadil, na co si dát pozor…">' + esc(t.note || '') + '</textarea>'; }
function placedHtml(t){
  const c = tkCalc(t);
  let h = '<div class="plg">Vsazený tiket, ' + esc(dateCz(t.created)) + '</div><h2 class="pt">Tiket <span class="badge st-' + c.state + '">' + STATE_TXT[c.state] + '</span></h2>';
  h += '<div class="figs"><div class="box big"><b>' + (c.odds ? fx(c.odds, 2) : '–') + '</b><small>celkový kurz</small></div>' +
    '<div class="box"><b>' + kc(t.stake) + '</b><small>vsazeno</small></div>' +
    (c.state === 'open' ? '<div class="box"><b>' + (c.odds ? kc(t.stake * c.odds) : '–') + '</b><small>možná výhra</small></div>'
      : '<div class="box"><b class="' + (c.profit > 0 ? 'pos' : (c.profit < 0 ? 'neg' : '')) + '">' + (c.profit > 0 ? '+' : '') + kc(c.profit) + '</b><small>' + (c.profit >= 0 ? 'zisk' : 'ztráta') + ', vyplaceno ' + kc(c.payout) + '</small></div>') + '</div>';
  h += '<h3>Sázky na tiketu</h3>' + t.legs.map((l, j) => '<div class="leg ' + l.status + '"><div class="tx"><b>' + esc(l.label) + ' <span class="badge st-' + l.status + '" style="font-size:12px">' + LEG_TXT[l.status] + '</span></b><span>' + legMatch(l) + '</span>' + (l.actual ? '<span class="act">Skutečnost: <b>' + esc(l.actual) + '</b></span>' : '') + '</div>' +
    '<div class="fig"><b>' + fx(l.odds, 2) + '</b><small>kurz</small></div><span></span>' +
    '<div class="lstat"><span class="note" style="margin:0 6px 0 0">' + legAutoHint(l) + '</span>' +
    (l.status === 'open' ? '<button class="addb w" data-ls="' + j + ':won">Vyšla</button><button class="addb l" data-ls="' + j + ':lost">Nevyšla</button><button class="addb" data-ls="' + j + ':void">Vrácena</button>'
      : '<button class="addb" data-ls="' + j + ':open">Vrátit na „čeká se“</button>') + '</div></div>').join('');
  if(c.state === 'open') h += '<h3>Předčasný výběr</h3><div class="tkin"><input class="field" id="coIn" type="text" inputmode="decimal" placeholder="částka" aria-label="Částka předčasného výběru"><b>Kč</b><button class="btn" data-act="cashout">Uzavřít za tuto částku</button></div><p class="note">Když ti sázkovka nabídla výplatu ještě před koncem zápasů a ty jsi ji vzal, zadej ji tady. Částka se připíše na konto.</p>';
  if(c.state === 'cashout') h += '<div class="acts" style="margin-top:12px"><button class="btn" data-act="uncash">Zrušit předčasný výběr</button></div>';
  h += noteHtml(t);
  h += '<div class="acts" style="margin-top:14px"><button class="btn fill" data-act="settle">Vyhodnotit teď</button><button class="btn" data-act="del">' + (DELARM === t.id ? 'Opravdu smazat? Vklad se vrátí na konto' : 'Smazat tiket') + '</button></div>';
  h += '<p class="note">Fotbalové ligy se vyhodnocují samy, jakmile zdroj dat zveřejní výsledek (často až následující den). Poháry a hokej označ ručně.</p>';
  return h;
}
async function tkAction(a){
  const t = S.sel && TK.find(x => x.id === S.sel.id); if(!t) return;
  if(a === 'settle'){ await tkRefresh(true); toast('Vyhodnoceno'); return; }
  if(a === 'cashout'){
    const v = num($('#coIn').value);
    if(!(v >= 0 && v <= 1e7) || $('#coIn').value.trim() === ''){ toast('Zadej částku v Kč.'); return; }
    t.cashout = Math.round(v * 100) / 100; await tkSave(); drawTkCount(); render(); toast('Tiket uzavřen, na konto přibylo ' + kc(t.cashout)); return;
  }
  if(a === 'uncash'){ t.cashout = null; await tkSave(); drawTkCount(); render(); return; }
  if(a === 'del'){
    if(t.placed && DELARM !== t.id){ DELARM = t.id; render(); return; }
    TK = TK.filter(x => x.id !== t.id); DELARM = null; S.sel = null;
    await tkSave(); drawTkCount(); render(); return;
  }
  if(a === 'place'){
    const c = tkCalc(t);
    if(!c.odds || !(t.stake > 0)) return;
    if(t.stake > balance() + 0.004){ toast('Na kontě je málo peněz.'); return; }
    const w = guardWarn(t);
    if(w.length && !PLACE_ARM){ PLACE_ARM = true; $('#sNote').textContent = 'Pozor: ' + w.join('; ') + '. Chceš tiket opravdu vsadit? Klikni na tlačítko ještě jednou.'; $('#sNote').style.color = 'var(--red)'; $('#sPlace').textContent = 'Přesto vsadit'; return; }
    PLACE_ARM = false;
    t.placed = true; t.created = nowIso();
    await tkSave(); drawTkCount(); S.sel = {k: 'k' + t.id, kind: 'k', id: t.id}; render(); toast('Tiket uložen');
  }
}
function tkFilterUpdate(){
  const el = $('#tkItems'); if(!el) return;
  el.innerHTML = tkListHtml();
  document.querySelectorAll('#list .it').forEach(b => b.classList.toggle('sel', !!S.sel && b.dataset.k === S.sel.k));
}
$('#list').addEventListener('input', e => { if(e.target.id === 'tkQ'){ TF.q = e.target.value; tkFilterUpdate(); } });
$('#list').addEventListener('change', e => { if(e.target.id === 'tkS'){ TF.st = e.target.value; tkFilterUpdate(); } });
$('#pane').addEventListener('input', e => {
  const t = S.sel && TK.find(x => x.id === S.sel.id); if(!t) return;
  if(e.target.id !== 'tkNote' && t.placed) return;
  if(e.target.dataset.odds !== undefined){ const o = num(e.target.value), l = t.legs[+e.target.dataset.odds]; if(l){ l.odds = o > 1 && o <= 1000 ? o : null; l.edited = true; e.target.classList.toggle('bad', !l.odds); } }
  else if(e.target.id === 'tkNote'){ t.note = e.target.value.slice(0, 200); }
  else if(e.target.id === 'sStake'){ PLACE_ARM = false; const v = num(e.target.value); t.stake = v > 0 && v <= 1e7 ? Math.round(v * 100) / 100 : 0; }
  else return;
  drawDraftSum();
});
$('#pane').addEventListener('change', e => { if(e.target.id === 'gPct' || e.target.id === 'gDay'){ guardSave(); return; } if(e.target.dataset.odds !== undefined || e.target.id === 'sStake' || e.target.id === 'tkNote'){ tkSave(); drawTkCount(); } });
$('#pane').addEventListener('click', e => {
  const da = e.target.closest('button[data-dact]'); if(da){ dataAction(da.dataset.dact); return; }
  const rs = e.target.closest('button[data-restore]'); if(rs){ restoreBackup(rs.dataset.restore); return; }
  const ad = e.target.closest('button[data-adj]'); if(ad){ S.adj = S.adj ? 0 : 1; savePrefs(); render(); return; }
  const wd = e.target.closest('button[data-wdel]'); if(wd){ walDel(wd.dataset.wdel); return; }
  const a = e.target.closest('button[data-add]'); if(a){ addFromBtn(a); return; }
  const aa = e.target.closest('button[data-addall]'); if(aa){ addAll(parseInt(aa.dataset.addall, 10)); return; }
  const r = e.target.closest('button[data-rm]');
  if(r){ const t = draftTk(); if(t){ t.legs.splice(+r.dataset.rm, 1); tkSave(); drawTkCount(); render(); } return; }
  const ls = e.target.closest('button[data-ls]');
  if(ls){
    const t = S.sel && TK.find(x => x.id === S.sel.id); const [j, st] = ls.dataset.ls.split(':');
    if(t && t.legs[+j]){ t.legs[+j].status = st; t.legs[+j].auto = false; tkSave(); drawTkCount(); render(); }
    return;
  }
  const ac = e.target.closest('button[data-act]'); if(ac) tkAction(ac.dataset.act);
});


/* ---- statistiky, ochrana banku, data, automatické obnovení */
let GUARD = {pct: 5, day: 5}, BK = [], PLACE_ARM = false;
function groupOf(k){
  if(k.startsWith('yc_')) return 'Žluté karty';
  if(k.startsWith('co_')) return 'Rohy';
  if(k.startsWith('fo_')) return 'Fauly';
  if(/^(over|under|btts|h_o|a_o|h_wtn|a_wtn)/.test(k)) return 'Góly';
  if(/^(ah_|h_m15|a_m15)/.test(k)) return 'Handicap';
  return 'Výsledek zápasu';
}
function statRows(legs, fn){
  const g = {};
  legs.forEach(l => { const k = fn(l), r = g[k] || (g[k] = {n: 0, w: 0, o: 0, y: 0}); r.n++; r.o += l.odds; if(l.status === 'won'){ r.w++; r.y += l.odds - 1; } else r.y -= 1; });
  return Object.entries(g).sort((a, b) => b[1].n - a[1].n).map(([k, r]) => '<tr><td>' + esc(k) + '</td><td>' + r.n + '</td><td>' + pct(r.w / r.n) + '</td><td>' + fx(r.o / r.n, 2) +
    '</td><td class="' + (r.y > 0 ? 'pos' : 'neg') + '">' + (r.y > 0 ? '+' : '') + fx(r.y / r.n * 100, 0) + ' %</td></tr>').join('');
}
function statTable(title, legs, fn){
  return '<h3>' + title + '</h3><div class="tw"><table><tr><th></th><th>Sázek</th><th>Vyšlo</th><th>Prům. kurz</th><th>Výnos na sázku</th></tr>' + statRows(legs, fn) + '</table></div>';
}
function balanceChart(){
  const led = walLedger().slice().reverse(); let b = 0; const pts = [0];
  led.forEach(x => { b += x.amt; pts.push(b); });
  if(pts.length < 3) return '<p class="lead">Graf konta se objeví, až tam budou aspoň dva pohyby.</p>';
  const mn = Math.min(...pts), mx = Math.max(...pts), W = 600, H = 150, pad = 8, sp = (mx - mn) || 1;
  const xy = pts.map((v, i) => (pad + i * (W - 2 * pad) / (pts.length - 1)).toFixed(1) + ',' + (H - pad - (v - mn) / sp * (H - 2 * pad)).toFixed(1)).join(' ');
  return '<svg viewBox="0 0 ' + W + ' ' + H + '" width="100%" role="img" aria-label="Vývoj zůstatku konta" style="max-height:170px"><polyline points="' + xy + '" fill="none" stroke="var(--yellow)" stroke-width="2.5" stroke-linejoin="round"/></svg>' +
    '<div class="dim" style="display:flex;justify-content:space-between;font-size:12px"><span>od ' + kc(mn) + '</span><span>nejvíc ' + kc(mx) + '</span></div>';
}
function statsHtml(){
  const placed = TK.filter(t => t.placed), legs = [];
  placed.forEach(t => t.legs.forEach(l => { if((l.status === 'won' || l.status === 'lost') && l.odds > 1) legs.push(l); }));
  let h = '<div class="plg">Jak ti sázení jde</div><h2 class="pt">Statistiky</h2>';
  if(!legs.length) return h + '<p class="lead">Statistiky se objeví po prvních vyhodnocených sázkách na vsazených tiketech.</p>' + '<h3>Vývoj konta</h3>' + balanceChart();
  const st = tkStats(), roi = st.staked ? st.profit / st.staked : 0, won = legs.filter(l => l.status === 'won').length;
  h += '<div class="figs"><div class="box big"><b class="' + (st.profit > 0 ? 'pos' : (st.profit < 0 ? 'neg' : '')) + '">' + (st.profit > 0 ? '+' : '') + kc(st.profit) + '</b><small>zisk z vyhodnocených tiketů</small></div>' +
    '<div class="box"><b class="' + (roi > 0 ? 'pos' : (roi < 0 ? 'neg' : '')) + '">' + (st.staked ? (roi > 0 ? '+' : '') + fx(roi * 100, 1) + ' %' : '–') + '</b><small>výnos z vkladu (ROI)</small></div>' +
    '<div class="box"><b>' + pct(won / legs.length) + '</b><small>sázek vyšlo (' + won + ' z ' + legs.length + ')</small></div></div>';
  h += ratioHtml() + '<h3>Vývoj konta</h3>' + balanceChart();
  h += statTable('Podle typu sázky', legs, l => groupOf(l.key)) + statTable('Podle soutěže', legs, l => l.league || 'jiné');
  // kalibrace modelu
  const cal = legs.filter(l => l.p > 0);
  h += '<h3>Drží model, co slibuje?</h3>';
  if(cal.length < 10) h += '<p class="lead">Porovnání potřebuje aspoň 10 vyhodnocených sázek přidaných touto verzí aplikace (zatím ' + cal.length + ').</p>';
  else{
    const exp = cal.reduce((a, l) => a + l.p, 0), act = cal.filter(l => l.status === 'won').length;
    const bins = [[0, .6, 'do 60 %'], [.6, .7, '60 až 70 %'], [.7, .8, '70 až 80 %'], [.8, 1.01, 'nad 80 %']];
    h += '<p class="lead">Model u těchto sázek čekal <b>' + fx(exp, 1) + '</b> výher, ve skutečnosti jich vyšlo <b>' + act + '</b>. ' +
      (act < exp - Math.sqrt(exp) ? 'Vychází to hůř, než model čekal. Buď měj větší rezervu u kurzu, nebo mu věř míň.' : (act > exp + Math.sqrt(exp) ? 'Vychází to líp, než model čekal.' : 'To je v mezích běžného kolísání.')) + '</p>' +
      '<div class="tw"><table><tr><th>Model čekal</th><th>Sázek</th><th>Čekáno</th><th>Vyšlo</th></tr>' + bins.map(([a, b, n]) => {
        const g = cal.filter(l => l.p >= a && l.p < b); if(!g.length) return '';
        return '<tr><td>' + n + '</td><td>' + g.length + '</td><td>' + pct(g.reduce((x, l) => x + l.p, 0) / g.length) + '</td><td>' + pct(g.filter(l => l.status === 'won').length / g.length) + '</td></tr>';
      }).join('') + '</table></div>';
  }
  return h + '<p class="note">Čísla jsou z tvých vsazených tiketů. Při malém počtu sázek hodně kolísají, pořádně vypovídají až po desítkách sázek.</p>';
}
function ratioHtml(){
  const r = RINFO;
  let h = '<h3>Tvoje kurzy proti datům aplikace</h3>';
  if(!r.r) return h + '<p class="lead">Zatím ' + r.n + ' z 5 potřebných sázek s kurzem, který sis sám přepsal. Po pěti aplikace zjistí, o kolik se tvá sázkovka liší, a podle toho přepočítá kurzy u tipů.</p>';
  return h + '<p class="lead">Tvé kurzy jsou průměrně o <b>' + fx(Math.abs(1 - r.r) * 100, 1) + ' %</b> ' + (r.r < 1 ? 'nižší' : 'vyšší') + ' než v datech aplikace (medián z ' + r.n + ' sázek). Tipy ' + (S.adj ? 'se s tím počítají.' : 'se s tím zatím nepočítají.') + '</p>' +
    '<div class="acts"><button class="btn" data-adj="1">' + (S.adj ? 'Počítat s mými kurzy: zapnuto' : 'Počítat s mými kurzy: vypnuto') + '</button></div>';
}
function statsItem(){
  return '<button class="it' + isSel('kstats') + '" data-k="kstats"><span class="ycard" style="background:var(--away)"></span><span class="itx"><b>Statistiky</b><span>úspěšnost, zisk, drží model?</span></span></button>';
}
function dataHtml(){
  return '<h3>Data: export a záloha</h3><div class="acts"><button class="btn" data-dact="export">Exportovat do CSV (Excel)</button><button class="btn" data-dact="backup">Zálohovat tikety a konto</button><button class="btn" data-dact="open">Otevřít složku</button></div>' +
    '<p class="note" id="dMsg">Soubory se ukládají do složky Dokumenty\\SazkovySkener.</p>' +
    (BK.length ? '<div>' + BK.slice(0, 5).map(n => '<div class="cand"><span>' + esc(n) + '</span><button class="addb" data-restore="' + esc(n) + '">' + (DELARM === 'r' + n ? 'Opravdu obnovit?' : 'Obnovit') + '</button></div>').join('') + '</div>' : '');
}
function guardHtml(){
  return '<h3>Ochrana banku</h3><p class="note" style="margin-top:0">Před vsazením tě aplikace upozorní, když vsadíš víc než tohle.</p><div class="tkin">' +
    '<span>Víc než</span><input class="field" style="width:64px;font-size:15px" id="gPct" type="text" inputmode="decimal" value="' + GUARD.pct + '" aria-label="Nejvyšší vklad v procentech konta"><span>% konta na jeden tiket, nebo víc než</span>' +
    '<input class="field" style="width:64px;font-size:15px" id="gDay" type="text" inputmode="decimal" value="' + GUARD.day + '" aria-label="Nejvíc tiketů za den"><span>tiketů za den</span></div>';
}
async function dataAction(a){
  const msg = t => { const e = $('#dMsg'); if(e) e.textContent = t; };
  if(a === 'export'){ const r = await api('/api/export', {}); msg(r.error || 'Uloženo do ' + r.dir + ': ' + r.files.join(', ')); }
  else if(a === 'backup'){ const r = await api('/api/backup', {}); if(r.error) msg(r.error); else { BK = r.backups; render(); msg('Záloha uložena: ' + r.name); } }
  else if(a === 'open'){ const r = await api('/api/openfolder', {}); msg(r.error || 'Složka: ' + r.dir); }
}
async function restoreBackup(n){
  if(DELARM !== 'r' + n){ DELARM = 'r' + n; render(); return; }
  DELARM = null;
  const r = await api('/api/restore', {name: n});
  if(r.error){ toast(r.error); render(); return; }
  await tkRefresh(false); toast('Obnoveno: ' + r.tickets + ' tiketů, ' + r.wallet + ' pohybů konta');
}
async function guardSave(){
  const p = num($('#gPct').value), d = num($('#gDay').value);
  if(!(p >= 0 && p <= 100 && d >= 0 && d <= 100)){ toast('Zadej čísla od 0 do 100.'); return; }
  GUARD = {pct: p, day: d};
  await api('/api/settings', {guard_pct: p, guard_day: d});
}
function guardWarn(t){
  const w = [], bal = balance(), today = iso(new Date());
  if(GUARD.pct > 0 && bal > 0 && t.stake > bal * GUARD.pct / 100) w.push('vsazená částka je ' + fx(t.stake / bal * 100, 0) + ' % konta (tvůj limit je ' + GUARD.pct + ' %)');
  const n = TK.filter(x => x.placed && (x.created || '').slice(0, 10) === today).length;
  if(GUARD.day > 0 && n >= GUARD.day) w.push('dnes už máš ' + n + ' ' + pl(n, 'tiket', 'tikety', 'tiketů') + ' (tvůj limit je ' + GUARD.day + ')');
  return w;
}
let AUTOBUSY = false;
async function autoRefresh(){
  if(AUTOBUSY || !DATA || DATA.error || !$('#date').value || $('#date').value !== iso(new Date())) return;
  AUTOBUSY = true;
  const prev = allTips().length;
  const d = await api('/api/tips?date=' + encodeURIComponent($('#date').value));
  AUTOBUSY = false;
  if(!d || d.error || !d.matches || d.matches.length !== DATA.matches.length) return;
  DATA = d; const now = allTips().length;
  if(S.view !== 'tickets') render();
  if(now > prev){ toast('Nové tipy: ' + (now - prev)); document.title = '(' + now + ') Sázkový skener'; }
}
setInterval(autoRefresh, 20 * 60 * 1000);

/* ---- události */
$('#tabs').addEventListener('click', e => { const b = e.target.closest('button'); if(!b) return; S.tab = b.dataset.tab; S.sel = null; render(); });
function pick(k){
  const el = document.querySelector('#list .it[data-k="' + k + '"]'); if(!el) return;
  let kind = k === 'tk' ? 'tk' : k[0], i = -1, key = null;
  if(kind !== 'tk'){ i = parseInt(k.slice(1), 10); key = kind === 'm' ? null : k.slice(1 + String(i).length); }
  S.sel = {k, i, key, kind};
  render();
  const r = $('#pane').getBoundingClientRect(); if(r.top < 0) window.scrollBy(0, r.top - 12);
}
$('#list').addEventListener('click', e => {
  const d = e.target.closest('button[data-date]');
  if(d){ $('#date').value = d.dataset.date; load(); return; }
  const s = e.target.closest('button[data-set]');
  if(s){ S[s.dataset.set] = parseFloat(s.dataset.v); S.sel = null; savePrefs(); render(); return; }
  const g = e.target.closest('button[data-go]');
  if(g){ setView(g.dataset.go); return; }
  const it = e.target.closest('.it');
  if(it){ if(S.view === 'tickets') selTicket(it.dataset.k.slice(1)); else pick(it.dataset.k); }
});
$('#pane').addEventListener('click', e => {
  const d = e.target.closest('button[data-date]');
  if(d){ $('#date').value = d.dataset.date; load(); return; }
});

async function initApp(){
  $('#date').value = iso(new Date());
  CFG = await api('/api/settings');
  const u = CFG.ui || {};     // trvalé nastavení je na serveru, protože adresa okna se při každém spuštění mění
  if(typeof u.maxo === 'number') S.maxo = normMax(u.maxo);
  if(typeof u.minev === 'number') S.minev = u.minev;
  if(typeof u.tgt === 'number') S.tgt = u.tgt;
  if(typeof u.bank === 'number') S.bank = u.bank;
  if(typeof u.adj === 'number') S.adj = u.adj;
  if(u.theme) document.documentElement.setAttribute('data-theme', u.theme);
  load();
  tkRefresh(true);
  if(CFG.error) return;
  applyCfg();
  if(CFG.note) showUpd(esc(CFG.note));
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
        elif url.path == "/api/backtest":
            if not self._allowed(True):
                return
            self._json(200, backtest_status())
        elif url.path == "/api/wallet":
            if not self._allowed(True):
                return
            with _TK_LOCK:
                self._json(200, {"wallet": load_wallet()})
        elif url.path == "/api/tickets":
            if not self._allowed(True):
                return
            qs = urllib.parse.parse_qs(url.query)
            try:
                self._json(200, {"tickets": tickets_payload(settle=qs.get("settle", ["0"])[0] == "1")})
            except Exception as e:  # noqa
                self._json(200, {"error": f"Chyba: {e}", "tickets": []})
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
                "bookmaker": load_config().get("bookmaker", "best"),
                "ui": load_config().get("ui", {}) if isinstance(load_config().get("ui", {}), dict) else {},
                "guard_pct": load_config().get("guard_pct", 5),
                "guard_day": load_config().get("guard_day", 5),
            })
        elif url.path == "/api/backups":
            if not self._allowed(True):
                return
            self._json(200, {"backups": list_backups(), "dir": export_dir()})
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
        if n < 0 or n > (600_000 if path in ("/api/tickets", "/api/wallet") else 10_000):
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
                if "bookmaker" in body:
                    if body["bookmaker"] not in BOOKMAKERS:
                        raise UpdateError("Neznámá sázkovka.")
                    cfg["bookmaker"] = body["bookmaker"]
                if isinstance(body.get("ui"), dict):
                    ui = {}
                    for k, lo, hi in (("maxo", 0, 1000), ("minev", 0, 1), ("tgt", 0, 1000), ("bank", 0, 1e8), ("adj", 0, 1)):
                        v = body["ui"].get(k)
                        if isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v) and lo <= v <= hi:
                            ui[k] = v
                    if body["ui"].get("theme") in ("dark", "light"):
                        ui["theme"] = body["ui"]["theme"]
                    cfg["ui"] = ui
                for k, lo, hi in (("guard_pct", 0, 100), ("guard_day", 0, 100)):
                    if k in body:
                        try:
                            v = float(body[k])
                        except (TypeError, ValueError):
                            raise UpdateError("Neplatná hodnota ochrany banku.")
                        if not math.isfinite(v) or not lo <= v <= hi:
                            raise UpdateError("Hodnota ochrany banku je mimo rozsah.")
                        cfg[k] = int(v) if v == int(v) else round(v, 1)
                save_config(cfg)
                self._json(200, {"ok": True})
            elif path == "/api/export":
                d, files = export_csv()
                self._json(200, {"dir": d, "files": files})
            elif path == "/api/backup":
                d, name = make_backup()
                self._json(200, {"dir": d, "name": name, "backups": list_backups()})
            elif path == "/api/restore":
                nt, nw = restore_backup(body.get("name"))
                self._json(200, {"tickets": nt, "wallet": nw})
            elif path == "/api/openfolder":
                d = export_dir()
                if hasattr(os, "startfile"):
                    os.startfile(d)  # noqa - jen Windows
                self._json(200, {"dir": d})
            elif path == "/api/wallet":
                try:
                    items = clean_wallet(body.get("wallet"))
                except ValueError as e:
                    raise UpdateError(str(e))
                with _TK_LOCK:
                    save_wallet(items)
                self._json(200, {"wallet": items})
            elif path == "/api/tickets":
                raw = body.get("tickets")
                if not isinstance(raw, list) or len(raw) > 300:
                    raise UpdateError("Neplatný seznam tiketů.")
                try:
                    items = [clean_ticket(t) for t in raw]
                except ValueError as e:
                    raise UpdateError(str(e))
                with _TK_LOCK:
                    save_tickets(items)
                self._json(200, {"tickets": [ticket_calc(t) for t in items]})
            elif path == "/api/backtest/start":
                self._json(200, {"started": start_backtest()})
            elif path == "/api/backtest/reset":
                cfg = load_config()
                cfg.pop("calib", None)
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
