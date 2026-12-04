# Sázkový skener

Okenní aplikace pro Windows: vybereš den a ukáže zápasy, kde model vidí hodnotu proti kurzům
(Premier League, Championship, Bundesliga, 2. Bundesliga, La Liga, Segunda, Serie A a B, Ligue 1, Eredivisie,
Primeira Liga, belgická, turecká, skotská a řecká liga, Liga mistrů, Evropská a Konferenční liga).

## Co aplikace ukazuje

- Zápasy jsou rozdělené do záložek podle soutěží (každá záložka ukazuje počet zápasů a tipů).
- U každého zápasu: pravděpodobnosti výsledku, očekávané góly, žluté karty, rohy a fauly.
- Trhy: 1X2, dvojitá šance, Over/Under 1.5/2.5/3.5, oba týmy skórují, rohy, fauly, žluté karty.
  Kurzy zdarma jsou jen na 1X2 a Over/Under 2.5; u ostatních trhů je férový kurz a pole pro tvůj kurz s výpočtem EV.
- U obou týmů: forma, průměr gólů za posledních 10 zápasů, čistá konta, karty, rohy, fauly a odpočinek.
- Motivace: odhad z pozice v tabulce (boj o titul, o poháry, o záchranu, střed tabulky).
  Je to jen orientační odhad, model nezná zranění ani rotace.
- Pohárové zápasy (Liga mistrů, Evropská, Konferenční liga): statistiky, karty, rohy a motivace se přebírají z domácích lig týmů
  (kromě hlavních lig i Itálie, Francie, Nizozemsko, Portugalsko, Belgie, Turecko a Skotsko, jen jako zdroj dat).
  Tým, který v těchto datech nenajdeme, zůstane jen s Elo ratingem a kurzy.
- Hokej: česká extraliga (záložka „Hokej – Česká extraliga“). Výsledek za 60 minut, vítěz včetně prodloužení, Over/Under 4.5/5.5/6.5 gólu, oba týmy skórují, očekávaný počet gólů a průměry za 10 zápasů.
  Pozor: zdarma API TheSportsDB vrací jen asi 15 zápasů na sezónu, takže rozpis extraligy je neúplný a dnešní zápasy tam často nejsou. Hokej proto zatím nespoléhej.
  Data jdou z TheSportsDB (zdarma, bez kurzů, takže je vidět jen férový kurz). API dává jen výřez zápasů, proto si aplikace historii ukládá a s každým spuštěním ji doplňuje; model naběhne, až je uloženo aspoň 30 zápasů. Motivace u hokeje chybí.
- Filtr „Max. kurz“ (výchozí 1.50): ukáže jen tipy s kurzem do limitu. U trhů bez kurzu od sázkovky (Over 1.5, dvojitá šance…) přidá „jistější sázky“ s pravděpodobností od 70 %, férovým kurzem a kurzem, od kterého se vyplatí.
- Můj tiket (záložka „Moje tikety“): u každé sázky je tlačítko „+ Do tiketu“. V tiketu si u každé sázky upravíš kurz podle své sázkovky, doplníš celkový vklad a uložíš ho jako vsazený. Aplikace spočítá celkový kurz a možnou výhru. Fotbalové ligy se po zápase vyhodnotí samy z výsledků (výsledek, góly, oba skórují, handicapy, karty, rohy, fauly; remíza u „sázky bez remízy“ vrací vklad), poháry a hokej označíš tlačítky Vyšla / Nevyšla / Vrácena. Souhrn ukazuje vsazeno, zisk nebo ztrátu a úspěšnost. Tikety se ukládají do souboru tickets.json ve složce dat aplikace a přežijí aktualizaci.
- Herní konto (tlačítko „Konto“ nahoře): virtuální peněženka jako u sázkové kanceláře. Vložíš si na ni částku, vsazený tiket z ní stáhne vklad (bez dost peněz tiket vsadit nejde), výhra se po vyhodnocení připíše, vrácená sázka vrátí vklad. Je tam historie všech pohybů a výběr peněz. Jen evidence v aplikaci, ukládá se do wallet.json.
- Ikonka aplikace (žlutá karta na hřišti) je ve složce assets. Do SazkovySkener.exe se dostane při sestavení (build.bat nebo GitHub Actions), tedy ne přes aktualizaci tlačítkem. Aby se ikonka objevila, stáhni znovu nový exe.
- Rozsah sázek: žluté karty 1.5 až 7.5, rohy 6.5 až 13.5, fauly 17.5 až 29.5, góly navíc Over/Under 4.5. Jistější sázky v nabídce mají férový kurz aspoň 1,12 a z každé skupiny jsou nejvýš dvě, aby se neukazovaly nesmyslně nízké kurzy.
- Statistiky (v Moje tikety): zisk, výnos z vkladu, úspěšnost, graf vývoje konta, výsledky podle typu sázky a soutěže a porovnání, jestli model drží, co slibuje (kolik výher čekal a kolik vyšlo).
- Ochrana banku: před vsazením tě aplikace upozorní, když vsadíš víc než zvolené procento konta nebo když dnes už máš moc tiketů. Limity nastavíš na stránce Herní konto.
- Pohyb kurzů: u tipu je šipka, o kolik kurz stoupl nebo klesl od prvního načtení zápasu. Aplikace si první kurzy pamatuje (odds_hist.json).
- Export a záloha: tikety, sázky a konto do CSV pro Excel a záloha do zipu, ze které jde obnovit (složka Dokumenty\SazkovySkener). Před obnovením se uloží současný stav.
- Automatické obnovení tipů každých 20 minut u dnešního dne, nové tipy oznámí.
- Vklad u tipů se počítá ze zůstatku herního konta, když není zadaný bank.
- Nastavení (filtr kurzů, bank, motiv) se ukládá do config.json, takže zůstane i po restartu. Dřív se ukládalo v prohlížeči a při každém spuštění se ztrácelo, protože se mění adresa okna.
- Kurzy tvé sázkovky: zdroj dat má kurzy jen pro 1X2 a Over/Under 2.5, ostatní si zadáváš sám. V Nastavení si můžeš zvolit, jestli se pro tyto dva trhy bere nejvyšší kurz, průměr, Bet365 nebo Pinnacle. Hlavně se ale aplikace učí z tvých tiketů: když si u pěti a více sázek přepíšeš kurz, zjistí, o kolik se tvá sázkovka liší od dat, a kurzy i výhodu u tipů podle toho přepočítá (vypnout jde ve Statistikách).
- Tikety: ke každému jde napsat poznámku, vsazený tiket jde uzavřít předčasně za částku, kterou ti sázkovka nabídla (částka se připíše na konto), a seznam tiketů jde hledat podle týmu, ligy nebo poznámky a filtrovat podle stavu.
- U automaticky vyhodnocené sázky je vidět skutečnost: počet rohů, karet, faulů nebo gólů (s rozdělením domácí:hosté), u ostatních sázek skóre. Doplní se i u starších už vyhodnocených sázek. Skutečnost je i v CSV exportu.
- Přesnější rohy, karty a fauly: počty mají v praxi větší rozptyl než Poissonovo rozdělení (hodně rohů nebo žádný se stává častěji, než se čeká). Model teď rozptyl odhaduje z historie každé ligy a pracuje se záporným binomickým rozdělením. Šance u krajních hranic (Over 13.5 rohů, Under 1.5 karty) tak nejsou přehnaně jisté. U pohárů zatím zůstává Poisson.
- Vzhled: černé pozadí, vlevo seznam (Tipy / Všechny zápasy), vpravo detail vybrané sázky nebo zápasu. Nahoře tři styly: Bezpečné (kurz do 1,50), Vyváženě (do 2,20) a Bez limitu; v „Upřesnit“ minimální výhoda a tiket. Tip = žlutá karta, pruh pravděpodobností: tyrkysová = domácí, šedá = remíza, oranžová = hosté. Pouze pro počítač (bez mobilního zobrazení).

## Poprvé (sestavení .exe)

**Varianta A – na svém Windows:** nainstaluj Python 3.12, spusť `build.bat`.
Výsledek je `dist\SazkovySkener.exe`.

**Varianta B – přes GitHub:** nahraj složku do repozitáře, na záložce Actions spusť *Build exe*
a stáhni hotové `SazkovySkener.exe`.

Okno používá Microsoft Edge WebView2 (je ve Windows 11 a v novějších Windows 10).
Kdyby chybělo, aplikace se otevře v prohlížeči.

## Nastavení v aplikaci (⚙)

- **Klíč The Odds API** – zdarma na the-odds-api.com, potřeba jen pro evropské poháry.
- **Adresa aktualizací** – odkaz na `version.json` (viz níže).

Nastavení a stažená data jsou ve složce `%APPDATA%\SazkovySkener`.

## Aktualizace jedním kliknutím

Adresa aktualizací je předvyplněná na tento repozitář (soubor `version.json` v `main`).

Vydání nové verze:
1. Uprav `app_core.py` a zvyš `APP_VERSION`.
2. Spusť `python publish_update.py "co je nového"` (zapíše `version.json` s kontrolním součtem).
3. `git add app_core.py version.json`, commit a push do `main`.
4. V aplikaci klikni na **⟳ Aktualizovat → Nainstalovat**. Okno se samo přepne na novou verzi.

Aplikace stáhne novou verzi jen přes https, ověří kontrolní součet, zkontroluje, že jde o platný
program a že verze je vyšší než aktuální. Kdyby se nová verze nespustila, vrátí se k předchozí.
Změny v `launcher.py` (okno) vyžadují nový `.exe`.

Pozor: kdo ovládá adresu aktualizací, ovládá program, který se ti spouští na počítači.
Používej jen vlastní repozitář.
