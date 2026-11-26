"""
Připraví aktualizaci: spočítá kontrolní součet app_core.py a zapíše version.json.

Postup vydání nové verze:
    1. v app_core.py zvyš APP_VERSION
    2. python publish_update.py "co je nového"
    3. git add app_core.py version.json && git commit -m "Verze X" && git push

Aplikace si pak při startu (nebo po kliknutí na Aktualizovat) nabídne novou verzi.
Adresu repozitáře lze změnit druhým argumentem:
    python publish_update.py "poznámka" https://raw.githubusercontent.com/UZIVATEL/REPO/main
"""
import hashlib
import json
import os
import re
import sys

DEFAULT_BASE = "https://raw.githubusercontent.com/patrisproky-blip/sazkovy-skener/main"


def main():
    notes = sys.argv[1] if len(sys.argv) > 1 else ""
    base = (sys.argv[2] if len(sys.argv) > 2 else DEFAULT_BASE).rstrip("/")
    if not base.startswith("https://"):
        print(__doc__)
        return 1
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "app_core.py"), "rb") as f:
        code = f.read()
    m = re.search(rb'^APP_VERSION\s*=\s*"([0-9.]+)"', code, re.M)
    if not m:
        print("V app_core.py chybí APP_VERSION.")
        return 1
    version = m.group(1).decode()
    manifest = {"version": version, "url": base + "/app_core.py",
                "sha256": hashlib.sha256(code).hexdigest(), "notes": notes}
    with open(os.path.join(here, "version.json"), "w", encoding="utf-8") as f:
        json.dump(manifest, f, ensure_ascii=False, indent=2)
        f.write("\n")
    print(f"version.json zapsán pro verzi {version}")
    print("Teď: git add app_core.py version.json && git commit && git push")
    return 0


if __name__ == "__main__":
    sys.exit(main())
