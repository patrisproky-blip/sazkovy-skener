"""
Sázkový skener – spouštěč (okno aplikace).

Tenká vrstva, která se mění zřídka. Otevře okno, spustí jádro (app_core.py) a při
aktualizaci z tlačítka v aplikaci načte novější jádro ze složky s daty bez nového instalátoru.

Vývoj:   python launcher.py
Sestavení .exe: build.bat
"""
import importlib.util
import os
import re
import sys
import threading
import time
import traceback

APP_NAME = "SazkovySkener"
_default_data = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), APP_NAME)
os.environ.setdefault("SAZKOVY_DATA", _default_data)  # musí být nastaveno před importem jádra
DATA_DIR = os.environ["SAZKOVY_DATA"]
UPDATE_FILE = os.path.join(DATA_DIR, "core", "app_core.py")

_state = {"server": None, "url": "", "n": 0}


def show(url):
    """Zobrazí novou adresu v okně (přepíše main())."""


def log(msg):
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        with open(os.path.join(DATA_DIR, "launcher.log"), "a", encoding="utf-8") as f:
            f.write(time.strftime("%Y-%m-%d %H:%M:%S ") + msg + "\n")
    except OSError:
        pass


def ver(s):
    try:
        return tuple(int(x) for x in str(s).split("."))
    except ValueError:
        return (0,)


def file_version(path):
    with open(path, encoding="utf-8") as f:
        m = re.search(r'^APP_VERSION\s*=\s*"([0-9.]+)"', f.read(), re.M)
    return ver(m.group(1)) if m else (0,)


def load_module(path):
    _state["n"] += 1
    spec = importlib.util.spec_from_file_location(f"app_core_upd{_state['n']}", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for attr in ("APP_VERSION", "make_server"):
        if not hasattr(mod, attr):
            raise ImportError(f"V jádru chybí {attr}")
    return mod


def quarantine(path):
    try:
        os.replace(path, path + ".bad")
    except OSError:
        pass


def load_core():
    """Vrátí (modul jádra, poznámka). Novější stažené jádro má přednost před vestavěným."""
    import app_core as bundled
    note = ""
    for path in (UPDATE_FILE, UPDATE_FILE + ".prev"):
        if not os.path.exists(path):
            continue
        try:
            if file_version(path) <= ver(bundled.APP_VERSION):
                continue
            return load_module(path), note
        except Exception:  # noqa
            log("Načtení aktualizace selhalo:\n" + traceback.format_exc())
            quarantine(path)
            note = "Nainstalovaná aktualizace se nepodařila spustit, používá se předchozí verze."
    return bundled, note


def _serve(core, note):
    os.environ["SAZKOVY_NOTE"] = note
    server = core.make_server(0)
    server.on_reload = reload_app
    threading.Thread(target=server.serve_forever, daemon=True).start()
    _state["server"] = server
    _state["url"] = f"http://127.0.0.1:{server.server_address[1]}/"
    return _state["url"]


def start():
    core, note = load_core()
    try:
        return _serve(core, note)
    except Exception:  # noqa
        log("Start jádra selhal:\n" + traceback.format_exc())
        import app_core as bundled
        if core is not bundled:
            quarantine(UPDATE_FILE)
        return _serve(bundled, "Aktualizace se nepodařilo spustit, používá se vestavěná verze.")


def reload_app():
    """Zavolá se po instalaci aktualizace: restartuje jádro a přepne okno na nové."""
    old = _state["server"]
    try:
        old.shutdown()
        old.server_close()
    except Exception:  # noqa
        log(traceback.format_exc())
    show(start())


def fallback(url):
    """Bez okna (chybí WebView2/pywebview): otevře prohlížeč a malé okno s tlačítkem Ukončit."""
    import webbrowser
    global show
    show = webbrowser.open
    webbrowser.open(url)
    try:
        import tkinter as tk
        root = tk.Tk()
        root.title("Sázkový skener")
        tk.Label(root, text="Sázkový skener běží v prohlížeči.\nZavřením tohoto okna aplikaci ukončíš.",
                 padx=24, pady=16).pack()
        tk.Button(root, text="Otevřít znovu", command=lambda: webbrowser.open(_state["url"])).pack(pady=(0, 16))
        root.mainloop()
    except Exception:  # noqa
        while True:
            time.sleep(3600)


def main():
    global show
    url = start()
    try:
        import webview
        window = webview.create_window("Sázkový skener", url, width=1100, height=820, min_size=(640, 480))
        show = window.load_url
        webview.start()
    except Exception:  # noqa
        log("Okno aplikace se nepodařilo otevřít, používám prohlížeč:\n" + traceback.format_exc())
        fallback(_state["url"])
    try:
        _state["server"].shutdown()
    except Exception:  # noqa
        pass


if __name__ == "__main__":
    main()
