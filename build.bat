@echo off
setlocal
cd /d "%~dp0"

where py >nul 2>nul
if errorlevel 1 (
  echo Nainstaluj Python 3.12 z https://www.python.org/downloads/ a spust build znovu.
  pause
  exit /b 1
)

py -m pip install --upgrade pyinstaller pywebview
if errorlevel 1 goto :err

py -m PyInstaller --noconfirm --clean --onefile --windowed --icon assets/icon.ico --name SazkovySkener launcher.py
if errorlevel 1 goto :err

echo.
echo Hotovo: dist\SazkovySkener.exe
pause
exit /b 0

:err
echo Sestaveni selhalo.
pause
exit /b 1
