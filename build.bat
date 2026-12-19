@echo off
cd /d "%~dp0"

where cargo >nul 2>nul
if errorlevel 1 (
    echo Cargo not found. Install Rust from https://rustup.rs and run this file again.
    pause
    exit /b 1
)

cargo build --release
if errorlevel 1 (
    echo Build failed.
    pause
    exit /b 1
)

echo Done: target\release\camreader.exe
pause
