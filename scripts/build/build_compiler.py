#!/usr/bin/env python3
"""Build the canonical native compiler into dist/talia."""

from pathlib import Path
import shutil
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import cargo_binary, executable_name

ROOT = Path(__file__).resolve().parents[2]

if __name__ == '__main__':
    no_build = '--no-build' in sys.argv[1:]
    if not no_build:
        subprocess.run(['cargo', 'build', '--release', '--locked', '--offline'], cwd=ROOT, check=True)
    source = cargo_binary(ROOT, 'talia', 'release')
    if not source.is_file():
        raise SystemExit(f'release binary not found: {source}')
    destination = ROOT / 'dist' / executable_name('talia')
    destination.parent.mkdir(exist_ok=True)
    shutil.copy2(source, destination)
    print(f'Built {destination} ({destination.stat().st_size:,} bytes)')
