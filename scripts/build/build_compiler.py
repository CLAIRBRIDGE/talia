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
    subprocess.run(['cargo', 'build', '--release', '--locked', '--offline'], cwd=ROOT, check=True)
    destination = ROOT / 'dist' / executable_name('talia')
    destination.parent.mkdir(exist_ok=True)
    shutil.copy2(cargo_binary(ROOT, 'talia', 'release'), destination)
    print(f'Built {destination} ({destination.stat().st_size:,} bytes)')
