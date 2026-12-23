"""Native Rust/Pest compiler commands shared by validation runners."""

import json
import os
from pathlib import Path
import subprocess
from scripts.build.native_tools import cargo_binary

ROOT = Path(__file__).resolve().parents[2]


def prepare():
    env = os.environ.copy()
    env.setdefault('CARGO_PROFILE_DEV_DEBUG', '0')
    env['CARGO_INCREMENTAL'] = '1'
    subprocess.run(['cargo', 'build', '--locked', '--offline', '--bin', 'talia'], cwd=ROOT, env=env, check=True)


def command():
    return [str(cargo_binary(ROOT, 'talia'))]


def compare_artifacts(left, right, manifests=False):
    left, right = Path(left), Path(right)
    expected = {p.name: p.read_bytes() for p in left.iterdir() if p.suffix in ('.tla', '.cfg')}
    actual = {p.name: p.read_bytes() for p in right.iterdir() if p.suffix in ('.tla', '.cfg')}
    if actual != expected:
        raise ValueError(f'emitted TLA+/configs differ between {left} and {right}')
    if manifests:
        expected_manifest = json.loads((left / 'manifest.json').read_text(encoding='utf-8'))
        actual_manifest = json.loads((right / 'manifest.json').read_text(encoding='utf-8'))
        if actual_manifest != expected_manifest:
            raise ValueError(f'manifest values differ between {left} and {right}')


def compile_sources(sources, destination):
    destination = Path(destination)
    if len(sources) != 1:
        raise ValueError('the Talia CLI accepts one entry source; add use declarations')
    subprocess.run([*command(), 'compile', *map(str, sources), '--out', str(destination)], check=True)
    return destination
