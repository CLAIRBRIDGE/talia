#!/usr/bin/env python3
"""Check the pinned update proof and require false variants to be rejected."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import lean_default

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--lean', default=lean_default(ROOT))
    args = parser.parse_args()
    version = subprocess.run([args.lean, '--version'], cwd=ROOT / 'proofs', check=True,
                             capture_output=True, text=True, encoding='utf-8').stdout.strip()
    if not re.search(r'\bversion 4\.24\.0\b', version):
        raise ValueError(f'expected pinned Lean 4.24.0, got {version}')
    source = ROOT / 'proofs/Updates.lean'
    text = source.read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b', text):
        raise ValueError('proof source contains a forbidden proof escape hatch')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(source, out / 'Updates.lean')
    cases = [('Updates', text, True)]
    for name, before, after in [
        ('MissingPreservation', 'after key = before key)', 'after key = after key)'),
        ('SequentialSwap', '| .y => some (fun before => before .x)', '| .y => some (fun before => before .y)'),
    ]:
        if text.count(before) != 1:
            raise ValueError(f'proof mutation no longer uniquely matches: {before}')
        cases.append((name, text.replace(before, after), False))
    records = []
    for name, contents, should_pass in cases:
        path = out / f'{name}.lean'
        path.write_text(contents, encoding='utf-8')
        run = subprocess.run([args.lean, '-DwarningAsError=true', str(path)],
                             cwd=ROOT / 'proofs', capture_output=True, text=True, timeout=60, encoding='utf-8')
        output = run.stdout + run.stderr
        (out / f'{name}.log').write_text(output, encoding='utf-8')
        passed = run.returncode == 0 if should_pass else (
            run.returncode != 0 and any(message in output.lower() for message in ('unsolved goals', 'type mismatch')))
        if should_pass and 'sorryAx' in output:
            passed = False
        records.append({'name': name, 'expected': 'accepted' if should_pass else 'proof failure',
                        'returncode': run.returncode, 'passed': passed})
        print(f'{name}: {"PASS" if passed else "FAIL"}')
    result = {'lean': version, 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
              'scope': 'Abstract total, distinct-target scalar updates; not the compiler implementation',
              'checks': records, 'passed': all(record['passed'] for record in records)}
    (out / 'proofs.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    return 0 if result['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
