#!/usr/bin/env python3
"""Run pinned SANY on every accepted compiler corpus output, without model checking."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, java_default, verify_jar
from scripts.build.tool_settings import JAVA_STACK_ARGUMENT


def accepted(returncode, output, module):
    return (returncode == 0 and f'Semantic processing of module {module}\n' in output
            and not re.search(r'\*\*\*.*(?:[Ee]rror|Abort)|Fatal errors', output))


def run_sany(module, destination, java, jar):
    destination.mkdir(parents=True, exist_ok=False)
    temporary = destination / 'tmp'
    temporary.mkdir()
    command = [java, JAVA_STACK_ARGUMENT, f'-Djava.io.tmpdir={temporary}', '-cp', str(jar.resolve()),
               'tla2sany.SANY', str(module.resolve())]
    try:
        result = subprocess.run(command, capture_output=True, timeout=30)
        output = (result.stdout + result.stderr).decode(errors='replace')
        code = result.returncode
    except subprocess.TimeoutExpired as error:
        output = ((error.stdout or b'') + (error.stderr or b'')).decode(errors='replace')
        code = None
    (destination / 'sany.log').write_text(output, encoding='utf-8')
    return {'command': command, 'returncode': code, 'accepted': accepted(code, output, module.stem),
            'module_sha256': hashlib.sha256(module.read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path, help='corpus.json from validate_compiler_corpus.py')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    parser.add_argument('--jobs', type=int, default=1, help='maximum simultaneous SANY processes')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    verify_jar(args.jar)
    corpus = json.loads(args.corpus.read_text(encoding='utf-8'))
    if not corpus['passed']:
        raise ValueError('compiler corpus must pass before syntax qualification')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    def check(item):
        index, case = item
        build = Path(case['build'])
        manifest = json.loads((build / 'manifest.json').read_text(encoding='utf-8'))
        module = build / (manifest['module'] + '.tla')
        result = run_sany(module, out / f'{index:03}', args.java, args.jar)
        print(f'{"PASS" if result["accepted"] else "FAIL"}: {case["sources"]}', flush=True)
        return dict(result, sources=case['sources'])

    selected = [(index, case) for index, case in enumerate(corpus['cases']) if case['outcome'] == 'accept']
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        records = list(pool.map(check, selected))
    passed = bool(records) and all(record['accepted'] for record in records)
    report = {'passed': passed, 'cases': records,
              'scope': 'Pinned SANY parsing and semantic analysis of accepted emitted modules; no behavioral or config-value equivalence claim'}
    (out / 'syntax.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
