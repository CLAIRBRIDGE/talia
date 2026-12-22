#!/usr/bin/env python3
"""Check native CLI acceptance and diagnostics against the readable corpus manifest."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.compiler_driver import ROOT, command, prepare


def corpus_cases(root):
    contracts = root / 'tests/fixtures/contracts'
    compiler = root / 'tests/compiler'
    cases = json.loads((compiler / 'cases.json').read_text(encoding='utf-8'))
    covered = {source for case in cases for source in case['sources']}
    runtime = json.loads((contracts / 'cases.json').read_text(encoding='utf-8'))
    compile_only = (compiler / 'contract-compile-cases.txt').read_text(encoding='utf-8').splitlines()
    for name in sorted({case['source'] for case in runtime} | set(compile_only)):
        source = (contracts / name).relative_to(root).as_posix()
        if not (root / source).is_file():
            raise ValueError(f'unknown contract fixture in corpus inventory: {source}')
        if source not in covered:
            cases.append({'sources': [source], 'outcome': 'accept'})
            covered.add(source)
    required = {path.relative_to(root).as_posix() for directory in (compiler / 'fixtures', contracts)
                for path in directory.rglob('*.tal')}
    if missing := required - covered:
        raise ValueError(f'fixtures missing CLI corpus expectations: {sorted(missing)}')
    for case in cases:
        if len(case['sources']) != 1:
            raise ValueError(f'compiler corpus requires one entry file: {case["sources"]}')
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--case', action='append', help='run only this entry path; repeat to select several')
    args = parser.parse_args()
    cases = corpus_cases(ROOT)
    if args.case:
        paths = {case['sources'][0] for case in cases}
        if unknown := set(args.case) - paths:
            parser.error(f'unknown corpus entry: {sorted(unknown)}')
        cases = [case for case in cases if case['sources'][0] in args.case]
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    prepare()
    results = []
    for index, case in enumerate(cases):
        build = out / f'{index:03}-build'
        result = subprocess.run([*command(), 'compile', *(str(ROOT / source) for source in case['sources']),
                                 '--out', str(build)], capture_output=True, text=True, timeout=30, encoding='utf-8')
        if case['outcome'] == 'accept':
            passed = result.returncode == 0 and (build / 'manifest.json').is_file()
        elif case['outcome'] == 'reject':
            passed = result.returncode == 2 and case['diagnostic'] in result.stderr and not build.exists()
        else:
            raise ValueError(f'unknown corpus outcome: {case["outcome"]}')
        results.append(dict(case, build=str(build), returncode=result.returncode, stderr=result.stderr, passed=passed))
    report = {'compiler': 'rust-pest', 'passed': all(case['passed'] for case in results), 'cases': results,
              'scope': 'CLI acceptance, diagnostic obligations and no output on rejection; behavioral equivalence is checked separately through TLC.'}
    (out / 'corpus.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Compiler corpus: {sum(case["passed"] for case in results)}/{len(results)} passed')
    for case in results:
        if not case['passed']:
            print(case['sources'], case['stderr'])
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
