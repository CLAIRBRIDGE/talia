#!/usr/bin/env python3
"""Exercise compiler contracts through real TLC safety checks."""

import argparse
import json
from pathlib import Path
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import MESSAGE, ROOT, java_default, run_build
from scripts.build.compiler_driver import prepare, compile_sources


FIXTURES = ROOT / 'tests/fixtures/contracts'


def grade_jobs(case, jobs):
    outcomes = case['outcomes']
    overrides = case.get('jobs', {})
    expected_retries = set(case.get('tautology_jobs', []))
    checks = {}
    seen = set()
    for job in jobs:
        key = f"{job['property']}@{job['scenario']}"
        if key in checks:
            raise ValueError(f"duplicate isolated job in {case['name']}: {key}")
        expected = overrides.get(key, outcomes.get(job['property']))
        seen.add(job['property'])
        result = job.get('tautology_retry', job)
        diagnostic, found = None, None
        if expected == 'Error':
            diagnostic = case.get('error')
            found = False
            exit_code = result.get('returncode')
            if (diagnostic and result.get('directory') and not result.get('timeout')
                    and exit_code is not None and exit_code >= 0):
                log = (Path(result['directory']) / 'tlc.log').read_text(encoding='utf-8')
                messages = MESSAGE.findall(log)
                found = (any(code == '2186' for code, _, _ in messages)
                         and any(severity == '1' and diagnostic in body
                                 for _, severity, body in messages))
        retried = 'tautology_retry' in job
        matches = (job['actual'] == expected and found is not False
                   and (key not in expected_retries or retried))
        checks[key] = {
            'name': job['name'], 'kind': job['kind'], 'expected': expected, 'actual': job['actual'],
            'returncode': job.get('returncode'), 'tautology_retry': job.get('tautology_retry'),
            'diagnostic': diagnostic, 'diagnostic_present': found, 'passed': matches,
        }
    return checks, (seen == set(outcomes) and (set(overrides) | expected_retries) <= checks.keys()
                    and all(job['passed'] for job in checks.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    parser.add_argument('--case', action='append', help='run only named cases; repeat to select several')
    args = parser.parse_args()
    cases = json.loads((FIXTURES / 'cases.json').read_text(encoding='utf-8'))
    if args.case:
        unknown = set(args.case) - {case['name'] for case in cases}
        if unknown:
            parser.error(f'unknown cases: {sorted(unknown)}')
        cases = [case for case in cases if case['name'] in args.case]
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    prepare()
    records = []
    for case in cases:
        name = case['name']
        source = FIXTURES / case['source']
        build = out / (name + '-build')
        compile_sources([source], build)
        search = case.get('search', 'dfid')
        report = run_build(build, out / (name + '-checks'), args.java, args.jar, search=search)
        checks, passed = grade_jobs(case, report['jobs'])
        records.append({
            'name': name, 'compiler': 'rust-pest', 'search': search,
            'expected_actual_outcomes': case['outcomes'], 'expected_jobs': case.get('jobs', {}),
            'actual_jobs': {key: job['actual'] for key, job in checks.items()},
            'job_checks': checks, 'passed_contract': passed,
        })
        print(f'Contract {name}: {"PASS" if passed else "FAIL"}', flush=True)
    (out / 'contracts.json').write_text(json.dumps(records, indent=2) + '\n', encoding='utf-8')
    return 0 if all(record['passed_contract'] for record in records) else 1


if __name__ == '__main__':
    raise SystemExit(main())
