#!/usr/bin/env python3
"""Compare bounded Z3 and Apalache verdicts on supported corpus obligations."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT
from scripts.conformance.differential_support import SIMPLE_UNFAIR, identity, run_check, verify_simple
from scripts.build.native_tools import cargo_binary


BUNDLES = [
    ('jugs', ('examples/public/drafts/jugs-execution.tal',)),
    ('simple', (SIMPLE_UNFAIR,)),
    ('contract-range', ('tests/fixtures/contracts/range_holds.tal',)),
    ('contract-branch', ('tests/fixtures/contracts/branch_guard.tal',)),
    ('contract-choice', ('tests/fixtures/contracts/choice_updates.tal',)),
    ('contract-unbounded-int', ('tests/fixtures/contracts/integer_big_literal.tal',)),
    ('records-tuples-holds',
     ('tests/fixtures/symbolic/records-tuples-holds.tal',)),
    ('records-tuples-counterexample',
     ('tests/fixtures/symbolic/records-tuples-counterexample.tal',)),
    ('records-tuples-witness',
     ('tests/fixtures/symbolic/records-tuples-witness.tal',)),
    ('collections-holds',
     ('tests/fixtures/symbolic/collections-holds.tal',)),
    ('collections-counterexample',
     ('tests/fixtures/symbolic/collections-counterexample.tal',)),
    ('collections-witness',
     ('tests/fixtures/symbolic/collections-witness.tal',)),
]


TEMPORAL_UNSUPPORTED = 'temporal properties are not checked by the Apalache engine'
STEP_UNSUPPORTED = 'step invariants are not checked by the Apalache engine'
VERDICTS = {'Holds', 'BoundedHolds', 'Unreachable', 'BoundedUnreachable',
            'Counterexample', 'Witness', 'Deadlock'}
BOUNDED_EXPECTATIONS = {'BoundedHolds': 'Holds', 'BoundedUnreachable': 'Unreachable'}


def compare(jobs, bound=None):
    """Return disagreements, unresolved pairs, capability exclusions, and comparable count."""
    differences = []
    inconclusive = []
    unsupported = []
    definite = 0
    if not jobs or len(jobs) % 2:
        return ['combined report must contain an even, nonzero job count'], [], [], 0
    count = len(jobs) // 2
    seen = set()
    for left, right in zip(jobs[:count], jobs[count:]):
        key = identity(left)
        pair = {'property': key[0], 'scenario': key[1], 'spec': key[2],
                'symbolic': left['actual'], 'apalache': right['actual']}
        if left['engine'] != 'symbolic' or right['engine'] != 'apalache':
            differences.append(f'{key}: engine order is not symbolic/apalache')
        elif key != identity(right) or key in seen:
            differences.append(f'{key}: job identity differs or is duplicated')
        elif bound is not None and (left.get('bound') != bound or right.get('bound') != bound):
            differences.append(f'{key}: engine bounds do not both equal {bound}')
        elif left.get('expected') != right.get('expected') or left.get('source') != right.get('source'):
            differences.append(f'{key}: expected outcome or property source differs')
        else:
            seen.add(key)
            for job in (left, right):
                actual = job['actual']
                if actual in VERDICTS and 'expected' in job and job['expected'] not in (
                    actual, BOUNDED_EXPECTATIONS.get(actual),
                ):
                    differences.append(f"{key}: {job['engine']} expected {job['expected']}, got {actual}")
            if any(job['actual'] == 'ToolError' for job in (left, right)):
                differences.append(f'{key}: engine error: {left.get("error")!r}, {right.get("error")!r}')
            elif any(job.get('reason') == 'not selected' for job in (left, right)):
                differences.append(f'{key}: an obligation was not selected')
            elif 'Timeout' in (left['actual'], right['actual']):
                inconclusive.append(dict(pair, reason='timeout', symbolic_error=left.get('error'),
                                         apalache_error=right.get('error')))
            elif right['actual'] == 'NotChecked' and left['actual'] in VERDICTS and (
                (right.get('error') == TEMPORAL_UNSUPPORTED and not right.get('step')
                 and right.get('kind') in (None, 'temporal', 'refinement_fairness'))
                or (right.get('error') == STEP_UNSUPPORTED and right.get('step') is True)
            ):
                unsupported.append(dict(pair, reason=right['error']))
            elif not {left['actual'], right['actual']} <= VERDICTS:
                differences.append(f"{key}: unexpected non-verdict ({left['actual']}, {right['actual']})")
            else:
                definite += 1
                if left['actual'] != right['actual']:
                    differences.append(f"{key}: outcome differs ({left['actual']} != {right['actual']})")
                elif left['actual'] in {'Counterexample', 'Witness'}:
                    steps = [(job.get('trace') or {}).get('steps') for job in (left, right)]
                    if not all(steps):
                        differences.append(f'{key}: counterexample or witness is missing its trace')
                    elif len(steps[0]) != len(steps[1]):
                        differences.append(f'{key}: shortest trace length differs ({len(steps[0])} != {len(steps[1])})')
    if not differences and definite == 0:
        differences.append('no definite symbolic/Apalache comparison')
    return differences, inconclusive, unsupported, definite


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=120)
    parser.add_argument('--no-build', action='store_true')
    parser.add_argument('--bundle', action='append', help='select a registered bundle; repeat to select several')
    parser.add_argument('--memory-limit', type=int, default=4096, help='total checker memory in MiB')
    parser.add_argument('--simple-memory-limit', type=int, default=8192, help='Simple total checker memory in MiB')
    parser.add_argument('--simple-timeout', type=int, help='per-engine deadline for Simple in seconds')
    parser.add_argument('--simple-apalache-encoding', choices=('oopsla19', 'arrays', 'funArrays'),
                        default='oopsla19', help='Apalache SMT encoding for Simple')
    parser.add_argument('--simple-apalache-threads', type=int, default=1,
                        help='in-process Apalache Z3 threads for Simple; reserve these CPUs before raising')
    parser.add_argument('--jobs', type=int, default=min(6, max(2, (os.cpu_count() or 1) // 4)),
                        help='parallel bundle checks to run concurrently')
    args = parser.parse_args()
    if (args.timeout < 1 or (args.simple_timeout is not None and args.simple_timeout < 1)
            or min(args.memory_limit, args.simple_memory_limit) < 4096):
        parser.error('timeouts must be positive and memory limits at least 4096 MiB')
    if args.simple_apalache_threads < 1 or args.jobs < 1:
        parser.error('--simple-apalache-threads and --jobs must be positive')
    if args.bundle and (unknown := set(args.bundle) - {name for name, _ in BUNDLES}):
        parser.error(f'unknown bundles: {sorted(unknown)}')
    args.out.mkdir(parents=True, exist_ok=False)
    if not args.no_build:
        subprocess.run(['cargo', 'build', '--release', '--locked', '--offline'], cwd=ROOT, check=True)
    binary = cargo_binary(ROOT, 'talia', 'release')
    if not binary.is_file():
        raise SystemExit(f'release binary not found: {binary}')
    output = {
        'format': 1,
        'started_at': datetime.now(timezone.utc).isoformat(),
        'engine': 'parity-symbolic',
        'bound': 10,
        'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
        'passed': False,
        'inconclusive_count': 0,
        'unsupported_count': 0,
        'comparable_count': 0,
        'bundles': [],
    }
    selected = [(name, source) for name, (source,) in BUNDLES if not args.bundle or name in args.bundle]

    def run_bundle(item):
        name, source = item
        simple = name == 'simple'
        memory = args.simple_memory_limit if simple else args.memory_limit
        timeout = (args.simple_timeout if simple else None) or args.timeout
        encoding = args.simple_apalache_encoding if simple else 'oopsla19'
        threads = args.simple_apalache_threads if simple else 1
        command = [str(binary), 'check', source, '--engine', 'parity-symbolic',
                   '--length', str(output['bound']), '--timeout', str(timeout),
                   '--memory-limit', str(memory), '--json']
        directory = args.out / name
        entry = {'name': name, 'sources': [source], 'command': command, 'log_dir': str(directory),
                 'apalache_encoding': encoding, 'apalache_smt_threads': threads}
        print(f'{name}: {source}', flush=True)
        started = time.monotonic()
        env = dict(os.environ, SMT_ENCODING=encoding)
        if threads != 1:
            config = (args.out / f'{name}-apalache.json').resolve()
            config.write_text(json.dumps({'checker': {'tuning': {'z3.smt.threads': str(threads)}}}) + '\n')
            env['CONFIG_FILE'] = str(config)
        try:
            report, exit_code = run_check(ROOT, command, directory, max(120, timeout * 30), env=env)
            differences, inconclusive, unsupported, definite = compare(report['jobs'], output['bound'])
            entry.update(seconds=round(time.monotonic() - started, 3), jobs=len(report['jobs']),
                         exit=exit_code, definite=definite, inconclusive_count=len(inconclusive),
                         inconclusive=inconclusive, unsupported=unsupported, differences=differences)
            bindings = verify_simple(report, ROOT, source, ('symbolic', 'apalache'))
            if bindings:
                entry['source_sha256'] = bindings
            for job in inconclusive:
                print(f"  inconclusive (timeout): {job['property']} "
                      f"[{job['scenario']}/{job['spec']}]", flush=True)
        except (OSError, RuntimeError, ValueError, KeyError) as error:
            entry.update(error=str(error), differences=['execution or input verification failed'])
        if entry['differences']:
            print('\n'.join(entry['differences']), file=sys.stderr)
        return entry

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for entry in pool.map(run_bundle, selected):
            output['inconclusive_count'] += entry.get('inconclusive_count', 0)
            output['unsupported_count'] += len(entry.get('unsupported', ()))
            output['comparable_count'] += entry.get('definite', 0)
            output['bundles'].append(entry)
            (args.out / 'results.json').write_text(json.dumps(output, indent=2) + '\n')
    output['passed'] = not output['inconclusive_count'] and not any(
        entry['differences'] for entry in output['bundles'])
    output['finished_at'] = datetime.now(timezone.utc).isoformat()
    (args.out / 'results.json').write_text(json.dumps(output, indent=2) + '\n')
    print(f"{'PASS' if output['passed'] else 'FAIL'}: {len(output['bundles'])} bounded bundles; "
          f"{output['comparable_count']} comparable, {output['unsupported_count']} unsupported, "
          f"{output['inconclusive_count']} inconclusive")
    return 0 if output['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
