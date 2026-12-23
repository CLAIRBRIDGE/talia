#!/usr/bin/env python3
"""Run the release native/TLC differential corpus and retain a JSON report."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT
from scripts.conformance.differential_support import SIMPLE_FAIR, identity, run_check, verify_job_inventory, verify_simple
from scripts.build.native_tools import cargo_binary

MISSIONARIES = 'examples/public/ports/MissionariesAndCannibals'
MISSIONARIES_ENTRY = MISSIONARIES + '/scenarios.tal'
MISSIONARIES_JOBS = {
    ('<structural>', 'three_and_three', 'main'): 'Holds',
    ('type_ok', 'three_and_three', 'main'): 'Holds',
    ('solution', 'three_and_three', 'main'): 'Counterexample',
}


def verify_entry(report, root, entry, engines):
    if entry == MISSIONARIES_ENTRY:
        sources = verify_job_inventory(report, root, entry, MISSIONARIES + '/model.tal',
                                       MISSIONARIES_JOBS, engines)
        for job in report['jobs']:
            if job['actual'] != MISSIONARIES_JOBS[identity(job)]:
                raise ValueError(f"Missionaries {job['engine']} {identity(job)}: got {job['actual']}")
        return sources
    return verify_simple(report, root, entry, engines)


def contract_cases():
    return json.loads((ROOT / 'tests/fixtures/contracts/cases.json').read_text())


def port_entry_exclusion(models, max_port_seconds):
    if any(model.get('compare') is False for model in models):
        return 'port manifest disables TLC comparison'
    if any(model.get('stops_at_failure') and model.get('comparison_properties') for model in models):
        return 'port manifest requires property-scoped stop-at-failure comparison'
    if max_port_seconds is not None:
        slowest = max(
            ((model.get('original_tlc') or {}).get('seconds') or 0 for model in models),
            default=0,
        )
        if slowest > max_port_seconds:
            return f'original TLC baseline {slowest}s exceeds {max_port_seconds}s differential cap'
    return None


def discover_bundles(max_port_seconds=30.0):
    bundles = []
    skipped_ports = []

    compiler_cases = json.loads((ROOT / 'tests/compiler/cases.json').read_text())
    bundles.extend(
        ('corpus', tuple(case['sources']))
        for case in compiler_cases
        if case['outcome'] == 'accept'
    )

    bundles.extend(
        ('contract', (f"tests/fixtures/contracts/{case['source']}",))
        for case in contract_cases()
    )

    for source in [
        SIMPLE_FAIR,
        'examples/public/drafts/approvals.tal',
        'examples/public/drafts/handshake.tal',
    ]:
        bundles.append(('example', (source,)))
    for manifest in sorted((ROOT / 'examples').rglob('port.json')):
        port = json.loads(manifest.read_text())
        default_entry = port.get('entry', port['sources'][0])
        if default_entry not in port['sources']:
            raise ValueError(f'port entry is not listed in {manifest}: {default_entry}')
        # A manifest's support modules are imports, not additional CLI arguments.
        entries = {}
        for model in port.get('models', ()):
            entries.setdefault(model.get('entry') or default_entry, []).append(model)
        for source, models in (entries.items() if entries else ((default_entry, ()),)):
            entry = (manifest.parent / source).resolve()
            if not entry.is_relative_to(manifest.parent) or not entry.is_file():
                raise ValueError(f'invalid port entry in {manifest}: {source}')
            rel = entry.relative_to(ROOT).as_posix()
            reason = port_entry_exclusion(models, max_port_seconds)
            if reason is not None:
                skipped_ports.append({'source': rel, 'reason': reason})
                continue
            bundles.append(('example', (rel,)))

    unique = []
    positions = {}
    for scope, sources in bundles:
        if len(sources) != 1:
            raise ValueError(f'native differential requires one CLI entry: {sources}')
        if sources not in positions:
            positions[sources] = len(unique)
            unique.append((scope, sources))
        else:
            index = positions[sources]
            scopes = set(unique[index][0].split('+'))
            scopes.add(scope)
            unique[index] = ('+'.join(sorted(scopes)), sources)
    return unique, skipped_ports


def model_bundles(max_port_seconds=30.0):
    return discover_bundles(max_port_seconds)[0]


COMPLETE_OUTCOMES = {'Holds', 'Unreachable'}
VERDICTS = COMPLETE_OUTCOMES | {'Counterexample', 'Witness', 'Deadlock'}
TLC_REFUSALS = ('TLC cannot check this model', 'TLC cannot check this property')


def trace_length(job):
    """Length of a safety trace. Liveness lassos (with an `end`) are not
    unique, so two valid counterexamples may differ in length."""
    trace = job.get('trace')
    if trace is None:
        return None
    return 'lasso' if trace.get('end') else len(trace['steps'])


def tlc_integer_limit_failure(job):
    if job.get('actual') != 'ToolError':
        return False
    error = job.get('error') or ''
    if "TLC can't handle a number this big" in error or 'Overflow when computing' in error:
        return True
    literal = re.search(r'For input string: "(-?\d+)"', error)
    return literal is not None and not -(2**31) <= int(literal[1]) < 2**31


def incomplete_reason(job):
    if job['actual'] == 'Timeout':
        return 'timeout'
    if job.get('incomplete'):
        return 'incomplete exploration'
    if job['actual'] == 'ToolError' and (job.get('error') or '').startswith(
        'the run stopped at its memory limit:'
    ):
        return 'memory limit'
    return None


def state_count_exclusion(tlc, native):
    if tlc.get('reason') == 'tautology':
        return 'TLC did not explore a graph for the tautology'
    reference, candidate = (job.get('symmetry') or {} for job in (tlc, native))
    if candidate.get('annotated_quotient'):
        return 'native used an annotated symmetry quotient'
    if (reference.get('not_applied') == 'temporal property' and candidate.get('orbits') is not None
            and candidate['orbits'] == native.get('states')
            and reference.get('group_size') == candidate.get('group_size')
            and candidate.get('group_size', 0) > 1):
        return 'TLC counted full states for the temporal job; native counted symmetry orbits'
    return None


def contract_outcome(case, key):
    property_name, scenario, _ = key
    # Parity runs the jobs together; the base contract grades isolated jobs.
    return case.get('parity_outcomes', {}).get(property_name,
        case.get('jobs', {}).get(f'{property_name}@{scenario}', case['outcomes'].get(property_name)))


def classify_jobs(jobs, warnings=(), contracts=()):
    if not jobs or len(jobs) % 2:
        return ['combined report must contain an even, nonzero job count'], [], [], 0, [], []
    count = len(jobs) // 2
    tlc, native = jobs[:count], jobs[count:]
    differences = []
    tlc_cannot_check = []
    inconclusive = []
    comparable = 0
    negative_controls = []
    state_count_exclusions = []
    seen = set()
    outside_tlc_range = any(
        warning.get('kind') == 'outside_tlc_range' for warning in warnings
    )
    for index, (left, right) in enumerate(zip(tlc, native)):
        key = identity(left)
        if left['engine'] != 'tlc' or right['engine'] != 'native':
            differences.append(f'{key}: engine order is not tlc/native')
            continue
        if key != identity(right) or key in seen:
            differences.append(f'job {index}: identity differs or is duplicated')
            continue
        seen.add(key)
        if left.get('expected') != right.get('expected') or left.get('source') != right.get('source'):
            differences.append(f'{key}: expected outcome or property source differs')
            continue
        integer_limit = tlc_integer_limit_failure(left)
        refused = left['actual'] == 'ToolError' and (left.get('error') or '').startswith(TLC_REFUSALS)
        tlc_stop, native_stop = incomplete_reason(left), incomplete_reason(right)
        if tlc_stop or native_stop:
            inconclusive.append({'property': key[0], 'scenario': key[1], 'spec': key[2],
                                 'tlc': left['actual'], 'native': right['actual'],
                                 'tlc_stop': tlc_stop, 'native_stop': native_stop,
                                 'tlc_error': left.get('error'), 'native_error': right.get('error'),
                                 'tlc_incomplete': left.get('incomplete'), 'native_incomplete': right.get('incomplete')})
            continue
        control = next((case for case in contracts
                        if case.get('error') and contract_outcome(case, key) == 'Error'), None)
        if control:
            expected_native = control.get('native_outcomes', {}).get(key[0], 'Error')
            native_error = (
                "integer exceeds the native engine's 64-bit range"
                if control['name'] == 'integer_i64_overflow' else control['error']
            )
            tlc_ok = left['actual'] == 'ToolError' and control['error'] in (left.get('error') or '')
            native_ok = (
                right['actual'] == 'ToolError' and native_error in (right.get('error') or '')
                if expected_native == 'Error' else right['actual'] == expected_native
            )
            if not tlc_ok or not native_ok:
                differences.append(f"{key}: contract {control['name']} did not produce its diagnostic/verdict: "
                                   f"{left['actual']} {left.get('error')!r}, {right['actual']} {right.get('error')!r}")
                continue
            if integer_limit:
                tlc_cannot_check.append(f'{key[0]}@{key[1]}/{key[2]}')
            else:
                negative_controls.append({'name': control['name'], 'property': key[0], 'scenario': key[1],
                                          'spec': key[2], 'tlc_error': left['error'],
                                          'native': right['actual'], 'native_error': right.get('error')})
            continue
        if (refused or (integer_limit and outside_tlc_range)) and right['actual'] in VERDICTS:
            tlc_cannot_check.append(
                f"{left['property']}@{left['scenario']}/{left['spec']}"
            )
            continue
        if integer_limit and not outside_tlc_range:
            differences.append(
                f'{key}: TLC hit its integer limit without an outside_tlc_range native warning'
            )
            continue
        if not {left['actual'], right['actual']} <= VERDICTS:
            differences.append(f"{key}: unexpected non-verdict ({left['actual']}, {right['actual']}) "
                               f"{left.get('error')!r}, {right.get('error')!r}")
            continue
        comparable += 1
        fields = ['actual']
        # TLC stops at the first witness or violation, so its count there
        # depends on search order; only complete explorations are comparable.
        if left['actual'] == right['actual'] and left['actual'] in COMPLETE_OUTCOMES:
            reason = state_count_exclusion(left, right)
            if reason:
                state_count_exclusions.append({
                    'property': key[0], 'scenario': key[1], 'spec': key[2],
                    'tlc': left.get('states'), 'native': right.get('states'), 'reason': reason,
                })
            else:
                fields.append('states')
        for field in fields:
            if left.get(field) != right.get(field) or left.get(field) is None:
                differences.append(
                    f'{key}: {field} differs or is missing ({left.get(field)!r}, {right.get(field)!r})'
                )
        left_length, right_length = trace_length(left), trace_length(right)
        if (left['actual'] == right['actual'] and left['actual'] in {'Counterexample', 'Witness'}
                and (left_length in (None, 0) or right_length in (None, 0))):
            differences.append(f'{key}: counterexample or witness is missing its trace')
        elif left_length != right_length:
            differences.append(
                f'{key}: trace length differs ({left_length!r} != {right_length!r})'
            )
    return differences, tlc_cannot_check, inconclusive, comparable, negative_controls, state_count_exclusions


def compare_jobs(jobs, warnings=()):
    return classify_jobs(jobs, warnings)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--timeout', type=int, default=60)
    parser.add_argument('--native-only', action='store_true', help='exercise corpus discovery and native execution without TLC')
    parser.add_argument('--no-build', action='store_true', help='use the existing release binary')
    parser.add_argument('--entry', action='append', help='select a registered entry; repeat to select several')
    parser.add_argument('--exclude-entry', action='append', default=[], help='omit an already validated entry')
    parser.add_argument('--memory-limit', type=int, help='total checker memory in MiB')
    parser.add_argument('--workers', type=int, help='native and TLC worker count')
    parser.add_argument('--jobs', type=int, default=min(12, max(4, (os.cpu_count() or 1) // 2)),
                        help='parallel bundle checks to run concurrently')
    parser.add_argument('--max-port-seconds', type=float, default=30.0,
                        help='skip port entries whose original TLC baseline exceeds this cap (0 disables)')
    args = parser.parse_args()
    if any(value is not None and value < 1 for value in (args.timeout, args.memory_limit, args.workers, args.jobs)):
        parser.error('timeout, memory-limit, workers and jobs must be positive')
    if args.max_port_seconds < 0:
        parser.error('max-port-seconds must be non-negative')
    max_port_seconds = None if args.max_port_seconds == 0 else args.max_port_seconds
    inventory, skipped_ports = discover_bundles(max_port_seconds)
    if unknown := (set(args.entry or ()) | set(args.exclude_entry)) - {sources[0] for _, sources in inventory}:
        parser.error(f'unknown entries: {sorted(unknown)}')
    selected = [(scope, sources) for scope, sources in inventory
                if (not args.entry or sources[0] in args.entry) and sources[0] not in args.exclude_entry]
    if not selected:
        parser.error('no registered entries selected')

    args.out.mkdir(parents=True, exist_ok=False)
    if not args.no_build:
        subprocess.run(['cargo', 'build', '--release', '--locked', '--offline'], cwd=ROOT, check=True)
    binary = cargo_binary(ROOT, 'talia', 'release')
    if not binary.is_file():
        raise SystemExit(f'release binary not found: {binary}')

    engine = 'native' if args.native_only else 'parity'
    contracts = {}
    for case in contract_cases():
        contracts.setdefault(f"tests/fixtures/contracts/{case['source']}", []).append(case)
    output = {
        'format': 1,
        'started_at': datetime.now(timezone.utc).isoformat(),
        'engine': engine,
        'passed': False,
        'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
        'registered_entries': len(inventory),
        'selected_entries': len(selected),
        'skipped_port_entries_count': len(skipped_ports),
        'skipped_port_entries': skipped_ports,
        'bundles': [],
        'tlc_cannot_check_count': 0,
        'tlc_cannot_check': [],
        'inconclusive_count': 0,
        'comparable_count': 0,
        'negative_control_count': 0,
    }

    def run_bundle(item):
        index, (scope, sources) = item
        command = [str(binary), 'check', sources[0], '--engine', engine,
                   '--json', '--timeout', str(args.timeout)]
        if engine == 'parity':
            command.append('--no-assumption-check')
        if args.memory_limit is not None:
            command.extend(('--memory-limit', str(args.memory_limit)))
        if args.workers is not None:
            command.extend(('--workers', str(args.workers)))
        directory = args.out / f'{index:03}'
        entry = {'scope': scope, 'sources': list(sources), 'command': command, 'log_dir': str(directory)}
        started = time.monotonic()
        try:
            report, exit_code = run_check(ROOT, command, directory, max(120, args.timeout * 30))
            bindings = verify_entry(report, ROOT, sources[0], ('native',) if args.native_only else ('tlc', 'native'))
            if args.native_only:
                differences, tlc_cannot_check, inconclusive, comparable, negative_controls, stats = [], [], [], 0, [], []
            else:
                differences, tlc_cannot_check, inconclusive, comparable, negative_controls, stats = classify_jobs(
                    report['jobs'], report.get('warnings', []), contracts.get(sources[0], ())
                )
            if args.native_only:
                if any(job['engine'] != 'native' for job in report['jobs']):
                    differences.append('native-only report contains a non-native job')
                if any(job['actual'] not in VERDICTS | {'ToolError'} for job in report['jobs']):
                    differences.append('native-only report contains an incomplete or unselected job')
            entry.update(seconds=round(time.monotonic() - started, 3), jobs=len(report['jobs']),
                         exit=exit_code, differences=differences, tlc_cannot_check=tlc_cannot_check,
                         inconclusive=inconclusive, comparable=comparable, negative_controls=negative_controls,
                         state_count_exclusions=stats)
            if bindings:
                entry['source_sha256'] = bindings
            return index, scope, sources, entry, tlc_cannot_check, inconclusive, comparable, negative_controls
        except (OSError, RuntimeError, ValueError, KeyError) as error:
            entry.update(error=str(error), differences=['execution or input verification failed'])
            return index, scope, sources, entry, [], [], 0, []

    indexed = list(enumerate(selected))
    scheduled = sorted(indexed, key=lambda item: (0 if 'example' in item[1][0] else 1, item[0]))
    completed = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for result in pool.map(run_bundle, scheduled):
            index, scope, sources, entry, tlc_cannot_check, inconclusive, comparable, negative_controls = result
            completed[index] = result
            print(f"{scope}: {' + '.join(sources)}", flush=True)
            if entry['differences']:
                print('\n'.join(entry['differences']), file=sys.stderr)
    for index in range(len(indexed)):
        _, scope, sources, entry, tlc_cannot_check, inconclusive, comparable, negative_controls = completed[index]
        output['inconclusive_count'] += len(inconclusive)
        output['comparable_count'] += comparable
        output['negative_control_count'] += len(negative_controls)
        if tlc_cannot_check:
            name = ' + '.join(sources)
            output['tlc_cannot_check'].append({
                'name': name,
                'jobs': tlc_cannot_check,
            })
            output['tlc_cannot_check_count'] += len(tlc_cannot_check)
            print(f'TLC cannot check: {name}', flush=True)
        output['bundles'].append(entry)

    output['passed'] = bool(args.native_only or output['comparable_count'] or output['negative_control_count']) and not (
        output['inconclusive_count'] or any(entry['differences'] for entry in output['bundles'])
    )
    output['finished_at'] = datetime.now(timezone.utc).isoformat()
    (args.out / 'results.json').write_text(json.dumps(output, indent=2) + '\n')
    cannot_check = output['tlc_cannot_check']
    names = ', '.join(entry['name'] for entry in cannot_check)
    suffix = (
        f"; TLC cannot check {output['tlc_cannot_check_count']} job(s): {names}"
        if cannot_check else ''
    )
    print(f"{'PASS' if output['passed'] else 'FAIL'}: {len(output['bundles'])} selected entries; "
          f"{output['comparable_count']} comparable, {output['negative_control_count']} semantic error controls, "
          f"{output['inconclusive_count']} inconclusive{suffix}")
    return 0 if output['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
