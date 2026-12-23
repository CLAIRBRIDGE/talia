"""Shared input and report checks for the engine differential gates."""

import hashlib
import json
import subprocess


SIMPLE_MODEL = 'examples/public/drafts/simple.tal'
SIMPLE_UNFAIR = 'examples/public/drafts/simple-execution.tal'
SIMPLE_FAIR = 'examples/public/drafts/simple-fair.tal'
SIMPLE_SCENARIOS = ('two_workers', 'three_workers', 'five_workers')
SIMPLE_PROPERTIES = ('<structural>', 'completion_has_a_witness', 'consistent_progress',
                     'everyone_eventually_finishes')


def identity(job):
    return job['property'], job['scenario'], job['spec']


def verify_job_inventory(report, root, entry, model, expected, engines):
    """Check a complete, source-bound job inventory specified outside the report."""
    root = root.resolve()
    source_files = {}
    for source in report['sources']:
        path = (root / source['file']).resolve()
        if path in source_files:
            raise ValueError(f'{entry}: duplicate source record: {path}')
        recorded = source['text'].encode('utf-8')
        if path.read_bytes() != recorded:
            raise ValueError(f'{entry}: source bytes do not match: {path}')
        source_files[path] = hashlib.sha256(recorded).hexdigest()
    if set(source_files) != {(root / name).resolve() for name in (model, entry)}:
        raise ValueError(f'{entry}: did not load exactly its entry and model: {sorted(source_files)}')
    expected_rows = {(*key, engine): outcome for key, outcome in expected.items() for engine in engines}
    actual = {(*identity(job), job['engine']): job['expected'] for job in report['jobs']}
    if len(actual) != len(report['jobs']) or actual != expected_rows:
        raise ValueError(f'{entry}: scenario/job inventory or authored expectations differ; '
                         f'missing={sorted(expected_rows.keys() - actual.keys())}, '
                         f'extra={sorted(actual.keys() - expected_rows.keys())}')
    count = len(expected)
    if report['selection'] != {'scenario': [], 'property': [], 'selected': count, 'total': count}:
        raise ValueError(f'{entry}: must check the full scenario and property inventory')
    for job in report['jobs']:
        origin = entry if job['property'] == '<structural>' else model
        if (root / job['source']['file']).resolve() != (root / origin).resolve():
            raise ValueError(f"{entry}: obligation has the wrong source: {identity(job)}")
    return {str(path.relative_to(root)): digest for path, digest in source_files.items()}


def verify_simple(report, root, entry, engines):
    if entry not in (SIMPLE_UNFAIR, SIMPLE_FAIR):
        return
    spec = 'main' if entry == SIMPLE_UNFAIR else 'fair_main'
    expected = {
        (prop, scenario, spec):
        'Counterexample' if spec == 'main' and prop == 'everyone_eventually_finishes' else 'Holds'
        for prop in SIMPLE_PROPERTIES for scenario in SIMPLE_SCENARIOS
    }
    sources = verify_job_inventory(report, root, entry, SIMPLE_MODEL, expected, engines)
    for job in report['jobs']:
        if job['property'] != 'everyone_eventually_finishes':
            if job['actual'] == 'NotChecked':
                raise ValueError(f"Simple safety obligation was not checked: {identity(job)}")
        elif job['engine'] in ('native', 'tlc', 'symbolic'):
            if job['actual'] != job['expected']:
                raise ValueError(f"Simple liveness control did not meet its expectation: {identity(job)}")
            if job['actual'] == 'Counterexample' and not (job.get('trace') or {}).get('end'):
                raise ValueError(f"Simple liveness counterexample is missing its lasso: {identity(job)}")
    return sources


def run_check(root, command, directory, wall_timeout, env=None):
    directory.mkdir()
    exit_path = directory / 'exit'
    with (directory / 'stdout.json').open('wb') as stdout, (directory / 'stderr.log').open('wb') as stderr:
        with subprocess.Popen(command, cwd=root, stdout=stdout, stderr=stderr, env=env) as process:
            try:
                exit_code = process.wait(timeout=wall_timeout)
            except subprocess.TimeoutExpired:
                # Let Talia stop its solver subprocesses before killing the checker.
                process.terminate()
                try:
                    exit_code = process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    process.kill()
                    exit_code = process.wait()
                exit_path.write_text(f'outer timeout; checker exit {exit_code}\n', encoding='utf-8')
                raise RuntimeError(f'checker exceeded the outer deadline; see {directory}') from None
    exit_path.write_text(f'{exit_code}\n', encoding='utf-8')
    if exit_code not in (0, 1):
        raise RuntimeError(f'checker exited {exit_code}; see {directory}')
    report = json.loads((directory / 'stdout.json').read_text(encoding='utf-8'))
    if report.get('format') != 'talia-check-v1' or not report.get('jobs'):
        raise ValueError(f'checker produced no job results; see {directory}')
    return report, exit_code
