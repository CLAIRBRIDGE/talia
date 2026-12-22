#!/usr/bin/env python3
"""Compare explicit backend interfaces and syntax; behavioral suites remain separate."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.compiler_driver import ROOT, command, prepare
from scripts.conformance.check_compiled import java_default, verify_jar
from scripts.conformance.validate_emitted_syntax import run_sany


def legacy_domain_failure(result, output):
    """The known ordering bug must fail for its diagnostic, never a timeout."""
    return (result['returncode'] == 0 and not result['accepted']
            and 'Semantic processing of module Model\n' in output
            and '*** Errors: 1\n' in output
            and "Unknown operator: `def_workers'." in output)


def legacy_ordering_failure(result, output):
    """Recognize only the frozen emitter's completed definition-order failure."""
    if result['returncode'] != 0 or result['accepted']:
        return False
    match = re.search(
        r'Semantic errors:\s*\*\*\* Errors: (\d+)\s*(.*)', output, re.DOTALL)
    if match is None:
        return False
    expected = int(match.group(1))
    diagnostics = match.group(2)
    unknown = re.findall(r"Unknown operator: `((?:def_|local_generated_)\w+)'\.", diagnostics)
    other_errors = [
        line for line in diagnostics.splitlines()
        if line.startswith('*** ') and 'line ' not in line
    ]
    return len(unknown) == expected and not other_errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    args = parser.parse_args()
    verify_jar(args.jar)
    prepare()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    cases = json.loads((ROOT / 'tests/compiler/cases.json').read_text(encoding='utf-8'))
    records = []
    for index, case in enumerate(cases):
        if len(case['sources']) != 1:
            raise ValueError(f'backend parity requires one entry file: {case["sources"]}')
        results = {}
        for backend in ['legacy', 'structured']:
            build = out / f'{index:03}-{backend}'
            argv = [*command(), 'compile', *(str(ROOT / source) for source in case['sources']),
                    '--backend', backend, '--out', str(build)]
            result = subprocess.run(argv, capture_output=True, text=True, encoding='utf-8', timeout=30)
            expected = 0 if case['outcome'] == 'accept' else 2
            passed = result.returncode == expected
            if expected == 2:
                passed &= bool(result.stderr.strip()) and not build.exists()
            record = {
                'command': argv,
                'returncode': result.returncode,
                'stderr': result.stderr,
                'passed': passed,
                'artifact_exists': build.exists(),
                'expected_diagnostic': (
                    case.get('diagnostic') in result.stderr
                    if case['outcome'] == 'reject' else None),
            }
            if expected == 0 and passed:
                record['syntax'] = run_sany(build / 'Model.tla', out / f'{index:03}-{backend}-sany', args.java, args.jar)
            results[backend] = record
        # The legacy backend is frozen; newer features must be rejected by name.
        legacy_unsupported = (results['legacy']['returncode'] == 2
                              and not results['legacy']['artifact_exists']
                              and 'unsupported in legacy backend' in results['legacy']['stderr'])
        legacy_parser_unsupported = (
            case['outcome'] == 'accept'
            and results['structured']['returncode'] == 0
            and results['legacy']['returncode'] == 2
            and not results['legacy']['artifact_exists']
            and 'expected a named helper or lambda callback' in results['legacy']['stderr'])
        if legacy_unsupported or legacy_parser_unsupported:
            results['legacy']['passed'] = True
        passed = all(r['passed'] for r in results.values())
        passed &= not (case.get('legacy_must_reject') and legacy_unsupported)
        comparison = None
        if case['outcome'] == 'reject' and passed:
            if legacy_unsupported:
                structured_diagnostic = results['structured']['expected_diagnostic']
                passed &= structured_diagnostic
                comparison = {
                    'legacy_diagnostic_skipped': 'unsupported in legacy backend',
                    'structured_corpus_diagnostic_present': structured_diagnostic,
                }
            else:
                diagnostics_equal = results['legacy']['stderr'] == results['structured']['stderr']
                expected_diagnostic = all(result['expected_diagnostic'] for result in results.values())
                passed &= diagnostics_equal and expected_diagnostic
                comparison = {
                    'diagnostics_byte_identical': diagnostics_equal,
                    'corpus_diagnostic_present': expected_diagnostic,
                }
        if (case['outcome'] == 'accept' and passed
                and not legacy_unsupported and not legacy_parser_unsupported):
            old = json.loads((out / f'{index:03}-legacy/manifest.json').read_text(encoding='utf-8'))
            new = json.loads((out / f'{index:03}-structured/manifest.json').read_text(encoding='utf-8'))
            interface_equal = all(old[key] == new[key] for key in ['format', 'module', 'jobs', 'declarations'])
            origins = lambda m: {entry['name']: entry['source'] for entry in m['source_map']}
            origins_equal = origins(old) == origins(new)
            configs_equal = {p.name: p.read_bytes() for p in (out / f'{index:03}-legacy').glob('*.cfg')} == {
                p.name: p.read_bytes() for p in (out / f'{index:03}-structured').glob('*.cfg')}
            syntax_ok = results['structured']['syntax']['accepted']
            # The old definition ordering missed the domain dependency of |->.
            # Preserve this explicit old failure rather than silently skip it.
            forward_fix = case['sources'] == ['tests/compiler/fixtures/valid/forward-uniform-domain.tal']
            legacy_syntax = results['legacy']['syntax']['accepted']
            ordering_failure = None
            if forward_fix:
                log = (out / f'{index:03}-legacy-sany/sany.log').read_text(encoding='utf-8')
                ordering_failure = legacy_domain_failure(results['legacy']['syntax'], log)
            elif not legacy_syntax:
                log = (out / f'{index:03}-legacy-sany/sany.log').read_text(encoding='utf-8')
                ordering_failure = legacy_ordering_failure(results['legacy']['syntax'], log)
            legacy_ok = legacy_syntax or ordering_failure is True
            passed &= interface_equal and origins_equal and configs_equal and syntax_ok and legacy_ok
            comparison = {'job_and_symbol_interface_equal': interface_equal, 'source_origins_equal': origins_equal,
                          'configs_byte_identical': configs_equal, 'new_syntax_accepted': syntax_ok,
                          'legacy_forward_domain_fix': forward_fix,
                          'legacy_syntax_accepted': legacy_syntax,
                          'legacy_sany_ordering_limitation': ordering_failure}
        status = ('failed' if not passed
                  else 'legacy_emitter_limit' if legacy_unsupported
                  else 'legacy_parser_limit' if legacy_parser_unsupported
                  else 'legacy_sany_ordering_limit' if (comparison or {}).get('legacy_sany_ordering_limitation')
                  else 'compared')
        records.append({'sources': case['sources'], 'passed': passed, 'status': status,
                        'backends': results, 'comparison': comparison,
                         'legacy_unsupported': legacy_unsupported,
                         'legacy_parser_unsupported': legacy_parser_unsupported})
        print(f'{index:03}: {status} {case["sources"]}', flush=True)
    parser_skips = sum(record.get('legacy_parser_unsupported', False) for record in records)
    sany_skips = sum(
        (record.get('comparison') or {}).get('legacy_sany_ordering_limitation') is True
        for record in records)
    report = {'passed': all(r['passed'] for r in records), 'cases': records,
              'compiler_binary_sha256': hashlib.sha256(Path(command()[0]).read_bytes()).hexdigest(),
              'summary': {
                  'records': len(records),
                  'compared_records': len(records),
                  'fully_compared_records': sum(r['status'] == 'compared' for r in records),
                  'legacy_emitter_steps_limited': sum(r['status'] == 'legacy_emitter_limit' for r in records),
                  'legacy_parser_steps_skipped': parser_skips,
                  'legacy_sany_steps_skipped': sany_skips,
              },
              'scope': ('Single-entry legacy/structured CLI acceptance, identical rejection diagnostics, '
                        'checking interfaces and structured SANY. Exact '
                        'legacy parser limitations and exact legacy definition-order SANY failures are '
                        'reported as skips; formatting may differ; independent behavioral suites are '
                        'required separately')}
    (out / 'parity.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
