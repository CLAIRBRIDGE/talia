#!/usr/bin/env python3
"""Compare a concrete public two-phase handshake and its lost-guard control."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, classify, java_default, run_build, run_tlc, verify_jar
from scripts.build.compiler_driver import prepare, compile_sources
from scripts.tlc.tlc_graph import compare, generated_fields, read_graph
from scripts.conformance.verify_public_sources import verify as verify_sources


def decode(text, fields=('p', 'c', 'x')):
    values = {}
    for line in text.splitlines():
        match = re.fullmatch(r'/\\ (\w+) = (TRUE|FALSE|-?\d+)', line)
        if not match or match[1] in values:
            raise ValueError(f'unsupported handshake state field: {line}')
        values[match[1]] = match[2]
    if set(values) != set(fields):
        raise ValueError(f'unexpected handshake state: {values}')
    p, c, x = (values[name] for name in fields)
    if p not in ('0', '1') or c not in ('0', '1') or x not in ('TRUE', 'FALSE'):
        raise ValueError('handshake value has the wrong type or domain')
    return int(p), int(c), x == 'TRUE'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    args = parser.parse_args()
    verify_jar(args.jar)
    provenance = verify_sources()
    prepare()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    reference = ROOT / 'examples/public/reference'
    records, inputs, graphs = [], [], []
    for name, module, source, execution in [
        ('normal', 'Handshake', ROOT / 'examples/public/drafts/handshake.tal', ROOT / 'examples/public/drafts/handshake-execution.tal'),
        ('lost_guard', 'HandshakeFault', ROOT / 'tests/fixtures/integration/handshake-unguarded.tal', ROOT / 'tests/fixtures/integration/handshake-unguarded-execution.tal'),
    ]:
        inputs += [source, execution, reference / (module + '.tla')]
        expected = {'<structural>': 'Holds', 'bits': 'Holds', 'consumer_ran': 'Witness',
                    'payload_matches_phase': 'Holds' if name == 'normal' else 'Counterexample',
                    'eventually_consumer': 'Counterexample'}
        build = compile_sources([execution], out / (name + '-build'))
        report = run_build(build, out / (name + '-checks'), args.java, args.jar)
        actual = {job['property']: job['actual'] for job in report['jobs']}
        if actual != expected or not all(job['matched'] for job in report['jobs']):
            raise ValueError(f'{name} outcomes differ: {actual}')
        configurations = {
            'graph': 'INVARIANT Inv\n',
            'payload': 'INVARIANTS Inv PayloadMatchesPhase\n',
            'witness': 'INVARIANTS Inv NotConsumer\n',
            'temporal': 'INVARIANT Inv\nPROPERTY EventuallyConsumer\n',
        }
        # Negating the goal in a separate wrapper obtains a witness from TLC.
        wrapper = out / (module + 'Check.tla')
        wrapper.write_text(f'---- MODULE {module}Check ----\nEXTENDS {module}\nNotConsumer == ~ConsumerRan\n====\n', encoding='utf-8')
        # SANY resolves an imported module beside the wrapper.
        (out / (module + '.tla')).write_bytes((reference / (module + '.tla')).read_bytes())
        for check, clause in configurations.items():
            cfg = out / (name + '-' + check + '.cfg')
            cfg.write_text('SPECIFICATION Spec\n' + clause, encoding='utf-8')
            result = run_tlc(wrapper, cfg, out / (name + '-reference-' + check), args.java, args.jar, graph=check == 'graph')
            kind, outcome, operator = {
                'graph': ('structural', 'Holds', 'Inv'),
                'payload': ('invariant', expected['payload_matches_phase'], 'PayloadMatchesPhase'),
                'witness': ('reach', 'Witness', 'NotConsumer'),
                'temporal': ('temporal', 'Counterexample', 'EventuallyConsumer'),
            }[check]
            if result['timeout'] or not classify(result['returncode'], result['output'],
                                                {'kind': kind, 'expected': outcome, 'operator': operator})[1]:
                raise ValueError(f'{name} reference {check} failed: {result["directory"]}')
        expected_graph = read_graph(out / (name + '-reference-graph/graph.dot'), decode)
        job = next(job for job in report['jobs'] if job['kind'] == 'structural')
        fields = generated_fields(build, ('p', 'c', 'x'))
        actual_graph = read_graph(Path(job['directory']) / 'graph.dot', lambda s: decode(s, fields))
        comparison = compare(expected_graph, actual_graph)
        graphs.append(expected_graph)
        records.append({'name': name, 'graph': comparison, 'outcomes': actual})
        print(f'{name}: {comparison["states"]} states / {comparison["transitions"]} edges MATCH', flush=True)
    if graphs[0].states == graphs[1].states or graphs[0].edges == graphs[1].edges:
        raise ValueError('lost-guard control did not change behavior')
    report = {'passed': True, 'cases': records, 'public_provenance': provenance,
              'inputs': {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs},
              'scope': 'Concrete Boolean payload specialization of public TwoPhase; explicit Next graphs and isolated property outcomes; no refinement or TLAPS proof claim'}
    (out / 'handshake.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
