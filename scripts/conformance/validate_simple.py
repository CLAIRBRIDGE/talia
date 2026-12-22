#!/usr/bin/env python3
"""Compare compiled Simple with the TLA+ reference using TLC-produced graphs."""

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
from scripts.conformance.check_compiled import ROOT, classify, java_default, run_build, run_tlc, verify_jar
from scripts.build.compiler_driver import prepare, compile_sources
from scripts.tlc.tlc_graph import generated_fields
from scripts.conformance.verify_public_sources import verify as verify_sources

REFERENCE_PHASES = {'"a"': 'Publish', '"b"': 'Observe', '"Done"': 'Done'}
MAP_ENTRY = re.compile(r'(\d+)\s*:>\s*(TRUE|FALSE|-?\d+|"(?:\\.|[^"\\])*"|[A-Za-z][A-Za-z_0-9]*)')


def graph(path, names, phases, flags, count):
    text = Path(path).read_text(encoding='utf-8')
    nodes, initial = {}, set()
    for match in re.finditer(r'^(-?\d+) \[label="((?:\\.|[^"\\])*)"([^\n]*)', text, re.M):
        label = json.loads('"' + match[2] + '"')
        values = {}
        for part in re.split(r'(?:\n)?/\\ ', label):
            if not part.strip():
                continue
            name, separator, value = part.partition(' = ')
            if not separator:
                raise ValueError(f'unsupported state label: {part}')
            if name in values or name not in names:
                raise ValueError(f'unexpected or duplicate state field: {name}')
            pairs = MAP_ENTRY.findall(value)
            residual = MAP_ENTRY.sub('', value)
            if not pairs or residual.strip(' \n\r\t()@'):
                raise ValueError(f'unsupported map value in graph: {value}')
            entries = []
            for key, raw in pairs:
                if name == names[2] and raw in phases:
                    val = phases[raw]
                elif name in names[:2] and raw in flags:
                    val = flags[raw]
                else:
                    raise ValueError(f'unsupported value for {name}: {raw}')
                entries.append((int(key), val))
            entries.sort()
            if [key for key, _ in entries] != list(range(count)):
                raise ValueError(f'wrong graph domain for {name}')
            values[name] = tuple(entries)
        if set(values) != set(names):
            raise ValueError(f'wrong state variables in graph: {set(values)}')
        state = tuple(values[name] for name in names)
        if match[1] in nodes and nodes[match[1]] != state:
            raise ValueError('one state fingerprint labels multiple states')
        nodes[match[1]] = state
        if 'style = filled' in match[3]:
            initial.add(state)
    edges = set()
    for a, b in re.findall(r'^(-?\d+) -> (-?\d+)', text, re.M):
        if a not in nodes or b not in nodes:
            raise ValueError('graph edge has a missing endpoint')
        edges.add((nodes[a], nodes[b]))
    if not nodes or not initial:
        raise ValueError('TLC graph has no states or initial states')
    return set(nodes.values()), edges, initial


def compare_graphs(reference, generated, count, build, phase_prefix):
    fields = generated_fields(build, ('published', 'observed', 'phase'))
    phases = {phase_prefix + name: name for name in REFERENCE_PHASES.values()}
    expected = graph(reference, ('x', 'y', 'pc'), REFERENCE_PHASES, {'0': 0, '1': 1}, count)
    actual = graph(generated, fields, phases, {'FALSE': 0, 'TRUE': 1}, count)
    for name, left, right in zip(('states', 'transitions', 'initial states'), expected, actual):
        if left != right:
            raise ValueError(f'{name} differ: missing={len(left-right)}, extra={len(right-left)}; example={next(iter((left-right) or (right-left)))}')
    return {'states': len(actual[0]), 'transitions': len(actual[1]), 'initial_states': len(actual[2]),
            'equivalent': True, 'scope': 'Complete TLC-exported Next graph under the explicit state mapping; both specs additionally permit global stuttering'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--search', choices=['bfs', 'dfid'], default='bfs')
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    args = parser.parse_args()
    verify_jar(args.jar)
    verify_sources()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    prepare()
    model = ROOT / 'examples/public/drafts/simple.tal'
    specs = ROOT / 'examples/public/drafts/simple-execution.tal'
    fault_specs = ROOT / 'tests/fixtures/integration/simple-read-first-execution.tal'
    reference = ROOT / 'examples/public/reference'
    fault_model = ROOT / 'tests/fixtures/integration/simple-read-first.tal'
    reports = {}
    for name, source, execution in [
        ('normal', model, specs),
        ('read_first', fault_model, fault_specs),
    ]:
        build = out / (name + '-build')
        compile_sources([execution], build)
        reports[name] = run_build(build, out / (name + '-checks'), args.java, args.jar, args.search)
    comparisons = []
    for label, count in [('two_workers', 2), ('three_workers', 3), ('five_workers', 5)]:
        destination = out / f'reference-{count}'
        result = run_tlc(reference / 'Simple.tla', reference / f'Ring{count}.cfg', destination,
                         args.java, args.jar, args.search, graph=True)
        actual, matched = classify(result['returncode'], result['output'], {'kind': 'invariant', 'expected': 'Holds', 'operator': 'Inv'})
        if not matched:
            raise ValueError(f'reference {count} did not complete: {actual}; see {destination}')
        comparison = compare_graphs(destination / 'graph.dot', out / 'normal-checks' / f'{label}__types/graph.dot',
                                    count, out / 'normal-build', 'simple__Phase_Simple__')
        comparisons.append(dict(name=f'normal-{count}', **comparison))
        print(f"Graph normal-{count}: {comparison['states']} states, {comparison['transitions']} transitions MATCH", flush=True)
    fault_inputs = out / 'reference-fault-inputs'
    fault_inputs.mkdir()
    for filename in ['Simple.tla', 'RingReadFirst.tla']:
        shutil.copyfile(reference / filename, fault_inputs / filename)
    fault_config = fault_inputs / 'FaultGraph.cfg'
    fault_config.write_text('CONSTANT N = 3\nSPECIFICATION FaultySpec\nINVARIANT TypeOK\n', encoding='utf-8')
    result = run_tlc(fault_inputs / 'RingReadFirst.tla', fault_config, out / 'reference-read-first',
                     args.java, args.jar, args.search, graph=True)
    _, matched = classify(result['returncode'], result['output'], {'kind': 'structural', 'expected': 'Holds', 'operator': 'TypeOK'})
    if not matched:
        raise ValueError('read-first reference graph did not complete')
    comparison = compare_graphs(out / 'reference-read-first/graph.dot', out / 'read_first-checks/three_workers__types/graph.dot',
                                3, out / 'read_first-build', 'simple_read_first__Phase_Simple_read_first__')
    comparisons.append(dict(name='read-first-3', **comparison))
    print(f"Graph read-first-3: {comparison['states']} states, {comparison['transitions']} transitions MATCH", flush=True)
    result = run_tlc(reference / 'RingReadFirst.tla', reference / 'RingReadFirst.cfg', out / 'reference-fault-check',
                     args.java, args.jar, args.search)
    actual, matched = classify(result['returncode'], result['output'], {'kind': 'invariant', 'expected': 'Counterexample', 'operator': 'PCorrect'})
    report = {'compiler': 'rust-pest',
              'search': args.search, 'graphs': comparisons, 'reference_fault': {'actual': actual, 'matched': matched},
              'inputs': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in [model, fault_model, specs, fault_specs, reference / 'Simple.tla', reference / 'RingReadFirst.tla']},
              'jobs_matched': {name: all(j['matched'] for j in r['jobs']) for name, r in reports.items()},
              'unmatched_jobs': [dict(build=name, scenario=j['scenario'], property=j['property'], actual=j['actual']) for name, r in reports.items() for j in r['jobs'] if not j['matched']]}
    (out / 'validation.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    complete = matched and all(report['jobs_matched'].values())
    print(f"Validation {'COMPLETE' if complete else 'INCOMPLETE'}: {out / 'validation.json'}")
    return 0 if complete else 1


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f'Validation failed: {error}', file=sys.stderr)
        raise SystemExit(2)
