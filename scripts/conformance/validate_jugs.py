#!/usr/bin/env python3
"""Validate Jugs, call/block equivalence, and a faulty pour against TLA+ references."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, classify, java_default, run_build, run_tlc, verify_jar
from scripts.conformance.jugs_graph import check_trace, compare, read_graph, trace
from scripts.build.compiler_driver import prepare, compile_sources
from scripts.conformance.verify_public_sources import verify as verify_sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    args = parser.parse_args()
    verify_jar(args.jar)
    verify_sources()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    prepare()

    reference = ROOT / 'examples/public/reference'
    models = {
        'normal': ROOT / 'examples/public/drafts/jugs.tal',
        'call_form': ROOT / 'tests/fixtures/integration/jugs-call-form.tal',
        'pour_fault': ROOT / 'tests/fixtures/integration/jugs-pour-fault.tal',
    }
    inputs = [*models.values(), reference / 'DieHard.tla', reference / 'JugsPourFault.tla']

    def run_reference(name, module, config, kind, expected, operator, graph=False):
        configuration = reference / config
        inputs.append(configuration)
        result = run_tlc(reference / module, configuration, out / name, args.java, args.jar, graph=graph)
        actual, matched = classify(result['returncode'], result['output'],
                                   {'kind': kind, 'expected': expected, 'operator': operator})
        if result['timeout'] or not matched:
            raise ValueError(f'{name} did not produce {expected}: {actual}; see its tlc.log')
        return result

    run_reference('reference-normal', 'DieHard.tla', 'JugsSafety.cfg', 'invariant', 'Holds', 'TypeOK', graph=True)
    run_reference('reference-fault-graph', 'JugsPourFault.tla', 'JugsPourFaultGraph.cfg', 'structural', 'Holds', '', graph=True)
    graphs = {
        'normal': read_graph(out / 'reference-normal/graph.dot', generated=False),
        'pour_fault': read_graph(out / 'reference-fault-graph/graph.dot', generated=False),
    }
    solved = lambda state: state[0] == 4
    overflowed = lambda state: not (0 <= state[0] <= 5 and 0 <= state[1] <= 3)
    reference_traces = {}
    for name, module, config, kind, outcome, operator, target, graph_name in [
        ('normal-witness', 'DieHard.tla', 'JugsReach.cfg', 'reach', 'Witness', 'NotSolved', solved, 'normal'),
        ('fault-counterexample', 'JugsPourFault.tla', 'JugsPourFaultSafety.cfg', 'invariant', 'Counterexample', 'TypeOK', overflowed, 'pour_fault'),
        ('fault-witness', 'JugsPourFault.tla', 'JugsPourFaultReach.cfg', 'reach', 'Witness', 'NotSolved', solved, 'pour_fault'),
    ]:
        result = run_reference(f'reference-{name}', module, config, kind, outcome, operator)
        reference_traces[name] = check_trace(trace(result['output'], False), graphs[graph_name], target)

    cases = []
    for name, source in models.items():
        build = compile_sources([source], out / f'{name}-build')
        report = run_build(build, out / f'{name}-checks', args.java, args.jar)
        jobs = {job['property']: job for job in report['jobs']}
        expected = {'<structural>': 'Holds', 'within_capacity': 'Counterexample' if name == 'pour_fault' else 'Holds',
                    'four_gallons': 'Witness'}
        if len(report['jobs']) != 3 or {prop: job['actual'] for prop, job in jobs.items()} != expected:
            raise ValueError(f'{name}: checking outcomes differ from {expected}')
        if not all(job['matched'] for job in jobs.values()):
            raise ValueError(f'{name}: an authored expectation was not matched')
        expected_graph = graphs['pour_fault' if name == 'pour_fault' else 'normal']
        generated_graph = read_graph(Path(jobs['<structural>']['directory']) / 'graph.dot', True)
        comparison = compare(expected_graph, generated_graph)
        witness_log = (Path(jobs['four_gallons']['directory']) / 'tlc.log').read_text(encoding='utf-8')
        witness = check_trace(trace(witness_log, True), expected_graph, solved)
        record = {'name': name, 'graph': comparison, 'outcomes': expected, 'witness': witness}
        if name == 'pour_fault':
            fault_log = (Path(jobs['within_capacity']['directory']) / 'tlc.log').read_text(encoding='utf-8')
            record['counterexample'] = check_trace(trace(fault_log, True), expected_graph, overflowed)
        cases.append(record)
        print(f'{name}: {comparison["states"]} states, {comparison["transitions"]} edges MATCH; witness {witness["steps"]} steps', flush=True)

    if graphs['normal'].states == graphs['pour_fault'].states or not any(overflowed(s) for s in graphs['pour_fault'].states):
        raise ValueError('fault control did not change behavior and violate the capacity contract')
    result = {'complete': True, 'compiler': 'rust-pest', 'cases': cases,
              'reference_traces': reference_traces,
              'inputs': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
              'scope': 'Fixed 5/3 capacities; normal and 6-gallon faulty-pour graphs; full explicit Next edges; both specs permit stuttering'}
    (out / 'validation.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(f'Jugs validation COMPLETE: {out / "validation.json"}')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f'Jugs validation failed: {error}', file=sys.stderr)
        raise SystemExit(2)
