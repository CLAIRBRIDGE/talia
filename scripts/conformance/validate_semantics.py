#!/usr/bin/env python3
"""Compare a finite Boolean update family with an independent semantic oracle.

No compiler AST or emitter helpers are used by the oracle. This covers only
whole-variable updates, not the entire language or temporal semantics.
"""

import argparse
import itertools
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, java_default, run_build, verify_jar
from scripts.build.compiler_driver import prepare, compile_sources
SPEC = (ROOT / 'tests/fixtures/stuttering.tal').read_text(encoding='utf-8')


EXPRESSIONS = ('omit', 'False', 'True', 'x', 'y')
SEEDS = tuple(itertools.product((False, True), repeat=2))


def successor(plan, before):
    """Incoming state and unwritten cells: evaluate RHSs in before; retain every unwritten cell."""
    environment = dict(zip(('x', 'y', 'z'), before))
    environment.update({'False': False, 'True': True})
    after = list(before)
    for index, expression in enumerate(plan):
        if expression != 'omit':
            after[index] = environment[expression]
    return tuple(after)


def expected_graph(plan, seed):
    initial = (*seed, True)
    states, edges = set(), set()
    before = initial
    while before not in states:
        states.add(before)
        after = successor(plan, before)
        edges.add((before, after))
        before = after
    return states, edges, {initial}


def read_graph(path):
    """Read only the three-Boolean TLC DOT format used by this test family."""
    text = Path(path).read_text(encoding='utf-8')
    nodes, initial = {}, set()
    for match in re.finditer(r'^(-?\d+) \[label="((?:\\.|[^"\\])*)"([^\n]*)', text, re.M):
        label = json.loads('"' + match[2] + '"')
        values = {}
        for part in re.split(r'(?:\n)?/\\ ', label):
            if not part.strip():
                continue
            name, separator, value = part.partition(' = ')
            if not separator or name in values or value not in ('TRUE', 'FALSE'):
                raise ValueError(f'unsupported or duplicate scalar in DOT label: {part}')
            values[name] = value == 'TRUE'
        if set(values) != {'v_x', 'v_y', 'v_z'}:
            raise ValueError(f'wrong state variables in DOT: {values}')
        state = tuple(values[name] for name in ('v_x', 'v_y', 'v_z'))
        if match[1] in nodes and nodes[match[1]] != state:
            raise ValueError('one fingerprint labels different states')
        nodes[match[1]] = state
        if 'style = filled' in match[3]:
            initial.add(state)
    edges = set()
    for left, right in re.findall(r'^(-?\d+) -> (-?\d+)', text, re.M):
        if left not in nodes or right not in nodes:
            raise ValueError('edge has an unknown endpoint')
        edges.add((nodes[left], nodes[right]))
    if not nodes or not initial:
        raise ValueError('missing states or initial states')
    return set(nodes.values()), edges, initial


def differences(expected, actual):
    return {
        label: {'missing': sorted(left - right), 'extra': sorted(right - left)}
        for label, left, right in zip(('states', 'transitions', 'initial_states'), expected, actual)
        if left != right
    }


def model_source(plan, variant='inline'):
    assignments = [f"{name}' = {expression}" for name, expression in zip(('x', 'y'), plan)
                   if expression != 'omit']
    if variant == 'reordered':
        assignments.reverse()
    update = 'next {\n    ' + '\n    '.join(assignments) + '\n  }'
    action = f'action apply_update {{ {update} }}\nstep {{ apply_update }}' if variant == 'named' else f'step {{ {update} }}'
    source = '''param initial_x: Bool
param initial_y: Bool
state x
state y
state z
init {
  x = initial_x
  y = initial_y
  z = True
}
''' + action + '\n' + SPEC
    for x, y in SEEDS:
        source += f'\nscenario seed_{int(x)}{int(y)} {{\n  initial_x = {x}\n  initial_y = {y}\n}}\n'
    return source


def check_graphs(build, destination, plan, java, jar):
    report = run_build(build, destination, java, jar, search='bfs')
    expected_names = {f'seed_{int(x)}{int(y)}' for x, y in SEEDS}
    if len(report['jobs']) != 4 or {job['scenario'] for job in report['jobs']} != expected_names:
        raise ValueError('expected exactly one structural job per seed')
    records = []
    for job in report['jobs']:
        if job['kind'] != 'structural' or job['actual'] != 'Holds' or not job['matched']:
            raise ValueError(f"TLC did not complete successfully: {job['name']} ({job['actual']})")
        seed = tuple(char == '1' for char in job['scenario'].removeprefix('seed_'))
        expected = expected_graph(plan, seed)
        actual = read_graph(Path(job['directory']) / 'graph.dot')
        diff = differences(expected, actual)
        records.append({'scenario': job['scenario'], 'equivalent': not diff,
                        'states': len(actual[0]), 'transitions': len(actual[1]), 'differences': diff})
    return records


def mutate_build(source, destination, before, after):
    shutil.copytree(source, destination)
    module = destination / 'Model.tla'
    text = module.read_text(encoding='utf-8')
    if text.count(before) != 1:
        raise ValueError(f'mutation no longer uniquely matches: {before}')
    module.write_text(text.replace(before, after), encoding='utf-8')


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
    cases, mutants = [], []
    plans = [(f'{x}_{y}', (x, y), 'inline') for x, y in itertools.product(EXPRESSIONS, repeat=2)]
    plans += [(f'swap_{variant}', ('y', 'x'), variant) for variant in ('reordered', 'named')]
    for name, plan, variant in plans:
        source = out / f'{name}.tal'
        source.write_text(model_source(plan, variant), encoding='utf-8')
        build = out / f'{name}-build'
        compile_sources([source], build)
        records = check_graphs(build, out / f'{name}-checks', plan, args.java, args.jar)
        cases.append({'name': name, 'plan': plan, 'variant': variant, 'graphs': records})
        print(f'Graphs {name}: {sum(record["equivalent"] for record in records)}/4 MATCH', flush=True)

    # Mutate emitted artifacts, never production compiler source. Invalid execution
    # or a checker crash cannot satisfy these graph-mismatch controls.
    for name, before, after in [
        ('sequential_swap', "v_y' = v_x", "v_y' = v_y"),
        ('changed_omitted_cell', 'UNCHANGED v_z', "v_z' = ~v_z"),
    ]:
        build = out / f'{name}-build'
        mutate_build(out / 'y_x-build', build, before, after)
        records = check_graphs(build, out / f'{name}-checks', ('y', 'x'), args.java, args.jar)
        detected = any(not record['equivalent'] for record in records)
        mutants.append({'name': name, 'detected': detected, 'graphs': records})
        print(f'Mutation {name}: {"DETECTED" if detected else "MISSED"}', flush=True)

    build = out / 'unconstrained_omission-build'
    mutate_build(out / 'y_x-build', build, 'UNCHANGED v_z', 'TRUE')
    report = run_build(build, out / 'unconstrained_omission-checks', args.java, args.jar)
    detected = len(report['jobs']) == 4 and all(
        job['actual'] == 'Error' and 'Successor state is not completely specified' in
        (Path(job['directory']) / 'tlc.log').read_text(encoding='utf-8') for job in report['jobs'])
    mutants.append({'name': 'unconstrained_omission', 'detected': detected,
                    'required_error': 'Successor state is not completely specified'})
    passed = all(graph['equivalent'] for case in cases for graph in case['graphs']) and all(m['detected'] for m in mutants)
    summary = {'compiler': 'rust-pest', 'scope': '25 scalar update plans x 4 Boolean initial x/y values; z initially True; two swap-equivalent forms; explicit Next edges only',
               'cases': cases, 'mutations': mutants, 'passed': passed}
    (out / 'semantics.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    print(f'Semantic conformance {"PASS" if passed else "FAIL"}: {out / "semantics.json"}')
    return 0 if passed else 1


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f'Semantic conformance failed: {error}', file=sys.stderr)
        raise SystemExit(2)
