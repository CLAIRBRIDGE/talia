#!/usr/bin/env python3
"""Compare the isolated emitters using full TLC graphs and handwritten finite oracles."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.conformance.check_compiled import classify, java_default, run_tlc, verify_jar
from scripts.build.compiler_driver import prepare, compile_sources
from scripts.build.native_tools import cargo_binary

EXPERIMENT = Path(__file__).resolve().parent
BINARY = cargo_binary(EXPERIMENT, 'talia-emitter-eval')
CASES = [
    ('swap', 'tests/compiler/fixtures/valid/swap.tal', ['v_x', 'v_y'], (0, 1)),
    ('preserve', 'tests/compiler/fixtures/valid/partial-update.tal', ['v_published', 'v_observed'], (False, False)),
    ('guards', 'tests/compiler/fixtures/valid/guarded-choice.tal', ['v_count'], (0,)),
    ('choice', 'tests/fixtures/contracts/choice_updates.tal', ['v_left', 'v_right'], (False, False)),
    ('blocked', 'tests/fixtures/contracts/branch_guard.tal', ['v_count'], (0,)),
    ('swap_preserve', 'experiments/emitter/fixtures/swap-preserve.tal', ['v_x', 'v_y', 'v_z'], (False, True, True)),
]


def successors(name, before):
    if name == 'swap':
        x, y = before
        return [(y, x)]
    if name == 'preserve':
        published, observed = before
        return [(True, observed)]
    if name == 'guards':
        count, = before
        return [(count + 1,)] + ([(count - 1,)] if count > 0 else []) if count < 2 else []
    if name == 'choice':
        left, right = before
        return [(True, right), (left, True)]
    if name == 'blocked':
        return [before]
    if name == 'swap_preserve':
        x, y, z = before
        return [(y, x, z)]
    raise ValueError(name)


def expected(name, seed):
    states, edges, pending = set(), set(), [seed]
    while pending:
        before = pending.pop()
        if before in states:
            continue
        states.add(before)
        for after in successors(name, before):
            edges.add((before, after))
            pending.append(after)
    def tagged(state):
        return tuple(('Bool' if type(value) is bool else 'Int', value) for value in state)
    return ({tagged(state) for state in states},
            {(tagged(before), tagged(after)) for before, after in edges}, {tagged(seed)})


def graph(path, variables):
    text = path.read_text(encoding='utf-8')
    nodes, initial = {}, set()
    for match in re.finditer(r'^(-?\d+) \[label="((?:\\.|[^"\\])*)"([^\n]*)', text, re.M):
        label = json.loads('"' + match[2] + '"')
        values = {}
        for part in re.split(r'(?:\n)?/\\ ', label):
            if not part.strip():
                continue
            name, separator, value = part.partition(' = ')
            if not separator or name in values:
                raise ValueError(f'unsupported/duplicate DOT value: {part}')
            if value in ('TRUE', 'FALSE'):
                values[name] = ('Bool', value == 'TRUE')
            elif re.fullmatch(r'-?\d+', value):
                values[name] = ('Int', int(value))
            else:
                raise ValueError(f'non-scalar DOT value: {part}')
        if set(values) != set(variables):
            raise ValueError(f'wrong DOT variables: {values}')
        nodes[match[1]] = tuple(values[name] for name in variables)
        if 'style = filled' in match[3]:
            initial.add(nodes[match[1]])
    edges = {(nodes[left], nodes[right]) for left, right in re.findall(r'^(-?\d+) -> (-?\d+)', text, re.M)}
    if not nodes or not initial:
        raise ValueError('missing graph states or initial states')
    return set(nodes.values()), edges, initial


def checked_graph(module, config, directory, variables, java, jar):
    result = run_tlc(module, config, directory, java, jar, graph=True)
    _, matched = classify(result['returncode'], result['output'], {'kind': 'structural', 'expected': 'Holds', 'operator': 'TaliaTypeOK'})
    if not matched:
        raise ValueError(f'TLC failed: {directory}; {result["output"][-1200:]}')
    return graph(directory / 'graph.dot', variables)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    java, jar = java_default(), ROOT / '.tools/tla2tools-1.7.4.jar'
    verify_jar(jar)
    prepare()
    subprocess.run(['cargo', 'build', '--manifest-path', str(EXPERIMENT / 'Cargo.toml'), '--locked', '--offline'], check=True)
    records = []
    for name, source, variables, seed in CASES:
        wanted = expected(name, seed)
        baseline = compile_sources([ROOT / source], out / f'{name}-canonical')
        manifest = json.loads((baseline / 'manifest.json').read_text(encoding='utf-8'))
        job, = [job for job in manifest['jobs'] if job['kind'] == 'structural']
        config = baseline / job['config']
        config.write_text(config.read_text(encoding='utf-8') + 'CHECK_DEADLOCK FALSE\n', encoding='utf-8')
        actual = checked_graph(baseline / 'Model.tla', baseline / job['config'], out / f'{name}-canonical-checks', variables, java, jar)
        if actual != wanted:
            raise ValueError(f'{name}: canonical compiler disagrees with handwritten oracle')
        for method in ['rust', 'isle', 'template', 'pretty', 'isle-pretty']:
            build = out / f'{name}-{method}'
            subprocess.run([str(BINARY), 'compile', method, str(ROOT / source), str(build)], check=True)
            try:
                actual = checked_graph(build / 'Model.tla', build / 'Model.cfg', out / f'{name}-{method}-checks', variables, java, jar)
                matched = actual == wanted
                record = {'case': name, 'method': method, 'equivalent': matched,
                          'states': len(actual[0]), 'edges': len(actual[1])}
            except ValueError as error:
                record = {'case': name, 'method': method, 'equivalent': False, 'error': str(error)}
            records.append(record)
            print(f'{name}/{method}: {"MATCH" if record["equivalent"] else "FAILED"}', flush=True)
    # A valid TLA+ module with deliberately sequential swap semantics must fail comparison.
    control = out / 'sequential-swap-control'
    control.mkdir()
    original = (out / 'swap_preserve-rust/Model.tla').read_text(encoding='utf-8')
    original = '\n'.join("Next == (v_x' = v_y) /\\ (v_y' = v_y) /\\ (UNCHANGED v_z)" if line.startswith('Next ==') else line for line in original.splitlines()) + '\n'
    (control / 'Model.tla').write_text(original, encoding='utf-8')
    (control / 'Model.cfg').write_text('SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n', encoding='utf-8')
    observed = checked_graph(control / 'Model.tla', control / 'Model.cfg', out / 'sequential-swap-control-checks', ['v_x', 'v_y', 'v_z'], java, jar)
    detected = observed != expected('swap_preserve', (False, True, True))
    hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
              for directory in [EXPERIMENT / 'src', EXPERIMENT / 'templates']
              for path in directory.rglob('*') if path.is_file()}
    for name in ['Cargo.toml', 'Cargo.lock', 'rules.isle', 'build.rs', 'validate.py']:
        path = EXPERIMENT / name
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    report = {'complete': len(records) == 30, 'all_candidates_match': all(case['equivalent'] for case in records),
              'scope': 'Six finite scalar examples, complete reachable Next graphs and initial states; same wrapper permits global stuttering. No temporal-property, map, error-semantics or whole-language proof.',
              'cases': records, 'sequential_swap_control_detected': detected, 'input_sha256': hashes}
    (out / 'validation.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return 0 if report['complete'] and detected else 1


if __name__ == '__main__':
    raise SystemExit(main())
