#!/usr/bin/env python3
"""Check actual TLC Boolean transition graphs against update semantics in Lean.

The input must be a complete validate_semantics.py run. Python decodes DOT and
serializes observed values; Lean computes expected updates with kernel-checked
decide. This remains a bounded check with a trusted compiler/checker/file pipeline.
"""

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.validate_semantics import EXPRESSIONS, ROOT, SEEDS, read_graph
from scripts.build.compiler_driver import prepare, command, compare_artifacts
from scripts.build.native_tools import lean_default


def snapshot(values):
    return '⟨' + ', '.join('true' if value else 'false' for value in values) + '⟩'


def expression(name):
    return {
        'omit': 'none',
        'False': 'some (fun _ => false)',
        'True': 'some (fun _ => true)',
        'x': 'some (fun before => before .x)',
        'y': 'some (fun before => before .y)',
    }[name]


def certificate(directory):
    plans = [(f'{x}_{y}', (x, y)) for x, y in itertools.product(EXPRESSIONS, repeat=2)]
    plans += [('swap_reordered', ('y', 'x')), ('swap_named', ('y', 'x'))]
    lines = ['import BooleanConformance', 'open Talia Talia.BooleanConformance', '']
    hashes = {}
    for index, (name, plan) in enumerate(plans):
        report_path = directory / f'{name}-checks/results.json'
        report = json.loads(report_path.read_text(encoding='utf-8'))
        hashes[str(report_path)] = hashlib.sha256(report_path.read_bytes()).hexdigest()
        module = directory / f'{name}-build/Model.tla'
        module_hash = hashlib.sha256(module.read_bytes()).hexdigest()
        if module_hash != report['module_sha256']:
            raise ValueError(f'{name}: emitted module changed since the TLC run')
        hashes[str(module)] = module_hash
        authored = directory / f'{name}.tal'
        hashes[str(authored)] = hashlib.sha256(authored.read_bytes()).hexdigest()
        jobs = report['jobs']
        if (len(jobs) != 4 or {job['scenario'] for job in jobs} !=
                {f'seed_{int(x)}{int(y)}' for x, y in SEEDS}):
            raise ValueError(f'{name}: missing/duplicate seed jobs')
        states, edges = set(), set()
        for job in jobs:
            if job['kind'] != 'structural' or job['actual'] != 'Holds' or job.get('returncode') != 0:
                raise ValueError(f'{name}: TLC did not successfully check {job["name"]}')
            config = directory / f'{name}-build' / job['config']
            config_hash = hashlib.sha256(config.read_bytes()).hexdigest()
            if config_hash != job['config_sha256']:
                raise ValueError(f'{name}: configuration changed since the TLC run')
            hashes[str(config)] = config_hash
            graph_path = directory / f'{name}-checks' / job['name'] / 'graph.dot'
            observed_states, observed_edges, initial = read_graph(graph_path)
            hashes[str(graph_path)] = hashlib.sha256(graph_path.read_bytes()).hexdigest()
            states.update(observed_states)
            edges.update(observed_edges)
            seed = tuple(bit == '1' for bit in job['scenario'].removeprefix('seed_')) + (True,)
            observed_initial = ', '.join(snapshot(state) for state in sorted(initial))
            lines.append(f'example : ([{observed_initial}] : List Snapshot) = [{snapshot(seed)}] := by decide')
        lines += [f'-- Observed TLC relation: {name}',
                  f'def updates{index} : Updates Cell Bool',
                  f'  | .x => {expression(plan[0])}',
                  f'  | .y => {expression(plan[1])}',
                  '  | .untouched => none']
        observed_states = ', '.join(snapshot(state) for state in sorted(states))
        observed_edges = ',\n  '.join(f'({snapshot(before)}, {snapshot(after)})' for before, after in sorted(edges))
        lines += [f'example : ([{observed_states}] : List Snapshot) = inputs := by decide',
                  f'def edges{index} : List (Snapshot × Snapshot) := [\n  {observed_edges}]',
                  f'theorem relation{index} : conforms updates{index} edges{index} = true := by decide',
                  f'#print axioms relation{index}', '']
    return '\n'.join(lines), hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graphs', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--lean', default=lean_default(ROOT))
    args = parser.parse_args()
    version = subprocess.run([args.lean, '--version'], cwd=ROOT / 'proofs', check=True,
                             capture_output=True, text=True, encoding='utf-8').stdout.strip()
    if not re.search(r'\bversion 4\.24\.0\b', version):
        raise ValueError(f'expected pinned Lean 4.24.0, got {version}')
    prepare()
    text, hashes = certificate(args.graphs.resolve())
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    # Recompile the exact authored inputs before claiming that the checked graphs
    # still describe the current compiler. No TLC exploration is repeated here.
    for x, y in itertools.product(EXPRESSIONS, repeat=2):
        name = f'{x}_{y}'
        recompile(name, args.graphs.resolve(), out)
    for variant in ('reordered', 'named'):
        recompile(f'swap_{variant}', args.graphs.resolve(), out)
    for source in [*(ROOT / 'src').rglob('*.rs'), ROOT / 'grammar/talia.pest', ROOT / 'Cargo.lock']:
        hashes[str(source)] = hashlib.sha256(source.read_bytes()).hexdigest()
    environment = dict(os.environ, LEAN_PATH=str(out))
    for module in ('Updates', 'BooleanConformance'):
        source = ROOT / 'proofs' / f'{module}.lean'
        hashes[str(source)] = hashlib.sha256(source.read_bytes()).hexdigest()
        subprocess.run([args.lean, '-DwarningAsError=true', '-o', str(out / f'{module}.olean'), str(source)],
                       cwd=ROOT / 'proofs', env=environment, check=True, capture_output=True, text=True, encoding='utf-8')
    source = out / 'Observed.lean'
    source.write_text(text, encoding='utf-8')
    run = subprocess.run([args.lean, '-DwarningAsError=true', str(source)], cwd=ROOT / 'proofs',
                         env=environment, capture_output=True, text=True, timeout=60, encoding='utf-8')
    log = run.stdout + run.stderr
    (out / 'Observed.log').write_text(log, encoding='utf-8')
    passed = run.returncode == 0 and 'sorryAx' not in log

    # Changing the observed relation to no edges must fail, even if the report
    # claims success. This checks the certificate path, not only abstract proofs.
    broken = out / 'MissingEdges.lean'
    broken.write_text(text.replace('conforms updates0 edges0 = true', 'conforms updates0 [] = true'), encoding='utf-8')
    control = subprocess.run([args.lean, '-DwarningAsError=true', str(broken)], cwd=ROOT / 'proofs',
                             env=environment, capture_output=True, text=True, timeout=60, encoding='utf-8')
    control_log = control.stdout + control.stderr
    (out / 'MissingEdges.log').write_text(control_log, encoding='utf-8')
    detected = control.returncode != 0 and 'decide' in control_log and 'error:' in control_log
    result = {'lean': version, 'relations': 27, 'initial_state_checks': 108,
              'observed_graphs_accepted': passed, 'missing_edge_control_rejected': detected,
              'input_sha256': hashes, 'passed': passed and detected,
              'scope': 'Finite Boolean scalar family; TLC DOT decoding and source-to-plan mapping are trusted'}
    (out / 'conformance.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(f'Lean observed-graph conformance: {"PASS" if result["passed"] else "FAIL"}; {out}')
    return 0 if result['passed'] else 1


def recompile(name, graphs, out):
    destination = out / 'current-builds' / name
    subprocess.run([*command(), 'compile', str(graphs / f'{name}.tal'),
                    '--out', str(destination)], check=True, capture_output=True, text=True, encoding='utf-8')
    original = graphs / f'{name}-build'
    compare_artifacts(original, destination, manifests=True)


if __name__ == '__main__':
    raise SystemExit(main())
