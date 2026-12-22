#!/usr/bin/env python3
"""Check printed pilot modules against handwritten traces and the canonical compiler."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from certify import CASES, ROOT
from validate import checked_graph
from probe_library import sany
sys.path.insert(0, str(ROOT))
from scripts.conformance.check_compiled import java_default, verify_jar
from scripts.build.compiler_driver import prepare, compile_sources
from scripts.build.native_tools import executable_name

# Complete deterministic reachable traces. The last state either loops to the
# first (swap) or to itself. These expectations do not inspect compiler ASTs.
TRACES = {
    'swap_preserve': (['v_x', 'v_y', 'v_z'], [(False, True, True), (True, False, True)], True),
    'partial': (['v_published', 'v_observed'], [(False, False), (True, False)], False),
    'integer_swap': (['v_x', 'v_y'], [(0, 1), (1, 0)], True),
    'keep_all': (['v_count', 'v_enabled'], [(2, True)], False),
    'literal_read': (['v_count', 'v_previous', 'v_enabled'], [(0, 0, False), (-7, 0, True), (-7, -7, True)], False),
}


def expected(trace, cycle):
    states = [tuple(('Bool' if type(value) is bool else 'Int', value) for value in state) for state in trace]
    edges = set(zip(states, states[1:]))
    edges.add((states[-1], states[0] if cycle else states[-1]))
    return set(states), edges, {states[0]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certification', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--java', default=java_default())
    parser.add_argument('--jar', type=Path, default=ROOT / '.tools/tla2tools-1.7.4.jar')
    args = parser.parse_args()
    proof_directory = args.certification.resolve()
    report = json.loads((proof_directory / 'certification.json').read_text(encoding='utf-8'))
    if not report['passed']:
        raise ValueError('requires a successful certification run')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    jar, java = args.jar, args.java
    verify_jar(jar)
    prepare()
    records = []
    for name, source in CASES:
        certificate, = [check for check in report['checks'] if check['name'] == name]
        binary = proof_directory / name / executable_name('compiler')
        if hashlib.sha256(binary.read_bytes()).hexdigest() != certificate['binary_sha256']:
            raise ValueError(f'{name}: certified binary changed')
        if hashlib.sha256(source.read_bytes()).hexdigest() != certificate['source_sha256']:
            raise ValueError(f'{name}: certified source changed')
        variables, trace, cycle = TRACES[name]
        wanted = expected(trace, cycle)
        baseline = compile_sources([source], out / f'{name}-canonical')
        manifest = json.loads((baseline / 'manifest.json').read_text(encoding='utf-8'))
        job, = [job for job in manifest['jobs'] if job['kind'] == 'structural']
        config = baseline / job['config']
        config.write_text(config.read_text(encoding='utf-8') + 'CHECK_DEADLOCK FALSE\n', encoding='utf-8')
        canonical = checked_graph(baseline / 'Model.tla', config, out / f'{name}-canonical-checks', variables, java, jar)
        generated = proof_directory / name / 'build'
        ir = (generated / 'Model.json').read_bytes()
        if ir != (generated / 'certificate/packet.json').read_bytes() or hashlib.sha256(ir).hexdigest() != certificate['ir_sha256']:
            raise ValueError(f'{name}: rendered/certified IR changed')
        candidate = checked_graph(generated / 'Model.tla', generated / 'Model.cfg', out / f'{name}-isle-checks', variables, java, jar)
        matched = canonical == wanted and candidate == wanted
        records.append({'name': name, 'matched': matched, 'states': len(candidate[0]), 'edges': len(candidate[1]),
                        'certified_binary_sha256': certificate['binary_sha256']})
        print(f'{name}: {"MATCH" if matched else "DIFFERENT"}', flush=True)
    large = sany(proof_directory / 'large_integer/build/Model.tla', out / 'large-integer-sany', java, jar)
    result = {'passed': all(record['matched'] for record in records) and large['accepted'], 'checks': records, 'large_integer_sany': large,
              'scope': 'Concrete initial states and complete reachable explicit Next graphs of five printed pilot models. Both execution wrappers permit global stuttering. Printing remains outside the Lean theorem.'}
    (out / 'graphs.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    return 0 if result['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
