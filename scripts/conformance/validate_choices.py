#!/usr/bin/env python3
"""Compare guarded/finite choices with independently defined Boolean relations."""

import argparse
from collections import deque
import hashlib
import itertools
import json
import re
from pathlib import Path
import shutil
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import ROOT, java_default, run_build, verify_jar
from scripts.build.compiler_driver import compile_sources, prepare
from scripts.conformance.validate_semantics import SEEDS, differences, read_graph

GUARDS = ('never', 'always', 'set', 'clear')
SPEC = (ROOT / 'tests/fixtures/stuttering.tal').read_text(encoding='utf-8')


def enabled(guard, value):
    return {'never': False, 'always': True, 'set': value, 'clear': not value}[guard]


def successors(case, before):
    """The reference relation uses tuples, not parsed source or emitted operators."""
    x, y, z = before
    if case['kind'] == 'finite':
        return {(value, y, z) for value in case['domain']}
    if case.get('outer') and not x:
        return set()
    result = set()
    if enabled(case['left'], x):
        result.add((not x, y, z))
    if enabled(case['right'], y):
        result.add((x, not y, z))
    return result


def expected_graph(case, seed):
    initial = (*seed, True)
    states, edges, queue = {initial}, set(), deque([initial])
    while queue:
        before = queue.popleft()
        for after in successors(case, before):
            edges.add((before, after))
            if after not in states:
                states.add(after)
                queue.append(after)
    return states, edges, {initial}


def source(case):
    text = '''param initial_x: Bool
param initial_y: Bool
state x
state y
state z
init {
  x = initial_x
  y = initial_y
  z = True
}
'''
    if case['kind'] == 'finite':
        domain = 'set.of(' + ', '.join(str(v) for v in case['domain']) + ')'
        # A disabled sibling keeps TLC's action decomposition nonempty when the
        # bound domain is empty. It adds no edge to the reference relation.
        text += f'''step {{
  choose {{
    choose id in {domain} {{ next {{ x' = id }} }}
    action {{
      require False
      next {{}}
    }}
  }}
}}
'''
    else:
        def guard(name, field):
            return {'never': 'False', 'always': 'True', 'set': field, 'clear': '!' + field}[name]
        text += f'''action left {{
  require {guard(case['left'], 'x')}
  next {{ x' = !x }}
}}
action right {{
  require {guard(case['right'], 'y')}
  next {{ y' = !y }}
}}
step {{
'''
        if case.get('outer'):
            text += '  require x\n'
        text += '  choose {\n    left\n    right\n'
        if case.get('duplicate'):
            text += '    left\n'
        text += '  }\n}\n'
    text += SPEC
    for x, y in SEEDS:
        text += f'\nscenario seed_{int(x)}{int(y)} {{\n  initial_x = {x}\n  initial_y = {y}\n}}\n'
    return text


def family():
    cases = [{'name': f'{left}_{right}', 'kind': 'guarded', 'left': left, 'right': right}
             for left, right in itertools.product(GUARDS, repeat=2)]
    cases += [dict(case, name=case['name'] + '_outer', outer=True)
              for case in cases if case['left'] in ('always', 'clear') and case['right'] in ('always', 'set')]
    cases += [{'name': f'finite_{len(domain)}', 'kind': 'finite', 'domain': domain}
              for domain in [[], [False], [False, True]]]
    cases += [{'name': 'duplicate', 'kind': 'guarded', 'left': 'set', 'right': 'clear', 'duplicate': True}]
    return cases


def compare_build(build, out, case, java, jar):
    report = run_build(build, out, java, jar)
    expected_names = {f'seed_{int(x)}{int(y)}' for x, y in SEEDS}
    if len(report['jobs']) != 4 or {job['scenario'] for job in report['jobs']} != expected_names:
        raise ValueError('expected exactly four independently initialized structural jobs')
    records = []
    if case['kind'] == 'finite' and not case['domain']:
        # A choose over a constant empty set is a located error, not a graph.
        for job in report['jobs']:
            log = (Path(job['directory']) / 'tlc.log').read_text(encoding='utf-8')
            if job['actual'] != 'Error' or 'choose has no candidates' not in log:
                raise ValueError(f'empty constant choice did not report its error: {job["directory"]}')
            records.append({'scenario': job['scenario'], 'error': 'choose has no candidates', 'equivalent': True})
        return records
    for job in report['jobs']:
        if job['actual'] != 'Holds' or not job['matched']:
            raise ValueError(f'checker failure is not a graph mismatch: {job["directory"]}')
        seed = tuple(c == '1' for c in job['scenario'].removeprefix('seed_'))
        actual = read_graph(Path(job['directory']) / 'graph.dot')
        diff = differences(expected_graph(case, seed), actual)
        records.append({'scenario': job['scenario'], 'states': len(actual[0]),
                        'transitions': len(actual[1]), 'equivalent': not diff, 'differences': diff})
    return records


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
    cases, controls = family(), []
    records = []
    for case in cases:
        path = out / (case['name'] + '.tal')
        path.write_text(source(case), encoding='utf-8')
        build = compile_sources([path], out / (case['name'] + '-build'))
        # This suite compares the explicit Next relation, including zero outgoing
        # edges. TLC's separate deadlock diagnostic is not a relation mismatch.
        for config in build.glob('*.cfg'):
            with config.open('a', encoding='utf-8') as stream:
                stream.write('CHECK_DEADLOCK FALSE\n')
        graphs = compare_build(build, out / (case['name'] + '-checks'), case, args.java, args.jar)
        records.append(dict(case, source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(), graphs=graphs))
        print(f'{case["name"]}: {sum(g["equivalent"] for g in graphs)}/4 graphs MATCH', flush=True)
    original = out / 'set_clear-build'
    case = next(case for case in cases if case['name'] == 'set_clear')
    for name in ['drop_guard', 'lose_alternative']:
        build = out / (name + '-build')
        shutil.copytree(original, build)
        module = build / 'Model.tla'
        text = module.read_text(encoding='utf-8')
        if name == 'drop_guard':
            # Layout differs between printers, while the guard remains identifiable.
            pattern = r'\bIF\s+v_x\s+THEN\b'
            if len(re.findall(pattern, text)) != 1:
                raise ValueError('guard mutation does not match exactly once')
            text = re.sub(pattern, 'IF TRUE THEN', text)
        else:
            # Restrict the replacement to the authored step definition, not the
            # action declaration or quoted diagnostics elsewhere in the module.
            manifest = json.loads((build / 'manifest.json').read_text(encoding='utf-8'))
            mappings = sorted(manifest['source_map'], key=lambda m: m['generated_line'])
            step = next(m for m in mappings if m['name'] == 'step')
            start = step['generated_line'] - 1
            later = [m['generated_line'] - 2 for m in mappings if m['generated_line'] > step['generated_line']]
            lines = text.splitlines(keepends=True)
            end = min(later) if later else len(lines)
            body = ''.join(lines[start:end])
            if len(re.findall(r'\baction_right\b', body)) != 1:
                raise ValueError('choice mutation does not match exactly once')
            body = re.sub(r'\baction_right\b', 'action_left', body)
            text = ''.join(lines[:start]) + body + ''.join(lines[end:])
        module.write_text(text, encoding='utf-8')
        graphs = compare_build(build, out / (name + '-checks'), case, args.java, args.jar)
        controls.append({'name': name, 'detected': any(not g['equivalent'] for g in graphs), 'graphs': graphs})
    passed = all(g['equivalent'] for r in records for g in r['graphs']) and all(c['detected'] for c in controls)
    report = {'passed': passed, 'cases': records, 'mutations': controls,
              'scope': '24 choice models x 4 Boolean initial states; complete explicit Next graphs; test configs disable deadlock diagnostics; no fairness or temporal proof'}
    (out / 'choices.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Choice conformance {"PASS" if passed else "FAIL"}: {out / "choices.json"}')
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
