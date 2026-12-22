#!/usr/bin/env python3
"""Check the fairness reference in proofs/Talia/Fairness.lean and proofs/Talia/Fairness/, on the
core (proofs/Talia/Core.lean), and reject its false variants.

This checks that the proofs pass with no added axiom, that each listed case gives its
hand verdict, that the table of the matrix test is current, and that each false variant
fails. It reads no Talia code and runs no Talia engine.
"""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import lean_default

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'proofs/Talia'
# Paths under proofs/Talia. Core.lean is checked by check_lean_talia.py; it is built here
# because Fairness.lean imports it.
PROOFS = ['Core.lean', 'Fairness.lean']
CASES = 'Fairness/Cases.lean'
SYMMETRY = 'Fairness/Symmetry.lean'
TABLE = ROOT / 'tests/fixtures/fair_matrix/lean_verdicts.txt'
PREFIX = 'Talia.Fairness.'
THEOREMS = ['check_holds_sound', 'check_counterexample_sound', 'check_agrees_on_lassos',
            'lasso_run_iff', 'lasso_clause_iff', 'lasso_goal_iff', 'clauseOf_enabled_iff',
            'gated_strong_holds', 'gated_weak_fails']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

# A change to the proof: the proofs must fail.
PROOF_VARIANTS = [
    ('stutter removed', 'Fairness.lean', '++ g.nodes.map (fun s => (s, s)))', ')'),
    ('removes too much for strong', 'Fairness.lean',
     'search cs buchi n (C.filter fun p => !c.enabled p.1 && !c.enabled p.2)',
     'search cs buchi n (C.filter fun p => !c.enabled p.1 && c.enabled p.2)'),
    ('weak read as strong', 'Fairness.lean',
     '| .weak => WF (fun s => c.enabled s = true)', '| .weak => SF (fun s => c.enabled s = true)'),
]
# A change to the meaning: the proofs can pass, and a listed case must differ.
CASE_VARIANTS = [
    ('enabled ignores the frame', 'Fairness.lean',
     'decide (e.label = label) && changed s e.dst', 'decide (e.label = label)'),
    ('a step ignores the frame', 'Fairness.lean',
     '      && changed s t\n', '\n'),
    ('strong read as weak', CASES,
     'fun k => ⟨c.strength, s!"t({k})", c.frameChanged⟩', 'fun k => ⟨.weak, s!"t({k})", c.frameChanged⟩'),
    ('action without the step', CASES,
     '(acts.filter fun a => decide (t ∈ a.rel s)).map fun a => ⟨s, a.name, t⟩',
     '(acts.map fun a => ⟨s, a.name, t⟩)'),
    ('each parameter value shares one clause', CASES,
     '(List.range c.size).map fun k => ⟨c.strength,', '[0].map fun k => ⟨c.strength,'),
]


def run_lean(lean, build, args, cwd, timeout=600):
    env = {'LEAN_PATH': str(build), 'PATH': '/usr/bin:/bin'}
    return subprocess.run([lean, *args], cwd=cwd, capture_output=True, text=True,
                          timeout=timeout, env=env, encoding='utf-8')


def build(lean, directory, out, strict=True):
    """Build Core.lean and Fairness.lean of `directory/Talia` into `out/Talia`; the last result."""
    (out / 'Talia').mkdir(parents=True, exist_ok=True)
    result = None
    for name in PROOFS:
        flags = ['-DwarningAsError=true'] if strict else []
        result = run_lean(lean, out, [*flags, '-o', str(out / 'Talia' / Path(name).with_suffix('.olean')),
                                      f'Talia/{name}'], directory)
        if result.returncode != 0:
            return result
    return result


def copy(directory):
    shutil.copytree(SOURCE, directory / 'Talia')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=lean_default(ROOT))
    parser.add_argument('--update-table', action='store_true')
    args = parser.parse_args()
    failed = []
    for name in ['Fairness.lean', CASES, SYMMETRY]:
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b', (SOURCE / name).read_text(encoding='utf-8')):
            failed.append(f'{name}: forbidden proof escape hatch')
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        work = temp / 'main'
        copy(work)
        result = build(args.lean, work, work)
        print(f'proofs: {"PASS" if result.returncode == 0 else "FAIL"}')
        if result.returncode != 0:
            failed.append('proofs: ' + result.stdout + result.stderr)
        probe = work / 'Axioms.lean'
        probe.write_text('import Talia.Fairness\n' + ''.join(
            f'#print axioms {PREFIX}{name}\n' for name in THEOREMS), encoding='utf-8')
        output = run_lean(args.lean, work, ['Axioms.lean'], work).stdout
        used = set(re.findall(r'[A-Za-z_.]+', ' '.join(re.findall(r'\[(.*?)\]', output))))
        if used - ALLOWED_AXIOMS or 'sorryAx' in output:
            failed.append(f'axioms: {output}')
        print(f'axioms: {sorted(used)}')

        cases = run_lean(args.lean, work, ['--run', f'Talia/{CASES}', '--all'], work)
        print('\n'.join(line for line in cases.stdout.splitlines() if not line.startswith('VERDICT')))
        if cases.returncode != 0:
            failed.append('cases: a hand verdict differs')
        fast = run_lean(args.lean, work, ['--run', f'Talia/{CASES}'], work)
        rows = sorted(set(line[len('VERDICT '):] for line in fast.stdout.splitlines()
                          if line.startswith('VERDICT ')))
        symmetry = run_lean(args.lean, work, ['--run', f'Talia/{SYMMETRY}'], work)
        print('\n'.join(line for line in symmetry.stdout.splitlines() if not line.startswith('SYM ')))
        if symmetry.returncode != 0:
            failed.append('symmetry: a verdict differs')
        rows += sorted(line[len('SYM '):] for line in symmetry.stdout.splitlines()
                       if line.startswith('SYM sym-'))
        table = ''.join(row + '\n' for row in rows)
        if args.update_table:
            if not failed:
                TABLE.write_text(table, encoding='utf-8')
        elif TABLE.read_text(encoding='utf-8') != table:
            failed.append(f'{TABLE} is not current')

        for kind, variants in (('proof', PROOF_VARIANTS), ('case', CASE_VARIANTS)):
            for name, file, before, after in variants:
                directory = temp / re.sub(r'\W+', '-', name)
                copy(directory)
                text = (directory / 'Talia' / file).read_text(encoding='utf-8')
                if text.count(before) != 1:
                    failed.append(f'variant {name}: no longer matches uniquely')
                    continue
                (directory / 'Talia' / file).write_text(text.replace(before, after), encoding='utf-8')
                built = build(args.lean, directory, directory, strict=False)
                if kind == 'proof':
                    rejected = built.returncode != 0
                elif built.returncode != 0:
                    rejected = True
                else:
                    ran = run_lean(args.lean, directory, ['--run', f'Talia/{CASES}'], directory)
                    rejected = ran.returncode != 0
                print(f'variant {name}: {"rejected" if rejected else "NOT REJECTED"}')
                if not rejected:
                    failed.append(f'variant {name} was not rejected')
    for line in failed:
        print(f'FAIL {line}')
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main())
