#!/usr/bin/env python3
"""Check the search proofs of proofs/Talia that no other script compiles (the proofs of
liveness coverage): the liveness cycle search (`Search/LiveSearch`, `LiveToday`, `LiveRoot`, `LiveLasso`),
the discovery order (`Search/DiscoveryOrder`), the stop of the discovery order at a run-time error
(`Search/ErrorStop`: the place of an error of an expansion or of a check in discovery order, the run that
keeps everything before the smallest place and nothing after it, and the theorem that its levels,
transition count, kept check records and named error are those of one worker for every arrival that holds
every candidate before the place, in any order, with any part of the candidates after it; and the
checks of the initial states in chunks, where the error with the smallest index wins),
the seen move (`Search/SeenMove`), the stopped verdict (`Search/StopVerdict`) and the view safety proofs
(`View/*`).

    check_lean_search.py [--lake LAKE]

1. No file holds a proof escape (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`), comments
   left out; the tactic `admit` is a `sorry`, which steps 2 and 3 reject.
2. `lake build` of these modules, with their imports, in a copy of `proofs/` (the tree is not
   written), with warnings as errors.
3. Every THEOREM of these modules (not only those with a `#print axioms` line) uses only propext,
   Quot.sound and Classical.choice, and each module still has at least the number of theorems
   that it had when this script was written (a module that loses its theorems fails).
4. Each false variant (a definition changed) makes Lean reject its file, and the rejection is a
   failing proof or a `decide` that computes false, not a lint or a timeout.

`check_lean_talia.py` compiles `Search/LiveSearch` .. `LiveLasso` in its own order and checks 8
variants of them; `check_lean_view.py` checks `View/*` with its variants. Neither compiles
`DiscoveryOrder`, `SeenMove` or `StopVerdict`, and neither checks the axioms of a theorem that has
no `#print axioms` line. This script is the stage that does, with plain `lake`. It reads no Talia
code and runs no Talia engine.

`lake` is the one next to `TALIA_LEAN`, else the one on PATH (as `scripts/lean/build_talia_ref.sh`).
Measured 2026-11-21 (28 CPUs): the build 30 s, the axioms 10 s, the variants 5 s each.
"""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / 'proofs'

# The checked modules and the least number of theorems of each (about 90% of the count measured
# on 2026-11-21 with Lean 4.24.0: 133, 104, 262, 62, 234, 625, 92, 56, 35, 103, 55; 1761 in all).
# The file of a module is proofs/<the module with / for .>.lean.
FLOORS = {
    'Talia.Search.LiveSearch': 120,
    'Talia.Search.LiveToday': 95,
    'Talia.Search.LiveRoot': 240,
    'Talia.Search.LiveLasso': 55,
    'Talia.Search.DiscoveryOrder': 210,
    'Talia.Search.ErrorStop': 75,
    'Talia.Search.SeenMove': 560,
    'Talia.Search.StopVerdict': 80,
    'Talia.View.Model': 50,
    'Talia.View.Soundness': 30,
    'Talia.View.Examples': 90,
    'Talia.View.StepChecks': 50,
    'Talia.View.Layout': 10,
    'Talia.View.Route': 20,
}
# Built as well, with no theorem to count.
ALSO_BUILT = ['Talia.View', 'Talia.View.Axioms', 'Talia.Search.DiscoveryOrderRun']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
# `admit` is not scanned: `SeenMove` defines a function of that name. The tactic `admit` is a `sorry`:
# the build with warnings as errors and the axiom check (`sorryAx`) reject it.
FORBIDDEN = re.compile(r'\b(sorry|axiom|native_decide|unsafe|partial)\b')


def file_of(module):
    return PROOFS / (module.replace('.', '/') + '.lean')


# A definition changed: Lean must reject the file. (module, name, before, after)
VARIANTS = [
    ('Talia.Search.StopVerdict',
     'a stopped search with no counterexample reports Holds (verdictWith)',
     '  | none => if c.isFinal then .holds else .notChecked',
     '  | none => if !c.isFinal then .holds else .notChecked'),
    ('Talia.Search.StopVerdict',
     'a search is final when nothing waits, whatever is still stored (isFinal)',
     '  c.pend.isEmpty && (c.stored[c.expd.length]?).isNone',
     '  c.pend.isEmpty'),
    ('Talia.Search.SeenMove',
     'the lookup after the move leaves out the runs (check_eq_stored)',
     'def check (d : Disk Fp) (x : Fp) : Bool := held d x || inRuns partOf d.runs x',
     'def check (d : Disk Fp) (x : Fp) : Bool := held d x'),
    ('Talia.Search.SeenMove',
     'the confirm pass writes the candidates that R holds again (late_eq, nodup_late)',
     '  newOf (inRuns partOf d.runs) (batch.filter (fun c => !held d c))',
     '  newOf (inRuns partOf d.runs) batch'),
    ('Talia.Search.DiscoveryOrder',
     'the LAST candidate of a state wins its number, not the first (nextLevel_eq_seqLevel)',
     '  c.st ∉ seen ∧ ∀ d ∈ cs, d.st = c.st → keyLe c.key d.key = true',
     '  c.st ∉ seen ∧ ∀ d ∈ cs, d.st = c.st → keyLe d.key c.key = true'),
    ('Talia.Search.ErrorStop',
     'the place of an error is the first failing candidate to arrive, not the smallest (failing_perm)',
     '  sortCands (cs.filter (fun c => (failOf F seen lv cs c).isSome))',
     '  cs.filter (fun c => (failOf F seen lv cs c).isSome)'),
    ('Talia.Search.ErrorStop',
     'a cut-short arrival may miss a candidate before the place (runP_eq_oneWorker)',
     '  Distinct cs ∧ (∀ c ∈ cs, c ∈ full) ∧ p.1 ∈ cs ∧ (∀ c ∈ full, beforePlace p c = true → c ∈ cs)',
     '  Distinct cs ∧ (∀ c ∈ cs, c ∈ full) ∧ p.1 ∈ cs'),
    ('Talia.Search.ErrorStop',
     'a chunk of initial states before the failing one may stop early (initJoin_eq)',
     '      initOne F c = (p, none) → InitAgrees F cs rs → InitAgrees F (c :: cs) ((p, none) :: rs)',
     '      p <+: c → InitAgrees F cs rs → InitAgrees F (c :: cs) ((p, none) :: rs)'),
    ('Talia.Search.DiscoveryOrder',
     'the order of the keys is not reflexive (keyLe_refl)',
     'def keyLe (a b : Nat × Nat) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))',
     'def keyLe (a b : Nat × Nat) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))'),
]

MESSAGE = re.compile(r'^\S+:\d+:\d+: (error|warning|info)')


def lake_default():
    """`lake` next to `TALIA_LEAN`, else on PATH."""
    lean = os.environ.get('TALIA_LEAN')
    if lean and (Path(lean).parent / 'lake').is_file():
        return str(Path(lean).parent / 'lake')
    return shutil.which('lake') or 'lake'


def code_only(text):
    """The text without comments, for the escape scan."""
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*', '', text)


def rejection(out):
    """The kind of a rejection, read from the whole text of its first error: `timeout`, `lint`,
    `kernel says false` (a `decide` that computes false) or `proof failure`."""
    lines = out.splitlines()
    start = next((i for i, line in enumerate(lines) if re.match(r'^\S+:\d+:\d+: error', line)), None)
    if start is None:
        return 'unknown', next((line for line in lines if 'error' in line), '')
    end = next((i for i in range(start + 1, len(lines)) if MESSAGE.match(lines[i])), len(lines))
    text = '\n'.join(lines[start:end])
    if 'timeout' in text or 'heartbeats' in text or 'maximum recursion depth' in text:
        kind = 'timeout'
    elif 'linter' in text or 'unused variable' in text:
        kind = 'lint'
    elif 'proved that the proposition' in text and 'is false' in text:
        kind = 'kernel says false'
    else:
        kind = 'proof failure'
    return kind, lines[start]


def run(command, cwd, timeout):
    env = dict(os.environ)
    env['PATH'] = str(Path(command[0]).resolve().parent) + os.pathsep + env.get('PATH', '')
    return subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                          env=env, encoding='utf-8')


def axioms_file():
    """A Lean file that prints, for each checked module, its number of theorems and the axioms that
    they use together: `module NAME COUNT AXIOM...`."""
    modules = list(FLOORS)
    imports = '\n'.join(f'import {m}' for m in modules)
    names = ', '.join(f'`{m}' for m in modules)
    return f'''import Lean
{imports}

open Lean

def checkedModules : List Name := [{names}]

#eval show CoreM Unit from do
  let env ← getEnv
  for m in checkedModules do
    let mut count : Nat := 0
    let mut used : Array Name := #[]
    for (n, ci) in env.constants.map₁.toList do
      if let .thmInfo _ := ci then
        if let some idx := env.getModuleIdxFor? n then
          if env.header.moduleNames[idx.toNat]! == m then
            count := count + 1
            for a in (← collectAxioms n) do
              unless used.contains a do used := used.push a
    IO.println s!"module {{m}} {{count}} {{String.intercalate " " (used.toList.map toString)}}"
'''


def check_axioms(lake, work, failed):
    probe = work / 'AxiomsProbe.lean'
    probe.write_text(axioms_file(), encoding='utf-8')
    result = run([lake, 'env', 'lean', str(probe)], work, 900)
    text = result.stdout + result.stderr
    if result.returncode != 0:
        failed.append(f'axioms: the check of the axioms failed:\n{text}')
        return
    seen = {}
    for line in text.splitlines():
        match = re.fullmatch(r'module (\S+) (\d+)(?: (.*))?', line.strip())
        if match:
            seen[match.group(1)] = (int(match.group(2)), set((match.group(3) or '').split()))
    total = 0
    for module, floor in FLOORS.items():
        if module not in seen:
            failed.append(f'axioms: no line for {module}:\n{text}')
            continue
        count, used = seen[module]
        total += count
        print(f'  {module}: {count} theorems, axioms {sorted(used)}', flush=True)
        if count < floor:
            failed.append(f'{module}: {count} theorems, fewer than {floor}')
        if used - ALLOWED_AXIOMS:
            failed.append(f'{module}: axioms {sorted(used - ALLOWED_AXIOMS)} beyond the allowed ones')
    print(f'axioms of {total} theorems in {len(FLOORS)} modules: checked', flush=True)


def run_variants(lake, work, failed):
    """Each variant on the built copy: `lean` on the changed file against the built imports."""
    kinds = {}
    for module, name, before, after in VARIANTS:
        began = time.time()
        path = work / file_of(module).relative_to(PROOFS)
        original = path.read_text(encoding='utf-8')
        if original.count(before) != 1:
            failed.append(f'variant {name}: no longer matches uniquely')
            print(f'variant {name}: NO MATCH', flush=True)
            continue
        path.write_text(original.replace(before, after), encoding='utf-8')
        try:
            result = run([lake, 'env', 'lean', '-DwarningAsError=true', str(path)], work, 900)
        finally:
            path.write_text(original, encoding='utf-8')
        out = result.stdout + result.stderr
        if result.returncode == 0:
            failed.append(f'variant {name} was not rejected')
            print(f'variant {name}: NOT REJECTED', flush=True)
            continue
        kind, first = rejection(out)
        kinds[kind] = kinds.get(kind, 0) + 1
        print(f'variant {name}: rejected ({kind}, {time.time() - began:.0f} s)\n  {first[:160]}',
              flush=True)
        if kind not in ('proof failure', 'kernel says false'):
            failed.append(f'variant {name}: rejected only by {kind}')
    print(f'{len(VARIANTS)} variants; rejections by kind: {dict(sorted(kinds.items()))}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--lake', default=lake_default())
    args = parser.parse_args()
    failed = []
    began = time.time()
    modules = list(FLOORS) + ALSO_BUILT
    for module in modules:
        path = file_of(module)
        if not path.is_file():
            failed.append(f'{module}: no file {path}')
        elif FORBIDDEN.search(code_only(path.read_text(encoding='utf-8'))):
            failed.append(f'{module}: a forbidden proof escape')
    if failed:
        print('\n'.join(f'FAIL {line}' for line in failed))
        return 1
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp) / 'proofs'
        shutil.copytree(PROOFS, work, ignore=shutil.ignore_patterns('.lake'))
        step = time.time()
        built = run([args.lake, 'build', '--wfail', *modules], work, 1700)
        output = built.stdout + built.stderr
        print(f'lake build of {len(modules)} modules with their imports: '
              f'{"PASS" if built.returncode == 0 else "FAIL"} in {time.time() - step:.0f} s',
              flush=True)
        if built.returncode != 0 or 'sorryAx' in output or 'declaration uses' in output:
            failed.append(f'build:\n{output}')
        else:
            step = time.time()
            check_axioms(args.lake, work, failed)
            print(f'axioms: {time.time() - step:.0f} s', flush=True)
            step = time.time()
            run_variants(args.lake, work, failed)
            print(f'variants: {time.time() - step:.0f} s', flush=True)
    for line in failed:
        print(f'FAIL {line}')
    print(f'check_lean_search: {"FAIL" if failed else "PASS"} in {time.time() - began:.0f} s')
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main())
