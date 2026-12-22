#!/usr/bin/env python3
"""Check the view safety proofs in proofs/Talia/View, on the core
(proofs/Talia/Core.lean).

    check_lean_view.py [--lean LEAN]

1. Each file builds with warnings as errors, and no file holds a proof escape.
2. `#print axioms` of each listed theorem shows only propext, Quot.sound and Classical.choice.
3. Each false variant (a condition dropped or weakened, or a changed model) makes Lean reject
   a file.

It reads no Talia code and runs no Talia engine.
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
# Paths under proofs/Talia, in the order of their imports. Core.lean is checked by
# check_lean_talia.py; it is built here because the view files import it.
ORDER = ['Core.lean', 'View/Layout.lean', 'View/Route.lean', 'View/Model.lean', 'View/Soundness.lean', 'View/Examples.lean',
         'View/StepChecks.lean', 'View.lean', 'View/Axioms.lean']
SCANNED = [name for name in ORDER if name.startswith('View')]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b')
THEOREM_COUNT = 122

# A weaker condition or a changed model: Lean must reject a file.
VARIANTS = [
    ('R1 dropped', 'View/Soundness.lean',
     '  ∀ s t, V s = V t → Agree viewVars s t', '  True'),
    ('R2 without the init part', 'View/Soundness.lean',
     '(∀ i j, M.init i → M.init j → Agree constVars i j)', 'True'),
    ('R2 without the no-write part', 'View/Soundness.lean',
     '(∀ s l v, constVars v → M.enabled s l → M.succ s l v = s v) ∧', 'True ∧'),
    ('R3 without the temporal step atoms', 'View/Soundness.lean',
     "    (∀ s t l s' t' τ, Agree sh s t → Agree sh s' t' →\n"
     "      M.stepProp s l s' τ = M.stepProp t l t' τ) ∧", '    True ∧'),
    ('R3 without the step invariants', 'View/Soundness.lean',
     "    (∀ s t l s' t' τ, Agree sh s t → Agree sh s' t' →\n"
     "      M.stepInv s l s' τ = M.stepInv t l t' τ) ∧", '    True ∧'),
    ('R3 without the reads of a tested action', 'View/Soundness.lean',
     '    (∀ a s t, Agree sh s t → (M.testGuard a s ↔ M.testGuard a t) ∧\n'
     '      ∀ v, M.testWrite a s v = M.testWrite a t v) ∧', '    True ∧'),
    ('R3 with a tested action that writes a hidden variable', 'View/Soundness.lean',
     '    (∀ a s v, ¬ sh v → M.testWrite a s v = none)', '    True'),
    ('R4 without the guards', 'View/Soundness.lean',
     '  ∀ s t l, Agree sh s t → (M.enabled s l ↔ M.enabled t l) ∧\n'
     '    (M.enabled s l → M.err s l = M.err t l ∧ ∀ v, M.write s l v = M.write t l v)\n\n/-- R5',
     '  ∀ s t l, Agree sh s t → True ∧\n'
     '    (M.enabled s l → M.err s l = M.err t l ∧ ∀ v, M.write s l v = M.write t l v)\n\n/-- R5'),
    ('R4 without the written values', 'View/Soundness.lean',
     '    (M.enabled s l → M.err s l = M.err t l ∧ ∀ v, M.write s l v = M.write t l v)\n\n/-- R5',
     '    (M.enabled s l → M.err s l = M.err t l)\n\n/-- R5'),
    ('R5 without the state constraint', 'View/Soundness.lean',
     '(∀ s t, Agree sh s t → M.cons s = M.cons t) ∧', 'True ∧'),
    ('R7 dropped', 'View/Soundness.lean',
     '  ∀ s l v, ¬ sh v → M.enabled s l → M.succ s l v = s v\n\n/-- The spec has no step',
     '  True\n\n/-- The spec has no step'),
    ('the safety theorem without R7 for a step invariant', 'View/Soundness.lean',
     '(hinv : NoStepInv M ∨ R7 M (Shown vv cv)) (hcons : NoTestInCons M ∨ R7 M (Shown vv cv)) :\n'
     '    M.safetyGraph.SafeKey',
     '(hinv : True) (hcons : NoTestInCons M ∨ R7 M (Shown vv cv)) :\n    M.safetyGraph.SafeKey'),
    ('the safety theorem without R7 for an action constraint that names an action',
     'View/Soundness.lean',
     '(hinv : NoStepInv M ∨ R7 M (Shown vv cv)) (hcons : NoTestInCons M ∨ R7 M (Shown vv cv)) :\n'
     '    M.safetyGraph.SafeKey',
     '(hinv : NoStepInv M ∨ R7 M (Shown vv cv)) (hcons : True) :\n    M.safetyGraph.SafeKey'),
    ('R7w enough for a step invariant that names an action', 'View/Soundness.lean',
     '(NoTestInInv M ∧ R7w M (Shown vv cv))', '(True ∧ R7w M (Shown vv cv))'),
    ('R7w dropped for a step invariant that names no action', 'View/Soundness.lean',
     '(NoTestInInv M ∧ R7w M (Shown vv cv))', '(NoTestInInv M ∧ True)'),
    ('R8 dropped', 'View/Soundness.lean', '  ∀ v, ¬ sh v → ∀ x, M.ty v x', '  True'),
    ('a stopped node keyed by its view value', 'View/Model.lean',
     '  | true => .inr n', '  | true => .inl (V n.1)'),
    ('a step check read on every step', 'View/Model.lean',
     '  stepCheck j := (∃ v, s v ≠ M.succ s l v) ∧\n', '  stepCheck j := True ∧\n'),
    ('an action test that does not read the frame of its action', 'View/Model.lean',
     '  M.testGuard a s ∧ ∀ v, t v = (M.testWrite a s v).getD (s v)',
     '  M.testGuard a s ∧ ∀ v w, M.testWrite a s v = some w → t v = w'),
    ('a search that does not close the successors', 'View/Model.lean',
     "  step_closed : ∀ g ∈ K, ∀ e t, G.step g e t → ∃ g' ∈ K, key g' = key t\n", ''),
    ('a swap check that misses a swap that lowers the count by one', 'View/Layout.lean',
     '      decide (L.besideIn s before after (swapAt (L.slot s) j) < now)).map fun j => (s, j)',
     '      decide (L.besideIn s before after (swapAt (L.slot s) j) + 1 < now)).map fun j => (s, j)'),
    ('a state item that may name a state that the diagram does not have', 'View/Layout.lean',
     '  | .state i => i < D.states ∧ ∀ j\', j\' < L.items.length', '  | .state i => (i < D.states ∨ True) ∧ ∀ j\', j\' < L.items.length'),
    ('a return that need not go back in the slots', 'View/Layout.lean',
     '1 ≤ L.lanes.getD k 0 ∧ GoesBack L f t)', '1 ≤ L.lanes.getD k 0 ∧ (GoesBack L f t ∨ True))'),
    ('a straight check that accepts a slanted run', 'View/Route.lean',
     '!decide (∀ s ∈ segs (W.line i), level s ∨ upright s)', '!decide (∀ s ∈ segs (W.line i), level s ∨ upright s ∨ True)'),
    ('a check of states that counts the frame points and the start dot as states', 'View/Route.lean',
     'decide (W.Blocks i n) && !decide', 'true && !decide'),
    ('a label check that skips the label of the next arrow', 'View/Route.lean',
     'fun j => labelHit W k j)', 'fun j => labelHit W k j && decide (j ≠ k + 1))'),
    ('a distance check that looks at upright runs only', 'View/Route.lean',
     '0 < overlap s.1.1 s.2.1 s\'.1.1 s\'.2.1 ∧ gap s.1.2 s\'.1.2 < d', 'False'),
    ('a check of the ends of a side that ignores the next turn', 'View/Route.lean',
     'then .fin (W.mnr p2) else .fin port', 'then .fin port else .fin port'),
    ('a forward arrow that may leave on the near side', 'View/Route.lean',
     '(r.out.side = W.far ∨ r.out.side = .f) ∧', '(r.out.side = W.far ∨ r.out.side = .f ∨ r.out.side = .l) ∧'),
    ('a check of bends that allows fewer bends than the recorded least', 'View/Route.lean',
     '!decide (drawnChanges W (W.route k) = (W.route k).least + splitJogs (W.route k))',
     '!decide (drawnChanges W (W.route k) ≤ (W.route k).least + splitJogs (W.route k))'),
    ('a check of lanes that skips spans with a shared end', 'View/Route.lean',
     'b.1 ≤ a.1 ∧ a.2 ≤ b.2 ∧ a ≠ b', 'b.1 < a.1 ∧ a.2 < b.2'),
    ('a check of returns that asks at most one crossing where the spans interleave', 'View/Route.lean',
     'crossings (W.route a).points (W.route b).points = 1)', 'crossings (W.route a).points (W.route b).points ≤ 1)'),
    ('a check of the drawing that forgets the limit of its size', 'View/Route.lean',
     '(if W.size.1 ≤ sizeMax ∧ W.size.2 ≤ sizeMax then [] else [.size])', '([] : List Outside)'),
    ('a distance check that asks nothing where the repair did not finish', 'View/Route.lean',
     'decide (i < j) && !decide (∀ s ∈ segs (W.line i), ∀ s\' ∈ segs (W.line j), ¬ Close sp.least s s\')',
     'decide (i < j) && decide (W.unrepaired = 0) && !decide (∀ s ∈ segs (W.line i), ∀ s\' ∈ segs (W.line j), ¬ Close sp.least s s\')'),
    ('a check of shared stretches that asks it only where the repair finished', 'View/Route.lean',
     'decide (i < j) && !decide (∀ s ∈ segs (W.line i), ∀ s\' ∈ segs (W.line j), ¬ Close 1 s s\')',
     'decide (i < j) && decide (W.unrepaired = 0) && !decide (∀ s ∈ segs (W.line i), ∀ s\' ∈ segs (W.line j), ¬ Close 1 s s\')'),
    ('a check of states that ignores the start dot', 'View/Route.lean',
     '  W.isState n ∨ (W.kinds.getD n .frame = .dot ∧', '  W.isState n ∨ (False ∧'),
    ('a check of one line that lets a run fold back over the run before it', 'View/Route.lean',
     '  ¬ Close 1 (runAt W i a) (runAt W i b) ∧ (a + 1 < b →', '  True ∧ (a + 1 < b →'),
    ('a route whose ends need not lie on its nodes', 'View/Route.lean',
     '(∀ s ∈ segs r.points, s.1 ≠ s.2) ∧ EndsOn (W.node f) r.out.side (W.node t) r.into.side r.points ∧',
     '(∀ s ∈ segs r.points, s.1 ≠ s.2) ∧'),
    ('a check of label boxes that ignores the states', 'View/Route.lean',
     '  | some b => W.isState m → ¬ boxesMeet b (W.node m)', '  | some _ => True'),
    ('a check of the knobs that accepts any lane', 'View/Route.lean',
     '[(80, 3200), (80, 360), (100, 220), (120, 260), (60, 260), (40, 240),',
     '[(80, 3200), (80, 360), (100, 220), (120, 260), (60, 260), (-1000, 1000),'),
    ('a distance read from the knob without the floor', 'View/Route.lean',
     'def Spacing.least (sp : Spacing) : Int := max distanceFloor (min sp.lane sp.between)',
     'def Spacing.least (sp : Spacing) : Int := min sp.lane sp.between'),
    ('a route whose second end may be at another state', 'View/Route.lean',
     'r.out.state = f ∧ r.into.state = t ∧', 'r.out.state = f ∧'),
    ('an enumeration of the orders that misses the order with the new item first', 'View/Layout.lean',
     '  | b :: l => (a :: b :: l) :: (insertions a l).map (b :: ·)',
     '  | b :: l => (insertions a l).map (b :: ·)'),
    ('the R1 model with the view x', 'View/Examples.lean',
     'def v1 : (Var2 → Nat) → Nat := fun s => s .x % 2', 'def v1 : (Var2 → Nat) → Nat := fun s => s .x'),
]


def run_lean(lean, build, args, cwd, timeout=1800):
    env = {'LEAN_PATH': str(build), 'PATH': '/usr/bin:/bin'}
    return subprocess.run([lean, *args], cwd=cwd, capture_output=True, text=True,
                          timeout=timeout, env=env, encoding='utf-8')


def code_only(text):
    """The text without comments, for the escape scan."""
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*', '', text)


def build_all(lean, folder, build):
    """Build each file in order; the first failure, or None. Also the output of Axioms.lean."""
    output = ''
    for name in ORDER:
        olean = build / 'Talia' / Path(name).with_suffix('.olean')
        olean.parent.mkdir(parents=True, exist_ok=True)
        result = run_lean(lean, build, ['-DwarningAsError=true', '-o', str(olean),
                                        f'Talia/{name}'], folder)
        if result.returncode != 0 or 'sorryAx' in result.stdout:
            return name, result.stdout + result.stderr
        output = result.stdout
    return None, output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=lean_default(ROOT))
    args = parser.parse_args()
    failed = []
    for name in SCANNED:
        if FORBIDDEN.search(code_only((SOURCE / name).read_text(encoding='utf-8'))):
            failed.append(f'{name}: a forbidden proof escape')
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        work = temp / 'main'
        shutil.copytree(SOURCE, work / 'Talia')
        build = temp / 'build'
        build.mkdir()
        bad, output = build_all(args.lean, work, build)
        print(f'proofs: {"PASS" if bad is None else "FAIL in " + bad}')
        if bad is not None:
            failed.append(f'build {bad}: {output}')
        else:
            used = set(re.findall(r'[A-Za-z_.]+', ' '.join(re.findall(r'\[(.*?)\]', output))))
            count = output.count('depends on axioms') + output.count('does not depend on any axioms')
            print(f'axioms of {count} theorems: {sorted(used)}')
            if used - ALLOWED_AXIOMS or 'sorryAx' in output or count != THEOREM_COUNT:
                failed.append(f'axioms: {output}')
        for name, file, before, after in VARIANTS:
            folder = temp / re.sub(r'\W+', '-', name)
            shutil.copytree(SOURCE, folder / 'Talia')
            text = (folder / 'Talia' / file).read_text(encoding='utf-8')
            if text.count(before) != 1:
                failed.append(f'variant {name}: no longer matches uniquely')
                print(f'variant {name}: NO MATCH')
                continue
            (folder / 'Talia' / file).write_text(text.replace(before, after), encoding='utf-8')
            variant_build = folder / '.build'
            variant_build.mkdir()
            bad, _ = build_all(args.lean, folder, variant_build)
            print(f'variant {name}: {"rejected in " + bad if bad else "NOT REJECTED"}')
            if bad is None:
                failed.append(f'variant {name} was not rejected')
    for line in failed:
        print(f'FAIL {line}')
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main())
