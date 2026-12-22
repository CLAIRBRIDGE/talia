#!/usr/bin/env python3
"""Check the Talia proof library in proofs/Talia.

    check_lean_talia.py [--lean LEAN]
    check_lean_talia.py [--lean LEAN] --group GROUP [--shard K/N] [--build DIR | --save-build DIR]

1. Each file builds with warnings as errors, and no file holds a proof escape.
2. `#print axioms` of each listed theorem shows only propext, Quot.sound and Classical.choice.
3. Each false variant (a definition or an assumption changed) makes Lean reject a file, and
   the rejection is a failing proof or a `decide` that computes false. A variant that only a
   lint or a timeout rejects FAILS: neither is evidence that the statement is false.

`--group` runs the variants of one group (`library`, `ref`, `flatten`, `stage`, `trace`; `base`
runs no variant); `--shard K/N` runs the variants of the group whose place in it is K - 1
modulo N. Parts 1 and 2 run in each such call, unless `--build DIR` gives the build of an
earlier call of parts 1 and 2 of the same sources. `--save-build DIR` keeps the build of parts 1
and 2 in DIR (a new folder) for such later calls; `--group base --save-build DIR` builds the
library once for all groups. `--heavy-gate DIR` (a folder of `slot-*` files) makes each
compile of a file of HEAVY_FILES in a variant wait for a free slot, so that calls run at once
hold no more such compiles than there are slots (scripts/testing/select_tests.ts sets it).

HEAVY_FILES are the files whose compile under a variant can take far more memory than the
others: the kernel evaluates `decide +kernel` of the reference on a changed definition. Measured
2026-11-28 with Lean 4.24 (one compile each; `-j1` gave the same peak): six `Ref/Inst.lean`
variants took 9.5 to 17.7 GiB in Ref/OnCheck.lean (closure_concrete 17.7 GiB, 114 s); the base
compile of the file takes 0.7 GiB, and no other compile took more than 4.2 GiB. HEAVY_GROUPS
holds those variants (all six are in `ref`); its shards come first in UNITS.

With no `--group`, the call runs parts 1 and 2 once, then each unit of UNITS (a group, or a
shard of one) as its own call with that build, in sequence, and reports each unit with its
time. Each unit stays under about 12 minutes (measured 2026-11-16 on the 9950X3D: ref 1/2
7.3 min, ref 2/2 6.7 min, stage 4.1 min, flatten 3.8 min, library 0.8 min, trace under 0.1
min; parts 1 and 2 1.7 min, which a call of one unit adds); the whole sequence took 24.4
minutes. A unit that grows past 12 minutes is split into more shards in UNITS. The whole
sequence is near the 30-minute timebox: run the units as separate calls when it grows. (Those
times are of the units of 2026-11-16; on 2026-11-28 the units were cut into smaller shards for
the parallel run of scripts/testing/select_tests.ts.)

It reads no Talia code and runs no Talia engine.
"""

import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.native_tools import lean_default

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'proofs/Talia'
ORDER = ['Core.lean', 'MapValues.lean', 'SymbolicContext.lean',
         'Frame.lean', 'Instance.lean', 'Assert.lean', 'Alone.lean', 'Enabled.lean',
         'Scope.lean', 'ModelValues.lean', 'Lasso.lean', 'Verdict.lean', 'TemporalRead.lean',
         'MapForm.lean', 'AloneCheck.lean', 'AssertDomain.lean', 'NestedAssert.lean', 'ReachTraces.lean',
         'ScopeStable.lean', 'WriterFrame.lean', 'Ref/Syntax.lean', 'Ref/Sem.lean', 'Ref/Inst.lean',
         'Ref/Theorems.lean', 'Ref/OnCheck.lean', 'Ref/Flatten.lean', 'Ref/Agree.lean',
         'Ref/Temporal.lean', 'Ref/Correct.lean', 'Ref/Lookup.lean',
         'Ref/Link.lean', 'Ref/Stage1.lean', 'Ref/Bad.lean', 'Ref/Reading.lean', 'Ref/Frame.lean',
         'Ref/Graph.lean', 'Ref/Unreachable.lean', 'Ref/Steps.lean', 'Ref/Act.lean', 'Ref/Props.lean', 'Ref/Init.lean', 'Ref/System.lean',
         'Ref/Review.lean', 'Ref/Range.lean', 'Ref/Jobs.lean', 'Ref/Depth.lean', 'Ref/DepthS1.lean',
         'Ref/DepthRun.lean', 'Ref/ActDepth.lean', 'Ref/Parts.lean', 'Ref/Units.lean',
         'Ref/Stage2.lean', 'Ref/Walk.lean', 'Ref/WalkTerm.lean', 'Ref/Stage2Props.lean',
         'Ref/EntryAct.lean', 'Ref/Named.lean', 'Ref/ActO.lean', 'Ref/Owner.lean', 'Ref/OwnerAct.lean', 'Ref/Stage2Jobs.lean',
         'Ref/TemporalBad.lean', 'Ref/TemporalCheck.lean', 'Ref/TraceCheck.lean', 'Ref/Select.lean', 'Ref/Values.lean', 'Ref/ReadRules.lean',
         'Ref/Maps.lean', 'Ref/Fuel.lean', 'Ref/FuelRun.lean', 'Ref/MapBody.lean', 'Ref/MapValue.lean',
         'FiniteKeys.lean', 'FixedMap.lean', 'FixedDomain.lean', 'FixedDomainBatch.lean',
         'ContextDefinitions.lean', 'ContextPlaces.lean', 'EncoderSimplifications.lean', 'TupleKeys.lean', 'SetKeys.lean', 'MappedAssertBounded.lean', 'InductiveFrame.lean', 'ValueProducers.lean', 'ApalacheFixedKeys.lean', 'SetCovers.lean', 'SetCoverJobs.lean', 'JointCovers.lean', 'Ref/LiteralC3.lean',
         'Ref/MapInit.lean', 'Search/SlotBloom.lean',
         'Search/CanonicalKey.lean', 'Search/FlatTable.lean', 'Search/LiveSearch.lean',
         'Search/LiveToday.lean', 'Search/LiveRoot.lean', 'Search/LiveLasso.lean', 'Axioms.lean']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|partial)\b')
THEOREM_COUNT = 2205

# A definition or an assumption changed: Lean must reject a file.
VARIANTS = [
    ('the value-only written form with a list that may hold a key outside the refinement (map_refines_value_only)',
     'SetKeys.lean', '    (listed : ∀ k, k ∈ keys ↔ keyOk k) (valueOk : V → Prop) (sizeCheck : Prop) :',
     '    (listed : ∀ k, keyOk k → k ∈ keys) (valueOk : V → Prop) (sizeCheck : Prop) :'),
    ('a subset list without the empty set (subset_members_mem, subset_members_nil)',
     'SetKeys.lean', '  | [] => [[]]\n', '  | [] => []\n'),
    ('a subset list that misses one subset (filter_mem_subsets_of, subset_members_mem)',
     'SetKeys.lean', '  | a :: as => subsetsOf as ++ (subsetsOf as).map (a :: ·)',
     '  | a :: as => subsetsOf as ++ ((subsetsOf as).map (a :: ·)).tail'),
    ('a tuple key product with one part\'s list cut short (pair_members_mem, tuple_map_refines)',
     'TupleKeys.lean', '  xs.flatMap fun a => ys.map (a, ·)', '  xs.flatMap fun a => ys.tail.map (a, ·)'),
    ('a tuple key product with its two parts in the wrong order (pair_range_map_refines)',
     'TupleKeys.lean', '      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers (rangeMembers lo₁ hi₁) (rangeMembers lo₂ hi₂)) ∧',
     '      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers (rangeMembers lo₂ hi₂) (rangeMembers lo₁ hi₁)) ∧'),
    ('a range member list cut short by one (range_members_mem, range_refinement_written)',
     'FiniteKeys.lean', '  (List.range (hi - lo + 1).toNat).map (fun i : Nat => lo + (i : Int))',
     '  (List.range (hi - lo).toNat).map (fun i : Nat => lo + (i : Int))'),
    ('a range refinement written without its domain equality (range_refinement_written)',
     'FiniteKeys.lean', '      dom = restrictArray dom (rangeMembers lo hi) ∧\n        ∀ m ∈ rangeMembers lo hi, dom m = true → (lo ≤ m ∧ m ≤ hi) ∧ p m := by',
     '        ∀ m ∈ rangeMembers lo hi, dom m = true → (lo ≤ m ∧ m ≤ hi) ∧ p m := by'),
    ('a failure step that never fires (flaggedPre_iff)',
     'Assert.lean', '((∃ y, M.step p.1 y ∧ ¬ Q p.1 y) ∧ q.1 = p.1 ∧ q.2 = true)',
     '((∃ y, M.step p.1 y ∧ ¬ Q p.1 y ∧ False) ∧ q.1 = p.1 ∧ q.2 = true)'),
    ('a bounded assert query that counts the stutter path as a step (step_query_iff)',
     'MappedAssertBounded.lean', '  ∃ act ∈ (p v.auxiliary).actions, ¬ failure act ∧ act.id ≠ 0 ∧ v.selector d = act.id ∧',
     '  ∃ act ∈ (p v.auxiliary).actions, ¬ failure act ∧ (act.id ≠ 0 ∨ True) ∧ v.selector d = act.id ∧'),
    ('a bounded assert query that reads the failure paths of other asserts as steps (step_query_iff)',
     'MappedAssertBounded.lean', '  ∃ act ∈ (p v.auxiliary).actions, ¬ failure act ∧ act.id ≠ 0 ∧ v.selector d = act.id ∧',
     '  ∃ act ∈ (p v.auxiliary).actions, (¬ failure act ∨ True) ∧ act.id ≠ 0 ∧ v.selector d = act.id ∧'),
    ('an every-step job that skips a step that changes no state (stepJob_misses_stutter, flagged_iff)',
     'Core.lean', 'def Sys.labelled {α : Type} (M : Sys α) : LSys α Unit := ⟨M.init, fun x _ y => M.step x y⟩',
     'def Sys.labelled {α : Type} (M : Sys α) : LSys α Unit := ⟨M.init, fun x _ y => M.step x y ∧ x ≠ y⟩'),
    ('an assert flag that a failing step does not set (flagged_iff)',
     'Assert.lean', '(q.2 = true ↔ (p.2 = true ∨ ¬ Q p.1 q.1))', '(q.2 = true ↔ (p.2 = true ∨ (¬ Q p.1 q.1 ∧ False)))'),
    ('initial writes that need not be typed (base_from_checks, inductive_holds_from_checks)',
     'InductiveFrame.lean', '  ∀ b ∈ p.paths, p.guard b → ¬ initError b → typed (p.written b)',
     '  ∀ b ∈ p.paths, p.guard b → ¬ initError b → (typed (p.written b) ∨ True)'),
    ('a map agreement that ignores the domain (rowCover_of_agree, JointPlan.covers_prefix)',
     'JointCovers.lean', '  a.dom = b.dom ∧ ∀ k, a.dom k = true → a.value k = b.value k',
     '  (a.dom = b.dom ∨ True) ∧ ∀ k, a.dom k = true → a.value k = b.value k'),
    ('a first-occurrence test that does not record the values seen (first_nodup, first_count_size, first_fold_eq)',
     'ValueProducers.lean', '  | (b, k) :: rest => (b && !seen k, k) :: firstFrom (if b then upd seen k true else seen) rest',
     '  | (b, k) :: rest => (b && !seen k, k) :: firstFrom (if b then seen else seen) rest'),
    ('a step frame that forgets the type assertion of state 0 (frame_answer_iff, inductive_holds_sound)',
     'InductiveFrame.lean', '  typed (v.state 0) ∧ (p v.auxiliary).stepAssertion (v.selector 0) (v.state 0) (v.state 1) ∧',
     '  (typed (v.state 0) ∨ True) ∧ (p v.auxiliary).stepAssertion (v.selector 0) (v.state 0) (v.state 1) ∧'),
    ('an insert whose cover forgets the inserted term (SetExpr.cover_sound, step_cover, plan_covers)',
     'SetCovers.lean', '  | _, _, @SetExpr.insert _ _ _ e x => e.cover.map (x :: ·)',
     '  | _, _, @SetExpr.insert _ _ _ e _ => e.cover'),
    ('a join of paths that keeps the cover of one path only (step_cover, plan_covers)',
     'SetCovers.lean', '    | some ce, some rest => some (ce ++ rest)', '    | some ce, some rest => some (ce ++ rest.take 0)'),
    ('a value hole that reads its argument outside its scope (reads_on_guarded, plugWrite_assertion_iff)',
     'ContextPlaces.lean', '  ∀ s f g, (∀ b, scope s b → f b = g b) → around f s = around g s',
     '  ∀ s f g, (∃ b, scope s b ∧ f b = g b) → around f s = around g s'),
    ('a guard per item that need not imply membership (pair_forall_iff, pair_sites_error_iff)',
     'EncoderSimplifications.lean', '  (∀ i ∈ items, i.1 → dom i.2 = true) ∧ ∀ k,', '  (∀ i ∈ items, i.1 → True) ∧ ∀ k,'),
    ('a check that passes on one reachable state only (withCheckFlag_reach_iff, apalache_direct_forms)',
     'ApalacheFixedKeys.lean', '    ¬ failState x.1 ∧ ∀ a ∈ p.actions, ¬ failStep a x.1',
     '    ¬ failState x.1 ∧ ∃ a ∈ p.actions, ¬ failStep a x.1'),
    ('a direct form that agrees with the checked form in the initial states only (rewriteActions_step_iff)',
     'ContextPlaces.lean', '    ∀ s, p.system.toSys.Reach s → ((f a).guard s ↔ a.guard s) ∧ (f a).next s = a.next s',
     '    ∀ s, p.system.toSys.init s → ((f a).guard s ↔ a.guard s) ∧ (f a).next s = a.next s'),
    ('a term that is closed at one valuation only (closed_range_site_iff, drop_valid_range_site)',
     'ContextPlaces.lean', '  ∀ x, scope x → term x = value', '  ∃ x, scope x ∧ term x = value'),
    ('a rewrite scope that no path meets (onPath_of_context, ContextPlace.context_iff)',
     'ContextPlaces.lean', '  (p v.auxiliary).pathAssertions depth v.state v.selector\n',
     '  (p v.auxiliary).pathAssertions depth v.state v.selector ∧ False\n'),
    ('a range evaluator that agrees in one direction only (closed_range_site_iff)',
     'EncoderSimplifications.lean', '  fits = true ↔ inRange value', '  fits = true → inRange value'),
    ('a written-out guard that need not mean membership (written_forall_iff, written_exists_iff)',
     'EncoderSimplifications.lean', '  MapValue.Covers dom items ∧ ∀ k ∈ items, guard k ↔ dom k = true',
     '  MapValue.Covers dom items ∧ ∀ k ∈ items, dom k = true → guard k'),
    ('a written-out error site without the guard of its member (written_sites_error_iff)',
     'EncoderSimplifications.lean',
     '  items.flatMap fun t => (body t).map fun c x => (active x ∧ guard x (t x)) ∧ c x (t x)',
     '  items.flatMap fun t => (body t).map fun c x => (active x ∧ (guard x (t x) ∨ True)) ∧ c x (t x)'),
    ('finite keys are only an upper bound', 'MapValues.lean',
     '  ∀ k, dom k = true ↔ k ∈ keys', '  ∀ k, dom k = true → k ∈ keys'),
    ('an enabled init path need not produce the initial state', 'SymbolicContext.lean',
     '  guard p ∧ s = written p', '  guard p ∧ (s = written p → True)'),
    ('the frame dropped', 'Core.lean',
     '  obs y = obs x ∨ P (obs x) (obs y)', '  P (obs x) (obs y)'),
    ('a step job that checks a step that changes nothing', 'Core.lean',
     '  ∀ x y, M.Reach x → M.step x y → x ≠ y → Q x y', '  ∀ x y, M.Reach x → M.step x y → Q x y'),
    ('R without its initial states', 'Core.lean',
     '  (∀ x, M.init x → C.init (obs x)) ∧\n  (∀ x y, M.Reach x',
     '  True ∧\n  (∀ x y, M.Reach x'),
    ('R without its steps', 'Core.lean',
     '  (∀ x y, M.Reach x → M.step x y → obs y = obs x ∨ C.step (obs x) (obs y))',
     '  True'),
    ('reach with one witness for some index', 'Core.lean',
     '  ∀ i, ReachJob M (fun x => r (x.1 i))', '  ∃ i, ReachJob M (fun x => r (x.1 i))'),
    ('an empty index set that has an index', 'Core.lean',
     'def EmptyIndex (D : Type) : Prop := D → False', 'def EmptyIndex (D : Type) : Prop := D → True'),
    ('a mapped step that fits without the rest of the action', 'Core.lean',
     'a.before k s ∧ a.rest k s t', 'a.before k s ∧ (a.rest k s t ∨ True)'),
    ('the identity mapping without RestEnabled (identity_mapping_iff)', 'Assert.lean',
     '(a : Action K S) (hE : RestEnabled a)\n', '(a : Action K S) (hE : RestEnabled a ∨ True)\n'),
    ('T2 without a starting entry', 'Instance.lean',
     '(hI : Independent M C entry) (hD : FiniteIndex D) (i0 : D) (hE : EntryStarts entry)\n'
     '    (P : S → Prop) : csInv M P ↔ StateJob C P',
     '(hI : Independent M C entry) (hD : FiniteIndex D) (i0 : D) (hE : True)\n'
     '    (P : S → Prop) : csInv M P ↔ StateJob C P'),
    ('a linked entry without its link', 'Instance.lean',
     '(∀ j, j ≠ i → y.1 j = x.1 j ∧ x.1 j = 0)', '(∀ j, j ≠ i → y.1 j = x.1 j)'),
    ('a guarded entry without its guard', 'Instance.lean',
     '  step x y := y.1 false = x.1 false + 1 ∧ y.1 true = x.1 true',
     '  step x y := ∃ i, y.1 i = x.1 i + 1 ∧ ∀ j, j ≠ i → y.1 j = x.1 j'),
    # The variants of the decision proof. Each variant names the theorems it breaks.
    ('a found deadlock outranks the job\'s own counterexample (inv_found_stays)',
     'Verdict.lean',
     '  if ∃ x, f.seen x ∧ ¬ Q x then .counterexample\n  else if f.deadlock then .deadlock else .holds',
     '  if f.deadlock then .deadlock\n  else if ∃ x, f.seen x ∧ ¬ Q x then .counterexample else .holds'),
    ('a search that may see an unreachable state (inv_found_final)', 'Verdict.lean',
     '  (∀ x, f.seen x → M.Reach x) ∧\n', '  True ∧\n'),
    ('an expanded state without all its steps (deadlock_found_real)', 'Verdict.lean',
     '  (∀ x y, f.expanded x → M.step x y → f.edge x y)\n', '  True\n'),
    ('a step verdict that counts a step that changes nothing (step_found_final)',
     'Verdict.lean', 'f.edge x y ∧ x ≠ y ∧ ¬ Q x y then', 'f.edge x y ∧ ¬ Q x y then'),
    ('a reach witness read on expanded states (reach_found_final)', 'Verdict.lean',
     '  if ∃ x, f.seen x ∧ r x then .witness', '  if ∃ x, f.expanded x ∧ r x then .witness'),
    ('the stopped search saw state 3 (holds_can_change, unreachable_can_change)',
     'Verdict.lean', 'def atStart : Search Nat := ⟨fun x => x = 0,',
     'def atStart : Search Nat := ⟨fun x => x = 0 ∨ x = 3,'),
    ('the stopped search did not expand the deadlock 1 (deadlock_can_change)',
     'Verdict.lean', '    fun x => x = 0 ∨ x = 1⟩', '    fun x => x = 0⟩'),
    ('a guard that does not cover the relation (enabledSubst_A, fair_A_sound)',
     'Enabled.lean', 'def GuardCovers (a : MappedAction S) : Prop := ∀ s t, a.rel s t → a.guard s',
     'def GuardCovers (a : MappedAction S) : Prop := ∀ s t, a.guard s → a.rel s t'),
    ('option B without the step of the entry (A_not_B, fair_B_false_holds)', 'Enabled.lean',
     '  ∃ y, M.step x y ∧ a.rel (m x) (m y)\n', '  ∃ y, (M.step x y ∨ True) ∧ a.rel (m x) (m y)\n'),
    ('option A read as TLA+ ENABLED (A_not_subst, fair_A_stricter)', 'Enabled.lean',
     'def enabledA (m : α → S) (a : MappedAction S) (x : α) : Prop := a.guard (m x)',
     'def enabledA (m : α → S) (a : MappedAction S) (x : α) : Prop :=\n  a.guard (m x) ∧ ∃ y, a.rel (m x) (m y)'),
    ('A implies TLA+ ENABLED without MapOnto (enabledA_subst)', 'Enabled.lean',
     '    (hO : MapOnto m a) (x : α)', '    (hO : True) (x : α)'),
    ('WF read with a larger enabled set is weaker (WF_antitone)', 'Enabled.lean',
     '    (h : ∀ x, en1 x → en2 x) (hw : WF en2 tk σ)', '    (h : ∀ x, en2 x → en1 x) (hw : WF en2 tk σ)'),
    ('A equals B without StepsRealize (enabledA_iff_B)', 'Enabled.lean',
     '  ∀ x, M.Reach x → a.guard (m x) → ∃ y, M.step x y ∧ a.rel (m x) (m y)',
     '  ∀ x, M.Reach x → a.guard (m x) → True'),
    ('a step of the model need not start in a reachable cell state (alone_step_iff)',
     'Alone.lean', 'obs x ≠ obs y → C.Reach (obs x) ∧ C.step (obs x) (obs y)',
     'obs x ≠ obs y → C.step (obs x) (obs y)'),
    ('MappedReach without reachability in the cell (alone_inv_iff, alone_reach_iff)',
     'Core.lean', '  ∀ x, M.Reach x → C.Reach (obs x)', '  ∀ x, M.Reach x → C.Reach (obs x) ∨ True'),
    ('the condition read on every state, not on the reachable ones (alone_inv_iff)',
     'Alone.lean', '(∀ P, StateJob C P → StateJob M (fun x => P (obs x))) ↔ MappedReach M C obs',
     '(∀ P, StateJob C P → StateJob M (fun x => P (obs x))) ↔ ∀ x, C.Reach (obs x)'),
    ('the entry calls inc only (outside_call)', 'Alone.lean',
     'def callsReset : Sys Nat := incOrReset', 'def callsReset : Sys Nat := incOnly'),
    ('today\'s rule reads every file of the model (resolveA_ni)', 'Scope.lean',
     '  pickA (p.decl f n) (fun g => p.loads f g ∧ p.decl g n) (bi n)\n',
     '  pickA (p.decl f n) (fun g => p.loads f g ∧ p.decl g n) (bi n ∧ ¬ ∃ g, p.decl g n)\n'),
    ('agreement on the file alone, not on the files it loads (agree_inputs)',
     'Scope.lean', '  ∀ g, Star p.loads f g → p.decl g = q.decl g', '  ∀ g, g = f → p.decl g = q.decl g'),
    ('the entry-side refusal reads a file that the entry does not load (meaningB6entry_ni)',
     'Scope.lean', 'p.decl f n ∧ bi n ∧ Star p.loads f g ∧ g ≠ f', 'p.decl f n ∧ bi n ∧ True ∧ g ≠ f'),
    ('the cell-side error reads only loaded files (resolveB6_breaks)', 'Scope.lean',
     '(bi n ∧ ¬ ∃ g, p.decl g n)\n\n', '(bi n ∧ ¬ ∃ g, p.loads f g ∧ p.decl g n)\n\n'),
    ('option B puts loaded names before built-ins (d5_both_pass)', 'Scope.lean',
     '  if own then .own else if bi then .builtin\n  else if h : ∃ g, cand g then .loaded (Classical.choose h) else .error',
     '  if own then .own else if h : ∃ g, cand g then .loaded (Classical.choose h)\n  else if bi then .builtin else .error'),
    ('sets that share a value may get two enums (group_eq, group_mem)', 'ModelValues.lean',
     '  ∀ i j v, mem i v → mem j v → grp i = grp j', '  ∀ i j v, mem i v → mem j v → grp i = grp j ∨ True'),
    ('two values may share a constructor name (group_eq)', 'ModelValues.lean',
     'def NamesApart (ctor : V → C) : Prop := ∀ v w, ctor v = ctor w → v = w',
     'def NamesApart (ctor : V → C) : Prop := ∀ v w, ctor v = ctor w → True'),
    ('two enums compare as unequal instead of a refusal (per_set_changes)', 'ModelValues.lean',
     '  if a.1 = b.1 then some (decide (a.2 = b.2)) else none',
     '  if a.1 = b.1 then some (decide (a.2 = b.2)) else some false'),
    ('a key that two states may share (lasso_least_unique, engines_agree)', 'Lasso.lean',
     'def KeyInjective (key : S → Nat) : Prop := ∀ s t, key s = key t → s = t',
     'def KeyInjective (key : S → Nat) : Prop := ∀ s t, key s = key t → True'),
    ('an order that ignores the states (lasso_least_unique)', 'Lasso.lean',
     '          lexLe ((a.pre ++ a.cyc).map key) ((b.pre ++ b.cyc).map key))))',
     '          (a.pre ++ a.cyc).map key = (a.pre ++ a.cyc).map key)))'),
    ('the empty list is above every list (lasso_least, lex_least)', 'Lasso.lean',
     '  | [], _ => True\n', '  | [], _ => False\n'),
    ('a strict order on equal keys (same_key_two_least)', 'Lasso.lean',
     '  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLe as bs)',
     '  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLe as bs ∧ False)'),
    # More variants of the second decision proof. Each variant names the theorems it breaks.
    ('the framed reading without the frame (read_order, D22_framed_vacuous)',
     'TemporalRead.lean',
     'abbrev framedStep (P : β → β → Prop) (s t : β) : Prop := t = s ∨ P s t',
     'abbrev framedStep (P : β → β → Prop) (s t : β) : Prop := P s t'),
    ('the angle reading without the change (read_order, angle_needs_change)',
     'TemporalRead.lean',
     'abbrev angleStep (P : β → β → Prop) (s t : β) : Prop := t ≠ s ∧ P s t',
     'abbrev angleStep (P : β → β → Prop) (s t : β) : Prop := P s t'),
    ('the cell to the instance without FairTransfers (D22_of_cell)', 'TemporalRead.lean',
     '    (hF : FairTransfers M obs fairM fairC) (T : (Nat → β) → Prop)',
     '    (hF : True) (T : (Nat → β) → Prop)'),
    ('the instance to the cell without RunsLift (D22_to_cell)', 'TemporalRead.lean',
     '{fairC : (Nat → β) → Prop} (hL : RunsLift M C obs fairM fairC) (T : (Nat → β) → Prop)',
     '{fairC : (Nat → β) → Prop} (hL : True) (T : (Nat → β) → Prop)'),
    ('a framed read under eventually (pol_stretch, D22_polarity)', 'TemporalRead.lean',
     '  | .eventually a, _, τ, i => ∃ j, i ≤ j ∧ a.pol Mode.angle τ j',
     '  | .eventually a, _, τ, i => ∃ j, i ≤ j ∧ a.pol Mode.framed τ j'),
    ('an angle read under always (pol_stretch, D22_polarity)', 'TemporalRead.lean',
     '  | .always a, _, τ, i => ∀ j, i ≤ j → a.pol Mode.framed τ j',
     '  | .always a, _, τ, i => ∀ j, i ≤ j → a.pol Mode.angle τ j'),
    ('a stretch that may repeat a state for ever (Stretch.next_inc, D22_polarity)',
     'TemporalRead.lean', '  moves : ∀ j, ∃ n, f j < f (j + n)', '  moves : ∀ j, ∃ n, f j ≤ f (j + n)'),
    ('a read outside every operator counts as closed (pol_stretch, D22_polarity)',
     'TemporalRead.lean', '  | .act _ => False', '  | .act _ => True'),
    ('a part of the scope of a bound step value read on the state alone (BF.subst_raw, '
     'BF.pol_subst)', 'TemporalRead.lean',
     '  | .st q => .act (fun s t => q (v s t) s)', '  | .st q => .st (fun s => q (v s s) s)'),
    ('an entry that may call a.inc (aIdle_still, D22_other_instance, D22_needs_fair)',
     'TemporalRead.lean', '  step x y := y.1 = x.1 ∧ y.2 = x.2 + 1',
     '  step x y := (y.1 = x.1 ∨ y.1 = x.1 + 1) ∧ y.2 = x.2 + 1'),
    ('a safety read framed equals the step job that also checks a step that changes '
     'nothing (D22_always_framed_iff)', 'TemporalRead.lean',
     '      StepJob M (framed obs P) := by', '      StepJob M (fun x y => P (obs x) (obs y)) := by'),
    ('the form without distinct coordinates (M1_onto, M3_guard_is_enabled)', 'MapForm.lean',
     '  distinct : ∀ a b, c a = c b → a = b\n', '  distinct : ∀ a b, c a = c b → True\n'),
    ('the form without the type condition (M1_onto)', 'MapForm.lean',
     '  fits : ∀ a v, aty a v → ty (c a) v', '  fits : ∀ a v, aty a v → True'),
    ('M1 for an action that is not typed (M1_onto)', 'MapForm.lean',
     '(act : MappedAction (A → Val)) (hT : Typed aty act) :\n    MapOnto',
     '(act : MappedAction (A → Val)) (hT : True) :\n    MapOnto'),
    ('the guard equals ENABLED without GuardCovers (M3_guard_is_enabled)', 'MapForm.lean',
     '(hTight : GuardTight act) (hCov : GuardCovers act)', '(hTight : GuardTight act) (hCov : True)'),
    ('a concrete type that holds the abstract values (M1_needs_type)', 'MapForm.lean',
     '(ty := fun (_ : Unit) (v : Nat) => v ≤ 0)', '(ty := fun (_ : Unit) (v : Nat) => v ≤ 1)'),
    ('the mapping n = x in the place of n = 2 * x (M2_double)', 'MapForm.lean',
     '¬ MapOnto (fun x : Nat => 2 * x) incNat', '¬ MapOnto (fun x : Nat => 1 * x) incNat'),
    ('the check compares the pairs alone (S1_refines, S1_carry)', 'AloneCheck.lean',
     '  ∀ a k x, calls a k x → c.takes (obs x) a k',
     '  ∀ a k x, calls a k x → c.takes (obs x) a k ∨ ∃ s, c.takes s a k'),
    ('S1 without OnlyThroughCalls (S1_refines)', 'AloneCheck.lean',
     '(hI : InitsAgree M c obs) (hO : OnlyThroughCalls M c obs calls)\n'
     '    (hW : CallsWithinStep c obs calls) : RefinesObs M c.alone obs',
     '(hI : InitsAgree M c obs) (hO : True)\n'
     '    (hW : CallsWithinStep c obs calls) : RefinesObs M c.alone obs'),
    ('S1 without equal initial states (S1_refines)', 'AloneCheck.lean',
     '  ∀ x, M.init x → c.init (obs x)', '  ∀ x, M.init x → c.init (obs x) ∨ True'),
    ('the entry calls inc only (S3_outside_action)', 'AloneCheck.lean',
     'fun s t => ∃ a k, resetCell.rel a k s t⟩', 'fun s t => ∃ a k, a = false ∧ resetCell.rel a k s t⟩'),
    ('a step block without its guard (S3_step_guard)', 'AloneCheck.lean',
     'fun _ _ s t => t = s + 1, fun s _ _ => s < 1⟩', 'fun _ _ s t => t = s + 1, fun _ _ _ => True⟩'),
    ('the entry calls go(2) (S3_outside_value)', 'AloneCheck.lean',
     'def callsSeven : Sys Nat := ⟨fun s => s = 0, fun _ t => t = 7⟩',
     'def callsSeven : Sys Nat := ⟨fun s => s = 0, fun _ t => t = 2⟩'),
    # The constraint check: a result of the module alone under its constraint (AloneCheck.lean).
    ('C: the search expands a node that the constraint stops (C2_broken, keeps_refines)',
     'AloneCheck.lean', '    fun x y => x.2 ∧ C.step x.1 y.1 ∧', '    fun x y => C.step x.1 y.1 ∧'),
    ('C: the observation without the state constraint (keeps_refines, C1_carry)', 'AloneCheck.lean',
     '  (∀ x, M.Reach x → con (obs x)) ∧\n', '  (∀ x, M.Reach x → con (obs x) ∨ True) ∧\n'),
    ('C: the observation without the action constraint (keeps_refines, C1_carry)', 'AloneCheck.lean',
     '    (∀ x y, M.Reach x → M.step x y → obs x ≠ obs y → act (obs x) (obs y))\n',
     '    (∀ x y, M.Reach x → M.step x y → obs x ≠ obs y → act (obs x) (obs y) ∨ True)\n'),
    ('C: C1_indexed without the observation at each index', 'AloneCheck.lean',
     '    (hK : ∀ i, KeepsConstraint M (at_ i) con act) :', '    (hK : True) :'),
    ('C: a constraint that lets the cell alone reach 4 (C2_broken)', 'AloneCheck.lean',
     '      StateJob (incCell.alone.constrain (fun n => n < 3) (fun _ _ => True))',
     '      StateJob (incCell.alone.constrain (fun n => n < 4) (fun _ _ => True))'),
    ('a step block that calls go(2) too (D21_all_values_stricter, D21_B_stricter)',
     'AssertDomain.lean', 'fun _ _ k => k = 1⟩',
     'fun _ _ k => k = 1 ∨ k = 2⟩'),
    ('an action through an inner instance that may change the rest of the outer state (at_rest_changed, assertMapped_at)',
     'NestedAssert.lean', '    fun k x y => a.rest k (at_ j x) (at_ j y) ∧ (∀ i, i ≠ j → y.1 i = x.1 i) ∧ y.2 = x.2⟩',
     '    fun k x y => a.rest k (at_ j x) (at_ j y) ∧ ((∀ i, i ≠ j → y.1 i = x.1 i) ∧ y.2 = x.2 ∨ True)⟩'),
    ('the free case without the action of the cell being the asserted action (D21_A_free)',
     'AssertDomain.lean', '(hrel : c.Runs go a)', '(hrel : True)'),
    ('a retained entry checked at a deeper depth than the question (checked_in_order_iff)',
     'MappedAssertBounded.lean', '    ∃ m ≤ n, ¬ ∃ v : SymbolicValuation S Aux, SymbolicContext p m [] pre v ∧ e v',
     '    ∃ m ≤ n + 1, ¬ ∃ v : SymbolicValuation S Aux, SymbolicContext p m [] pre v ∧ e v'),
    ('option A equals plain without RestEnabledAt (D21_A_free, D21_A_free_exact)',
     'AssertDomain.lean', '(hE : RestEnabledAt c.alone (c.calls go) a) :', '(hE : True) :'),
    ('option A gives plain without StepsCover (D21_A_to_cell)', 'AssertDomain.lean',
     '(hC : StepsCover M c.alone obs (c.calls go) a) (h : assertMapped M obs (c.calls go) a)',
     '(hC : True) (h : assertMapped M obs (c.calls go) a)'),
    ('plain gives option A without MappedReach (D21_A_of_cell)', 'AssertDomain.lean',
     '{a : Action K S} (hR : MappedReach M c.alone obs) (h : assertPlain c.alone (c.calls go) a)',
     '{a : Action K S} (hR : True) (h : assertPlain c.alone (c.calls go) a)'),
    ('a step block that may call a value outside the range (D21_B_implies_A, D21_B_eq_A)',
     'AssertDomain.lean',
     '(hsub : ∀ s k, calls s k → range k)\n    (h : assertMapped M obs (fun _ k => range k) a)',
     '(hsub : True)\n    (h : assertMapped M obs (fun _ k => range k) a)'),
    ('the mapped job reads every value of the type, not the calls (D21_all_values_stricter, fewer_calls)',
     'Core.lean',
     '  ∀ x y k, M.Reach x → M.step x y → calls (obs x) k → a.fits k (obs x) (obs y) → a.cond k (obs x)',
     '  ∀ x y k, M.Reach x → M.step x y → (calls (obs x) k ∨ True) → a.fits k (obs x) (obs y) → a.cond k (obs x)'),
    ('a bounded mapped term that drops the call (mapped_terms_iff)', 'MappedAssertBounded.lean',
     '    (fun _ => [fun v k => calls (obs (v.state d)) k ∧ a.fits k',
     '    (fun _ => [fun v k => (calls (obs (v.state d)) k ∨ True) ∧ a.fits k'),
    ('a trace that need not start in an initial state (witness_sound, D20_certificate)',
     'ReachTraces.lean', 'Prop := M.init x0 ∧ stepsOk M x0 l', 'Prop := True ∧ stepsOk M x0 l'),
    ('a trace whose steps are not checked (steps_star, witness_sound)', 'ReachTraces.lean',
     '  | x, y :: l => M.step x y ∧ stepsOk M y l', '  | x, y :: l => (M.step x y ∨ True) ∧ stepsOk M y l'),
    ('the witness read on the first state (witness_sound)', 'ReachTraces.lean',
     '  IsTrace M x0 l ∧ Q (lastOf x0 l)', '  IsTrace M x0 l ∧ Q x0'),
    ('a single trace that serves one index (D20_no_single_trace)', 'ReachTraces.lean',
     '∀ i : Bool, ∃ s, s ∈ x0 :: l ∧ s.1 i = 1', '∃ i : Bool, ∃ s, s ∈ x0 :: l ∧ s.1 i = 1'),
    ('one trace for some index (D20_certificate)', 'ReachTraces.lean',
     '        ∀ i, WitnessTrace M (fun x => r (x.1 i)) (w i).1 (w i).2 := by',
     '        ∃ i, WitnessTrace M (fun x => r (x.1 i)) (w i).1 (w i).2 := by'),
    ('NoSilentChange also for a call that was an error (useB_no_silent_change, '
     'useC2_no_silent_change)', 'ScopeStable.lean',
     'Gains p q f → res p f n ≠ .error → res q f n = res p f n ∨ res q f n = .error',
     'Gains p q f → True → res q f n = res p f n ∨ res q f n = .error'),
    ('a gain that may change a use line (gains_star, useC2_no_silent_change)',
     'ScopeStable.lean', '  star : q.star = p.star\n', '  star : True\n'),
    ('a named import of a name that the file does not declare (gains_named)',
     'ScopeStable.lean', '  namedOk : ∀ g n, p.named f g n → p.decl g n', '  namedOk : ∀ g n, p.named f g n → True'),
    ('option C2 where use * brings a name of a built-in (ruleC2_amb, useC2_no_silent_ignore)',
     'ScopeStable.lean',
     '  else if bi then (if ∃ g, sc g then .error else .builtin) else pickOne sc',
     '  else if bi then (if ∃ g, sc g then pickOne sc else .builtin) else pickOne sc'),
    ('option A with the built-in first (ruleA_cand, useA_silent_change)', 'ScopeStable.lean',
     '  if own then .own else if ∃ g, cand g then pickOne cand else if bi then .builtin else .error',
     '  if own then .own else if bi then .builtin else if ∃ g, cand g then pickOne cand else .error'),
    ('option B with the loaded name first (ruleB_bi, useB_silent_ignore)', 'ScopeStable.lean',
     '  if own then .own else if bi then .builtin else pickOne cand',
     '  if own then .own else if ∃ g, cand g then pickOne cand else if bi then .builtin else .error'),
    ('option C1 refuses only a file that calls the name (useC1_no_silent_ignore, c1_breaks_noncaller)',
     'ScopeStable.lean', '  ∃ g n, p.star f g ∧ p.decl g n ∧ bi n\n',
     '  ∃ g n, p.star f g ∧ p.decl g n ∧ bi n ∧ p.calls f n\n'),
    ('option B at the entry without its refusal (d6B_body_dependent)', 'ScopeStable.lean',
     '  validA6 bi p f ∧ ¬ RefusedB6 bi p f', '  validA6 bi p f ∧ ¬ False'),
    ('two models that differ in their declarations too (d6A_body_independent)',
     'ScopeStable.lean', '  p.decl = q.decl ∧ p.loads = q.loads ∧ p.calls f = q.calls f',
     '  True ∧ p.loads = q.loads ∧ p.calls f = q.calls f'),
    # The frame of the writer. Each variant names the theorems it breaks.
    ('W4 with the two readings equal on model 1 (W4_readings_differ; false by W4_model1)',
     'WriterFrame.lean',
     '      ¬ declarerReading Prod.snd p2 m (fun i => (xRun i).2) 0) ∧\n    (¬ writerReading',
     '      declarerReading Prod.snd p2 m (fun i => (xRun i).2) 0) ∧\n    (¬ writerReading'),
    ('the declarer reading with the frame of the writer (W1_declarer_is_pol, W4_model1)',
     'WriterFrame.lean',
     'def declarerReading (c : ω → γ) (φ : TF γ) (m : Mode) (τ : Nat → ω) (i : Nat) : Prop :=\n'
     '  (φ.lift c).polAt c m τ i',
     'def declarerReading (c : ω → γ) (φ : TF γ) (m : Mode) (τ : Nat → ω) (i : Nat) : Prop :=\n'
     '  (φ.lift c).polAt (fun s => s) m τ i'),
    ('W5 without ChangesWith (W5_agree; false by W5_needs_condition)', 'WriterFrame.lean',
     'theorem W5_agree (c : ω → γ) (τ : Nat → ω) (h : ChangesWith c τ) (φ : TF γ) :',
     'theorem W5_agree (c : ω → γ) (τ : Nat → ω) (h : True) (φ : TF γ) :'),
    ('W2 with the frame of the instance in place of the whole model (W2_entry_model; false by '
     'W2_instance_frame_differs)', 'WriterFrame.lean',
     '    (TF.eventually (TF.always (TF.act aGo))).polAt (fun x => x) m σ 0 ↔',
     '    (TF.eventually (TF.always (TF.act aGo))).polAt Prod.fst m σ 0 ↔'),
    # The reference for a module and for `inst`. Each variant names the theorems it breaks.
    ('the declaration before the binder: the lookup of the language '
     '(bound_scope_first; then binder_check, evalRef_rename, alpha_let)', 'Ref/Sem.lean',
     '  | .scopeFirst => sc.lookup x\n', '  | .scopeFirst => if D.declared x then none else sc.lookup x\n'),
    ('a step that leaves the frame unchanged is read framed under eventually too (atom_is_readAt)',
     'Ref/Sem.lean', '  if b = a then pure (decide (m.rd (fun _ _ => False) a b))',
     '  if b = a then pure (decide (Mode.framed.rd (fun _ _ => False) a b))'),
    ('a negation that keeps the reading (not_atom_is_neg)', 'Ref/Sem.lean',
     '    let v ← a.rd (swapMode m) s t\n', '    let v ← a.rd m s t\n'),
    ('alpha with a new name that occurs in the scope (alpha_let; the proof needs it in ren_conditions)',
     'Ref/Theorems.lean',
     'theorem alpha_let (D : Decls) (n : Nat) (sc : Scope) (s t : St) (x y : String) (v b : Term)\n'
     '    (hy : b.mentions y = false) (hy\' : b.binds y = false) :',
     'theorem alpha_let (D : Decls) (n : Nat) (sc : Scope) (s t : St) (x y : String) (v b : Term)\n'
     '    (hy : True) (hy\' : b.binds y = false) :'),
    ('resolution agrees with a binder named like a declaration (resolution_agrees)', 'Ref/Theorems.lean',
     '    (h : ∀ z, tm.binds z = true → D.declared z = false) :\n'
     '    eval .declFirst D n [] s t tm = eval .scopeFirst D n [] s t tm :=',
     '    (h : True) :\n'
     '    eval .declFirst D n [] s t tm = eval .scopeFirst D n [] s t tm :='),
    ('a primed name that reads the binder (evalRef_rename)', 'Ref/Sem.lean',
     '  if path.isEmpty && !primed then\n    match bound o D sc x with',
     '  if path.isEmpty then\n    match bound o D sc x with'),
    # The rewrite proof: the model of the rewrite of the checker. Fault 5 , "the faulty rewrite satisfies the theorem of stage
    # S1 on a state invariant", is no variant: Lean rejected it only by a timeout. The proved theorem
    # `bad_scope_refuted` (Ref/Bad.lean) carries the fact: the statement of stage S1 is false for the faulty rewrite.
    ('a walk of step_names that does not know the bound names (stepT_s1)', 'Ref/Flatten.lean',
     'primed || (path.isEmpty && !(scp && bs.contains x) && steps.contains x)',
     'primed || (path.isEmpty && !(scp && bs.contains x && false) && steps.contains x)'),
    ('a rename of the copy that does not know the bound names (evalRef_sim)', 'Ref/Flatten.lean',
     '    if path.isEmpty && !primed && bs.contains x then .ref [] x false else r.ref path x primed',
     '    if path.isEmpty && !primed && bs.contains x && false then .ref [] x false else r.ref path x primed'),
    ('no check that the new name of a binder is no name of the flat file (flatten_copy)',
     'Ref/Flatten.lean',
     '        pl.file.binders.all (fun b => !flat.allNames.contains (bName ds b))) &&',
     '        pl.file.binders.all (fun b => !flat.allNames.contains (bName ds b) || true)) &&'),
    ('a binder pass that renames a use under a prime (evalRef_sim)', 'Ref/Flatten.lean',
     '    if path.isEmpty && !primed && bs.contains x then .ref [] (β x) false',
     '    if path.isEmpty && bs.contains x then .ref [] (β x) primed'),
    ('a step invariant with the frame per step formula, not around its body (declared_step)',
     'Ref/Inst.lean',
     '      .atom (frame w n c) (fun s t => (reading w n c [] pr.body).rd .framed s t)\n'
     '    else reading w n c [] pr.body',
     '      reading w n c [] pr.body\n    else reading w n c [] pr.body'),
    # The second fault of the reference (fifth part): an invariant of the owner that reads `a.P`.
    ('the name of a formula of the owner read as one step formula with the frame of the owner '
     '(declared_formula)', 'Ref/Inst.lean',
     '        .or (.atom (frame w n c) (fun _ _ => pure false)) (reading w n c [] pr.body)\n',
     '        .atom (frame w n c) (fun s t => (reading w n c [] pr.body).rd .framed s t)\n'),
    # The rewrite proof, second part: the whole theorem of stage S1 (s1_check).
    ('a step invariant of an instance with the frame as a conjunct: unchanged && P '
     '(instProp_step, prop_copy)', 'Ref/Flatten.lean',
     '    { p with body := .bin .or (unchOf states) p.body }',
     '    { p with body := .bin .and (unchOf states) p.body }'),
    ('the init of the flat file without the init of the instances (init_s1)', 'Ref/Flatten.lean',
     "  let inits := (e1.init.getD []) ++ parts.flatMap (fun f => f.init.getD [])",
     "  let inits := (e1.init.getD [])"),
    # The rewrite proof, third part: the statement review. Three wrong variants of `flatten` against
    # `s1_check`: the rename of a state, the frame, the init. "Rejected" means that a proof on
    # the way to `s1_check` fails; it is no proof that the statement is false for the variant.
    ('the rename of a state: a write of the copy keeps the name of the template (flatten_copy)',
     'Ref/Flatten.lean',
     '    target := fun x => flatName a x }',
     '    target := fun x => x }'),
    ('the rename of a state: a primed read of the copy loses its prime (flatten_copy)',
     'Ref/Flatten.lean',
     '          if ds.contains x then .ref [] (flatName a x) primed\n'
     '          else .refuse s!"flatten: unknown name {x} in the module of {a}"',
     '          if ds.contains x then .ref [] (flatName a x) (primed && false)\n'
     '          else .refuse s!"flatten: unknown name {x} in the module of {a}"'),
    ('the frame of a step invariant over the first state of the copy only (instProp_step)',
     'Ref/Flatten.lean',
     '    { p with body := .bin .or (unchOf states) p.body }',
     '    { p with body := .bin .or (unchOf (states.take 1)) p.body }'),
    ('the init of an instance with the names of the template (init_s1)', 'Ref/Flatten.lean',
     '    init := m1.init.map (flStmts r [])\n',
     '    init := m1.init\n'),
    # The variant that the theorem did not see before a term of the entry could read `a.n`.
    ('the rename of the owner: a read a.n of the entry keeps the name n (flatten_copy)',
     'Ref/Flatten.lean',
     '          if ds.contains x then .ref [] (flatName seg.name x) primed\n',
     '          if ds.contains x then .ref [] x primed\n'),
    ('the range of a state of an instance dropped in the flat file (inst_states, range_s1)',
     'Ref/Flatten.lean',
     '      { name := flatName a d.name, range := d.range.map (fun rg => (rg.1.fl r [], rg.2.fl r [])), kind := d.kind })\n',
     '      { name := flatName a d.name, range := none, kind := d.kind })\n'),
    # The rewrite proof, fourth part: the repair of the agreement.
    ('the flat project is the forged one: its file carries the text of a depth failure '
     '(refusals_flat)', 'Ref/Flatten.lean',
     '    refusals := refusals }\n',
     '    refusals := "a term is too deep" :: refusals }\n'),
    ('each flat property of an instance that is no temporal property gets the kind refused with the text '
     'of a depth failure', 'Ref/Flatten.lean',
     '        let q := frameProp steps states p\n'
     '        { name := flatName a q.name, kind := q.kind, body := q.body.fl r [],',
     '        let q := frameProp steps states p\n'
     '        { name := flatName a q.name, kind := .refused "a term is too deep", body := q.body.fl r [],'),
    ('the refusal of a file is thrown as its bare text, so a text can be a depth failure '
     '(forged_model)', 'Ref/Inst.lean',
     '  | r :: _ => throw s!"refused: {r}"\n  | [] => pure ()\n  let lay',
     '  | r :: _ => throw r\n  | [] => pure ()\n  let lay'),
    ('the verdict of a depth failure is a refusal with its text (refusal_deep)', 'Ref/Inst.lean',
     '  if deepMsgs.contains e then .depth\n', '  if false then .depth\n'),
    ('a depth failure with the front of a refusal (carried_not_depth)', 'Ref/Sem.lean',
     '  ["depth: a term is too deep", "depth: the names are too deep",',
     '  ["refused: a term is too deep", "depth: the names are too deep",'),
    ('jobs_by (s1_jobs, s2_state_jobs) without the fact that the flat model is no failure for depth',
     'Ref/Jobs.lean',
     'NoDeep (checkModel p budget) → NoDeep (checkModel q budget) →\n',
     'NoDeep (checkModel p budget) → True →\n'),
    ('jobs_by (s1_jobs, s2_state_jobs) without the check on the names of the jobs', 'Ref/Jobs.lean',
     'stageRange e plans = true → stageNames e plans = true →\n        ∀ budget,\n',
     'stageRange e plans = true → True →\n        ∀ budget,\n'),
    ('units_s1 without the check on the fair lines (fair_match)', 'Ref/Units.lean',
     'stageS1Full e plans = true → stageFair e plans = true → ∀ budget m m\',',
     'stageS1Full e plans = true → True → ∀ budget m m\','),
    ('the fair line of a plain instance keeps its path in the flat file (flat_fairs)',
     'Ref/Flatten.lean',
     '      | [⟨a, none⟩] => { path := [], name := flatName a f.name, args := f.args }\n      | _ => f) }',
     '      | [⟨_, none⟩] => f\n      | _ => f) }'),
    ('the strict agreement of two verdicts permits the verdict for depth on the flat side '
     '(depth_not_strict)', 'Ref/Jobs.lean',
     "def VAgreeS (v v' : Verdict) : Prop := v = v' ∨ (∃ r r', v = .refused r ∧ v' = .refused r')",
     "def VAgreeS (v v' : Verdict) : Prop :=\n  v = v' ∨ (∃ r r', v = .refused r ∧ v' = .refused r') ∨ v' = .depth"),
    # The temporal walk proof: stage S2, the walk of a temporal property. The first six: the faulty walk gives the reading of the
    # reference on the lasso of the fault model.
    ('fault 1: the walk with no rule for a binder of a step value gives the reading of the reference (good1)', 'Ref/TemporalBad.lean',
     '    onCyc (flatRd (flatten (projAB cell1)) "a__l5" .angle) = onCyc (refRd cell1 "a" "l5" .angle) ∧',
     '    onCyc (flatRd (flattenWith true bad1 (projAB cell1)) "a__l5" .angle) = onCyc (refRd cell1 "a" "l5" .angle) ∧'),
    ('fault 2: the walk that gives a temporal property of the instance no reading gives the reading of the reference (good2)', 'Ref/TemporalBad.lean',
     '    onCyc (flatRd (flatten (projAB cell2)) "a__idle" .angle) =',
     '    onCyc (flatRd (flattenWith true bad2 (projAB cell2)) "a__idle" .angle) ='),
    ('fault 3: the walk that reads a test of an action over the whole model gives the reading of the reference (good3)', 'Ref/TemporalBad.lean',
     '    onCyc (flatRd (flatten (projAB cell3)) "a__k2" .angle) =',
     '    onCyc (flatRd (flattenWith true bad3 (projAB cell3)) "a__k2" .angle) ='),
    ('fault 4: the walk that frames a bound name as a test of an action gives the reading of the reference (good4)', 'Ref/TemporalBad.lean',
     '    onCyc (flatRd (flatten (projAB cell4)) "a__s1" .angle) =',
     '    onCyc (flatRd (flattenWith true bad4 (projAB cell4)) "a__s1" .angle) ='),
    ('fault 6: the walk with no binder pass gives the reading of the reference (good6)', 'Ref/TemporalBad.lean',
     '    onCyc (flatRd (flatten (projAB cell6)) "b__k1" .angle) = onCyc (refRd cell6 "b" "k1" .angle) ∧',
     '    onCyc (flatRd (flattenWith true bad6 (projAB cell6)) "b__k1" .angle) = onCyc (refRd cell6 "b" "k1" .angle) ∧'),
    ('fault 9: the walk that leaves a read by name under eventually framed gives the reading of the reference (good9)', 'Ref/TemporalBad.lean',
     '    onCyc (flatRd (flatten (projAB cell2)) "a__often" .angle) =',
     '    onCyc (flatRd (flattenWith true bad9 (projAB cell2)) "a__often" .angle) ='),
    ('a step formula at an angle place read as "unchanged or F"', 'Ref/Flatten.lean',
     '    if ev != neg then .bin .and (.un .not (W.frameAt bs u)) tm else .bin .or (W.frameAt bs u) tm',
     '    if ev == neg then .bin .and (.un .not (W.frameAt bs u)) tm else .bin .or (W.frameAt bs u) tm'),
    ('a read by name at an angle place that stays the framed declaration (the general lemma: tw_name; '
     'before the eleventh part only good9, by the kernel on one lasso)', 'Ref/Flatten.lean',
     '            if ev != neg && W.sw.angle then',
     '            if ev != neg && W.sw.angle && false then'),
    ('a quantifier whose domain reads a step, read part by part', 'Ref/Flatten.lean',
     '      if W.unch.isSome && W.sw.binder && W.readsStep bs dom then',
     '      if W.unch.isSome && W.sw.binder && W.readsStep bs dom && false then'),
    ('a negation that keeps the place of the walk', 'Ref/Flatten.lean',
     "      let a' ← tw W n inside bs ev (!neg) a\n      pure (.un .not a')",
     "      let a' ← tw W n inside bs ev neg a\n      pure (.un .not a')"),
    # The rewrite proof, sixth part: `closure` as a structural recursion; the kernel evaluates `check` of a concrete project.
    ('a template that takes in the module of an instance (closure_concrete)', 'Ref/Inst.lean',
     '    if !names.contains u.file && !targets.contains u.file then',
     '    if !names.contains u.file && (!targets.contains u.file || true) then'),
    ('a static test of a formula of the owner that never sees a read through an instance '
     '(owner_static, owner_check)', 'Ref/Inst.lean',
     '            if instAt files (path.map (·.name)) then\n              primT p fs [] pr.body',
     '            if false then\n              primT p fs [] pr.body'),
    # The rewrite proof, seventh part: stage S2, first part: a temporal property that reads no step.
    ('a walk that gives a frame to a formula that reads no step (tw_state: the walk keeps such a formula)',
     'Ref/Flatten.lean',
     '      if !firstRead W.reads bs tm && W.readsStep bs tm then pure (W.stepFormula bs ev neg tm)\n'
     '      else pure tm\n    let sides',
     '      if !firstRead W.reads bs tm then pure (W.stepFormula bs ev neg tm)\n'
     '      else pure tm\n    let sides'),
    ('s2_state_jobs without the check on the fair lines (units_s1)', 'Ref/Stage2Jobs.lean',
     '        stageFair e plans = true → depthS1 e plans = true → depthS2 e plans = true →\n',
     '        True → depthS1 e plans = true → depthS2 e plans = true →\n'),
    # The rewrite proof, ninth part: stage S2, second part: a temporal property that reads a primed value. The faulty walks
    # against the GENERAL lemma `tw_reading`: the lemma reads the walk through `WalkS1` (`walk_copy` proves it for the
    # walk of the checker).
    ('fault 1 against the general lemma: the walk with no rule for a binder of a step value has '
     'what tw_reading needs (walk_copy)', 'Ref/Stage2Props.lean',
     '    WalkS1 (copyTW true {} (bpFile pl.file)) (copyCtx e pl) (instPass pl) pl.inst.name := by',
     '    WalkS1 (copyTW true { binder := false } (bpFile pl.file)) (copyCtx e pl) (instPass pl) '
     'pl.inst.name := by'),
    ('fault 6 against the general lemma: the walk with no binder pass has what tw_reading '
     'needs (walk_copy)', 'Ref/Stage2Props.lean',
     '    WalkS1 (copyTW true {} (bpFile pl.file)) (copyCtx e pl) (instPass pl) pl.inst.name := by',
     '    WalkS1 (copyTW true { binders := false } pl.file) (copyCtx e pl)\n'
     '      { instPass pl with β := id } pl.inst.name := by'),
    ('fault 2 against the general lemma: a formula of the instance with no walk has the '
     'reading of the reference at each place (tw_reading)', 'Ref/WalkTerm.lean',
     '      ∃ T, theWalk W k inside ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)) = .ok T ∧',
     '      ∃ T, noWalk W k inside ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)) = .ok T ∧'),
    # The rewrite proof, tenth part: stage S2, third part: a test of an action of the own module by name.
    ('fault 3 against the general lemma: the walk that does not read a test of an action as a '
     'step formula has what tw_reading needs (walk_copy)', 'Ref/Stage2Props.lean',
     '    WalkS1 (copyTW true {} (bpFile pl.file)) (copyCtx e pl) (instPass pl) pl.inst.name := by',
     '    WalkS1 (copyTW true { acts := false } (bpFile pl.file)) (copyCtx e pl) (instPass pl) '
     'pl.inst.name := by'),
    ('fault 4 against the general lemma: the walk that does not know the bound names reads '
     'a step where the reference does, also for a binder with the name of an action (stepT_x)',
     'Ref/Act.lean',
     '      stepT true acts (bs.map β) (tm.bp β bs) = tm.stepC c bs := by',
     '      stepT false acts (bs.map β) (tm.bp β bs) = tm.stepC c bs := by'),
    ('exec_sim2 with the flat run started on the path of the copy, not on its image: the writes of the '
     'path keep the names of the copy (act_read_sim reads the flat paths)', 'Ref/Act.lean',
     "        (exec w' n' (flatCtx fs) (mapSc π.β sc)\n          (flStmts π.r (keys (mapSc π.β sc)) "
     "(bpStmts π.β (keys sc) stmts)) s (mapPart p)) := by\n  intro n\n  induction n with\n  | zero =>\n"
     "    intro n' c π _ stmts sc s p _ _ _",
     "        (exec w' n' (flatCtx fs) (mapSc π.β sc)\n          (flStmts π.r (keys (mapSc π.β sc)) "
     "(bpStmts π.β (keys sc) stmts)) s p) := by\n  intro n\n  induction n with\n  | zero =>\n"
     "    intro n' c π _ stmts sc s p _ _ _"),
    ('a step formula in the shape always is refused on the two sides, also when it is no step formula '
     'by the reference (verdictOf_step_refused)', 'Ref/Stage2Jobs.lean',
     '    (verdictOf m (.temporal sh) true goalStep rf rfg).isRef = true := by',
     '    (verdictOf m (.temporal sh) false goalStep rf rfg).isRef = true := by'),
    ('the depth twin of a test of an action with no cost of the action: a context that reads actions '
     'by name is safe from the depth 4 on (known_safeA)', 'Ref/ActDepth.lean',
     '    SafeN (refWorld p e plans) c (okX c π.oki) (costMax e plans + 4) := by',
     '    SafeN (refWorld p e plans) c (okX c π.oki) 4 := by'),
    # The rewrite proof, eleventh part: stage S2, fourth part: a read of a step invariant of the own template by name.
    ('fault 9 against the general lemma: the walk that leaves a read by name at an angle '
     'place framed has what tw_named needs of the names (names_copy)', 'Ref/Named.lean',
     '    NameS (copyTW true {} (bpFile pl.file)) [flatOf true {} p e plans] (copyCtx e pl)\n'
     '      (instPass pl) pl.inst.name := by',
     '    NameS (copyTW true { angle := false } (bpFile pl.file)) [flatOf true {} p e plans] '
     '(copyCtx e pl)\n      (instPass pl) pl.inst.name := by'),
    ('the reading of the name of a step invariant is its declaration from the depth 1 on: at the depth 1 '
     'it is a refusal (reading_inv)', 'Ref/Named.lean',
     '    (hp : primT w.proj c.files [] pr.body = true) :\n'
     '    reading w (n + 1 + 1) c [] (.ref [] x false) = declared w (n + 1) c pr := by',
     '    (hp : primT w.proj c.files [] pr.body = true) :\n'
     '    reading w (n + 1) c [] (.ref [] x false) = declared w n c pr := by'),
    ('one step formula has one value in the two modes on each step, also when its frame is unchanged '
     '(atom_mode)', 'Ref/Named.lean',
     '    (h : ∀ a b, fr s = .ok a → fr t = .ok b → b ≠ a) :\n    (RF.atom fr F).rd .angle s t',
     '    (h : ∀ a b, fr s = .ok a → fr t = .ok b → True) :\n    (RF.atom fr F).rd .angle s t'),
    # The rewrite proof, seventeenth part: stage S2, ninth part: a step invariant whose body tests an action, read by name.
    ('the leaf of a read by name for an invariant whose body reads NO step: the reference reads a state '
     'formula, the flat name is the step formula unchanged || P (name_rd)', 'Ref/Named.lean',
     "    (hp : pr.body.stepC c [] = true)\n    (hf' : (flatCtx fs).find (flatName a x) = .prop pr')",
     "    (hp : pr.body.stepC c [] = true ∨ True)\n    (hf' : (flatCtx fs).find (flatName a x) = .prop pr')"),
    ('the chain r { q } of the owner: the table of the walk has the alias r also when its formula q reads '
     'no framed step invariant of an instance (owner_table_alias)', 'Ref/Owner.lean',
     '    (hany : (freeNames [] (entryPropS plans prq).body).any (entryW plans e).names.contains = true)\n'
     '    (hprr : prr ∈ e.props)',
     '    (hany : True)\n    (hprr : prr ∈ e.props)'),
    # The rewrite proof, eighteenth part: stage S2, tenth part: a read by name at a side of ==, !=, <=> in a copy.
    ('the reading of both signs with the negated side read at the sign of the place, not at the other '
     'sign (negAgree)', 'Ref/Named.lean',
     "    (ev neg : Bool) (hF : NegF w' fs π X Tn) (hAn : RdN w w' fs c π X ev (!neg) Tn)",
     "    (ev neg : Bool) (hF : NegF w' fs π X Tn) (hAn : RdN w w' fs c π X ev neg Tn)"),
    # The rewrite proof, nineteenth part: stage S2, eleventh part: ==, !=, <=> with a read by name on a side at the owner.
    ('the reading of both signs at the owner with the negated side read at the sign of the place, not at the '
     'other sign (negAgreeF)', 'Ref/Owner.lean',
     "    (hAn : RdF w w' fs c Inv K X ev (!neg) Tn) (s t : St) (hss : Inv s) (hst : Inv t)",
     "    (hAn : RdF w w' fs c Inv K X ev neg Tn) (s t : St) (hss : Inv s) (hst : Inv t)"),
    ('each formula of the owner of Term.s2o reads a name whose sign matters, also a formula of Term.s2a '
     '(a formula over states, n > 0): the walk would open == over it (firstRead_s2o)', 'Ref/Owner.lean',
     '      tm.s2a e plans (entryCtxOf e) (entryPass e plans).oki = false →\n'
     '      firstRead (entryW plans e).reads [] (tm.fl (entryPass e plans).r []) = true := by',
     '      True →\n'
     '      firstRead (entryW plans e).reads [] (tm.fl (entryPass e plans).r []) = true := by'),
    # The rewrite proof, eighteenth part: case D of the owner, a.go beside a.P in one property.
    ('a formula of the owner whose body only tests actions of instances (no read a.P) is a formula of the '
     'owner, which the walk would open (formO_parts)', 'Ref/Owner.lean',
     '        q.body.s2o e plans (entryCtxOf e) (entryOki plans) &&\n'
     '          !q.body.s2a e plans (entryCtxOf e) (entryOki plans)\n',
     '        q.body.s2o e plans (entryCtxOf e) (entryOki plans) &&\n'
     '          !q.body.s1 (okX (entryCtxOf e) (entryOki plans)) []\n'),
    ('K2 in a copy: an invariant whose body is the name of ANY invariant is in the stage, also of one '
     'that reads no step (invS2_parts)', 'Ref/Stage2Props.lean',
     '  | .ref path y primed => path.isEmpty && !primed && invS c oki y\n',
     '  | .ref path y primed => path.isEmpty && !primed && (invS c oki y || true)\n'),
    ('the depth twin of a read of a step invariant by name with no cost of the body of the invariant '
     '(prop_copy_tn_nd)', 'Ref/Stage2Jobs.lean',
     '    hdep hgs hgp (costMax e plans + 4) (propMax pl.file + 3)\n',
     '    hdep hgs hgp (costMax e plans + 4) 0\n'),
    # The rewrite proof, twelfth part: stage S2, fifth part: a property of the entry that tests an action of the entry by name.
    ('"reads a step" of the reference is Term.stepC also when a name with a path is no state: a test of an '
     'action of an instance by a path reads a step in the reference and none in Term.stepC (primT_xp)',
     'Ref/EntryAct.lean',
     '      ∃ d, lookupStatic p c.files path x = .state d) : ∀ (tm : Term) (bs : List String),\n'
     '    tm.s1 ok bs = true → primT p c.files bs tm = tm.stepC c bs := by',
     '      True) : ∀ (tm : Term) (bs : List String),\n'
     '    tm.s1 ok bs = true → primT p c.files bs tm = tm.stepC c bs := by'),
    ('the reading of a formula of the wider stage agrees on each step for each context, with no agreement '
     'of one read of a step formula: false for a copy, whose frame is not the whole model (reading_simA)',
     'Ref/EntryAct.lean',
     "    {π : Pass} (h : CopyA K w w' fs c π) (s t : St) (hat : AtomOk w w' fs c s t) :\n"
     "    ∀ (n n' : Nat) (tm : Term) (sc : Scope) (m : Mode), (∀ z, z ∈ keys sc → π.B z) →",
     "    {π : Pass} (h : CopyA K w w' fs c π) (s t : St) (hat : True) :\n"
     "    ∀ (n n' : Nat) (tm : Term) (sc : Scope) (m : Mode), (∀ z, z ∈ keys sc → π.B z) →"),
    ('the depth twin of a property of the entry that tests an action, with no cost of the action in '
     'depthS2 (depthS2_entry)', 'Ref/ActDepth.lean',
     '      propMaxAll plans + depthSlack ≤ deepFuel) &&\n'
     '    decide (pr.goal.depth + costMax e plans + depthSlack ≤ deepFuel)) &&',
     '      propMaxAll plans + depthSlack ≤ deepFuel) &&\n'
     '    decide (pr.goal.depth + depthSlack ≤ deepFuel)) &&'),
    # The rewrite proof, twelfth part: stage S2, sixth part: the owner reads a step invariant of an instance.
    ('fault 9 for the owner: the walk of the owner leaves the read a.P at an angle place '
     'framed (owner_walk)', 'Ref/Owner.lean',
     '        .ok (if ev != neg then\n          .bin .and\n'
     '            (.un .not (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name))))\n'
     '            (.ref [] (flatName pl.inst.name pr.name) false)\n'
     '          else .ref [] (flatName pl.inst.name pr.name) false) := by',
     '        .ok (.ref [] (flatName pl.inst.name pr.name) false) := by'),
    ('the table of the walk of the owner gives the frame of the instance of a name also when two entries '
     'have one key: a lookup finds the first entry (lookup_unique)', 'Ref/Owner.lean',
     "    (k, v) ∈ l → (∀ v', (k, v') ∈ l → v' = v) → l.lookup k = some v",
     '    (k, v) ∈ l → True → l.lookup k = some v'),
    ('the readings of a formula of the owner agree from the depth of the formula plus 2 on: at the depth '
     '2 the reading of a.P is a refusal, the copy is not found (tw_ownerN)', 'Ref/Owner.lean',
     "  ∀ s t, Inv s → Inv t → ∀ n n', tm.depth + 4 ≤ n → T.depth + 5 ≤ n' →",
     "  ∀ s t, Inv s → Inv t → ∀ n n', tm.depth + 2 ≤ n → T.depth + 5 ≤ n' →"),
    # The rewrite proof, fourteenth part: the mirror of the repaired walk; stage S2, eighth part: the owner tests an action of
    # an instance.
    ('the walk before the repair of the checker: first_read knows only the framed step invariants of the '
     'instances, not the formulas of the owner (reads_not, tw_form_nosign)', 'Ref/Flatten.lean',
     'def TW.reads (W : TW) : List String := W.formulas.map (·.1) ++ W.names',
     'def TW.reads (W : TW) : List String := W.names'),
    ('a test a.go by the owner of an action WITH parameters of the instance is in the stage (actO_parts)',
     'Ref/ActO.lean',
     '      plans.any (fun pl => pl.inst.name == seg.name && okAct (copyCtx e pl) [] x)\n  | _ => false',
     '      plans.any (fun pl => pl.inst.name == seg.name && isAct (copyCtx e pl) x)\n  | _ => false'),
    ('the depth twin of a test a.go by the owner with no room for the two levels to the copy (tw_ownerA)',
     'Ref/ActO.lean',
     '    ∀ n, tm.depth + N + 2 ≤ n → tm.depth < termFuel → (reading w (n + 1) c [] tm).nd) ∧',
     '    ∀ n, tm.depth + N ≤ n → tm.depth < termFuel → (reading w (n + 1) c [] tm).nd) ∧'),
    # The rewrite proof, twelfth part: stage S2, seventh part: a formula of the owner read by its name, K3 and K4.
    ('the second fault of the reference as a statement: each step invariant of the entry, also one that '
     'is no formula over reads of instances, has at an angle place the reading of its body '
     '(declared_entry_angle)', 'Ref/Owner.lean',
     '    (hform : formulaT w.proj c.files pr.body = true) (s t : St) :',
     '    (hform : True) (s t : St) :'),
    ('the walk of the owner leaves the name of a formula of the owner at an angle place (tw_form)',
     'Ref/Owner.lean',
     '      if ev != neg then tw W j [x] [] ev neg B else .ok (.ref [] x false) := by',
     '      .ok (.ref [] x false) := by'),
    ('the table of the walk of the owner has the body of each invariant of the entry, also one that '
     'reads no framed step invariant of an instance (formRound_adds)', 'Ref/Owner.lean',
     '    (hany : (freeNames [] q.body).any (fun x => names.contains x) = true) :',
     '    (hany : True) :'),
    ('the room for a formula of the owner read by its name without the depth of its body (tw_ownerF)',
     'Ref/Owner.lean',
     '    (hK : Mf + D + 11 ≤ K)\n',
     '    (hK : D + 11 ≤ K)\n'),
    ('the depth twin of a read a.P by the owner with no cost of the body of the invariant of the instance '
     '(prop_entry_to_nd)', 'Ref/Stage2Jobs.lean',
     '    (costMax e plans + 4) (propMaxAll plans + 3)\n',
     '    (costMax e plans + 4) 0\n'),
    # The rewrite proof, eighth part: the static depth bound.
    ('the depth bound is one level too small for the frame of the flat module, unchanged || P: '
     'the room 6 where the frame needs 7 (prop_copy_nd)', 'Ref/DepthRun.lean',
     'def depthSlack : Nat := 8', 'def depthSlack : Nat := 6'),
    ('a call of an action costs nothing in the need of the statements: a chain of calls is not '
     'counted (exec_nd_ref)', 'Ref/DepthS1.lean',
     '  | .call path a _ => max 4 (F (callKey self path, a))', '  | .call _ _ _ => 4'),
    ('s1_jobs without the static depth bound (s1_no_depth)', 'Ref/DepthRun.lean',
     '        depthS1 e plans = true →\n        ∀ budget, AgreeS (JobsRel e plans)',
     '        True →\n        ∀ budget, AgreeS (JobsRel e plans)'),
    # The rewrite proof, thirteenth part: the third fault of the reference, repaired.
    ('the lazy refusal of a read with no sign: the reference before the repair, which refused only the '
     'reading of the part and decided the property when no step read it (propVerdict_none; the model is '
     'nosign_agree)', 'Ref/Inst.lean',
     '  match signRefusal m.w.proj c.files pr with\n  | some r => .refused r\n  | none => propVerdictR m c pr',
     '  match (none : Option String) with\n  | some r => .refused r\n  | none => propVerdictR m c pr'),
    ('a name of a step invariant beside a primed name in the condition of an if is a binder of a step '
     'value: the reference before the repair, which decided the property (sign_static)', 'Ref/Inst.lean',
     '    if namedT p deepFuel files bs cnd then\n'
     '      some "a step invariant cannot be read here (the condition of an if)"\n'
     '    else if primT p files bs cnd then none\n',
     '    if primT p files bs cnd then none\n'
     '    else if namedT p deepFuel files bs cnd then\n'
     '      some "a step invariant cannot be read here (the condition of an if)"\n'),
    ('a static refusal for each invariant, also of a template that declares no instance (a module that '
     'reads its own step invariant): the static refusal is on an invariant of the owner (sign_static)',
     'Ref/Inst.lean',
     '    if ownerCtx files && ownerT p deepFuel files [] pr.body then\n',
     '    if true then\n'),
    ('two verdicts agree when the verdicts of the readings agree, with no fact on the static refusal '
     'of the flat property (propVerdict_lift)', 'Ref/Props.lean',
     "    (h2 : signRefusal m'.w.proj c'.files pr' = none)\n",
     "    (h2 : True)\n"),
    ('a temporal property of a copy has no static refusal, with no check of the stage on its body '
     '(sign_copy)', 'Ref/Stage2Jobs.lean',
     '    (hpS : propS2 (copyCtx e pl) (fun _ _ => false) pr = true) :\n'
     '    signRefusal (refWorld p e plans).proj (copyCtx e pl).files pr = none ∧',
     '    (hpS : propS2 (copyCtx e pl) (fun _ _ => false) pr = true ∨ True) :\n'
     '    signRefusal (refWorld p e plans).proj (copyCtx e pl).files pr = none ∧'),
    # The rewrite proof, fifteenth part: the fourth fault of the reference, repaired (the reading of both signs under ==, !=,
    # <=>).
    ('the old refusal of a read under ==: the reference before the fourth repair, which refused the '
     'reading of a comparison with a side that reads an invariant by name (reading_eqN; the model is '
     'formeq_agree)', 'Ref/Inst.lean',
     '      | .bin .eq a b =>\n'
     '        if isNamed tm then RF.sides false (reading w n c sc a) (reading w n c sc b) else whole',
     '      | .bin .eq a b =>\n'
     '        if isNamed (.bin .eq a b) then .refuse "a step invariant cannot be read here (its sign is not known)"\n'
     '        else whole'),
    ('the old static refusal under ==: the reference before the fourth repair, which refused the whole '
     'property for a name at a side of a comparison (signErr_sides)', 'Ref/Inst.lean',
     '    if namedT p deepFuel files bs (.bin .eq a b) then\n'
     '      match signErr p files bs a with\n'
     '      | some r => some r\n'
     '      | none => signErr p files bs b\n',
     '    if namedT p deepFuel files bs (.bin .eq a b) then\n'
     '      some "a step invariant cannot be read here (its sign is not known)"\n'),
    ('A != B read as the negation of A == B: then each side stands at the wrong sign (sides_rd)',
     'Ref/Sem.lean',
     '  if different then .or (.and a (.not b)) (.and (.not a) b)',
     '  if different then .not (.or (.and a b) (.and (.not a) (.not b)))'),
    # The unreachable built-in: the built-in unreachable("text") (Ref/Unreachable.lean).
    ('a reached unreachable has a value and no fault (eval_unreachable)', 'Ref/Sem.lean',
     '    | .unreachable msg => throw (unreachableFault msg)\n',
     '    | .unreachable _ => pure (.bool true)\n'),
    ('the fault of a reached unreachable is a refusal of the reference, not an evaluation fault of the model '
     '(unreachable_not_depth)', 'Ref/Sem.lean',
     'def unreachableFault (msg : String) : String := s!"fault: reached unreachable: {msg}"',
     'def unreachableFault (msg : String) : String := s!"refused: reached unreachable: {msg}"'),
    # The rewrite proof, fifteenth part: a fair line of an indexed instance (the fix fair_index.rs of the checker).
    ('a fair line with a value at an index and no arguments is read (the reference before the repair: '
     'the fairness of that index; the checker before its fix: the fairness of each index) (fairErr_forms)',
     'Ref/Inst.lean',
     '    if names.length != idx.length then\n',
     '    if false then\n'),
    ('a fair line with one name at two indexes is read (fairErr_forms)', 'Ref/Inst.lean',
     '    else if names.eraseDups.length != names.length then\n',
     '    else if false then\n'),
    ('a fair line with arguments and a name is read: the name stands for each value (fairErr_forms)',
     'Ref/Inst.lean',
     '    if !names.isEmpty || as.any (fun a => match a with\n'
     '        | .name _ => true\n'
     '        | .int _ => false) then\n',
     '    if !names.isEmpty && as.any (fun a => match a with\n'
     '        | .name _ => false\n'
     '        | .int _ => false) then\n'),
    # The rewrite proof, twentieth part: a declared name at the index of a fair line (the checker's fair_index.rs,
    # "is a declared name").
    ('a declared name at a fair index is read as each index (the reference before the twentieth part) '
     '(fairDeclErr_forms)', 'Ref/Inst.lean',
     '      some "a fair line with a declared name at an index and no call (an index of a fair line with no '
     'call must be a free name; the call form is the fairness of one instance)"\n',
     '      none\n'),
    ('use g alone imports each name of g, so a name of g at a fair index is refused (fairDeclErr_forms)',
     'Ref/Inst.lean',
     '      | .plain => false\n'
     '      | .star => (p.file? u.file)',
     '      | .plain => (p.file? u.file).any (fun g => !(declsNamed [g] x).isEmpty)\n'
     '      | .star => (p.file? u.file)'),
    ('the test of a declared name at a fair index reads the instances of the whole template, not of the '
     'file of the line (fairDeclErr_noinst, refusals_flat)', 'Ref/Inst.lean',
     '    if f.insts.any (·.name == s.name) &&\n',
     '    if (closure p p.entry).any (fun g => g.insts.any (·.name == s.name)) &&\n'),
    ('the refusals of a project do not hold the test of a declared name at a fair index (fairDecl_refusals)',
     'Ref/Inst.lean',
     '    (entry.flatMap (·.fairs)).filterMap fairErr ++\n'
     '    entry.flatMap (fun f => f.fairs.filterMap (fairDeclErr p f)) ++\n',
     '    (entry.flatMap (·.fairs)).filterMap fairErr ++\n'),
    # The rewrite proof, twenty-first part:.
    ('the reading of a let chain that does not test a later let: the first value is bound outside the frame when a '
     'later let binds a step value (lethead_agree; the proofs at a let)', 'Ref/Inst.lean',
     '        if isPrim v || letStep w.proj c.files (x :: bs) b then binderAtom\n',
     '        if isPrim v then binderAtom\n'),
    ('the static test of a formula of the owner with a let opens the name at a framed place, not at an '
     'angle place (owner_inv_static)', 'Ref/Inst.lean',
     '      if bs.contains x || inside.contains x || ev == neg then none\n',
     '      if bs.contains x || inside.contains x || ev != neg then none\n'),
    ('the walk of an invariant of the owner that does not test the value of a let of the block ('
     'twInvBody_letRead, owner_inv_agree)', 'Ref/Flatten.lean',
     '    W.noRead bs v\n    let b\' ← twInvBody W (x :: bs) b\n',
     '    let b\' ← twInvBody W (x :: bs) b\n'),
    ('a term of stage S1 with no check of its names reads no step invariant of an instance (ownerT_g)',
     'Ref/Stage1.lean',
     '    tm.s1 ok bs = true → ownerT p n files bs tm = false := by\n',
     '    ownerT p n files bs tm = false := by\n'),
    ('each invariant has no static refusal, with no fact on its body (signRefusal_s1)', 'Ref/Props.lean',
     '    (hst : StaticOk p files ok) (pr : Property) (hs : pr.body.s1 ok [] = true)\n',
     '    (hst : StaticOk p files ok) (pr : Property) (hs : True)\n'),
    ('each invariant has no static refusal, also in a template that declares an instance '
     '(signRefusal_noinst)', 'Ref/Props.lean',
     '    (ho : ownerCtx files = false) (h : ∀ sh, pr.kind ≠ .temporal sh) :\n',
     '    (ho : True) (h : ∀ sh, pr.kind ≠ .temporal sh) :\n'),
    ('the passes keep letStep with no fact that the reference reads a step where the wider stage does '
     '(letStep_trA)', 'Ref/Act.lean',
     '    (hp : ∀ (tm : Term) (bs : List String), tm.s1 (okX c π.oki) bs = true →\n'
     '      primT w.proj c.files bs tm = tm.stepC c bs) :\n    ∀ (tm : Term) (sc : Scope),',
     '    (hp : True) :\n    ∀ (tm : Term) (sc : Scope),'),
    ('the flat term of stage S1 binds no step value in a let chain (letStep_tr)', 'Ref/Reading.lean',
     '        letStep w.proj c.files (keys sc) tm := by\n',
     '        false := by\n'),
    ('letStep is the chain of the wider stage also for a value that reads a step invariant by name '
     '(letStep_chainC)', 'Ref/Walk.lean',
     '    (hn : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true →\n'
     '      namedT p deepFuel c.files bs tm = false) :\n',
     '    (hn : True) :\n'),
    ('a term that reads a step binds no step value in a let chain (chainC_stepC)', 'Ref/WalkTerm.lean',
     'theorem chainC_stepC (c : Ctx) : ∀ (tm : Term) (bs : List String), tm.stepC c bs = false →\n',
     'theorem chainC_stepC (c : Ctx) : ∀ (tm : Term) (bs : List String), True →\n'),
    ('the step formula of a walk with no unchanged (the owner: the term stays) is no let chain '
     '(chainC_sf)', 'Ref/WalkTerm.lean',
     'theorem chainC_sf (W : TW) {u : Term} (hu : W.unch = some u) (r : Ren) (c : Ctx)\n',
     'theorem chainC_sf (W : TW) {u : Term} (hu : True) (r : Ren) (c : Ctx)\n'),
    # The rewrite proof, twenty-second part: the action constraint and formErr in a
    # temporal property of the owner.
    ('plan accepts an entry with an action constraint (plan_noConstraint)', 'Ref/Flatten.lean',
     '  if e.constraints.isEmpty then e.insts.mapM (planOne p)\n',
     '  if true then e.insts.mapM (planOne p)\n'),
    ('an accepted plan is the plan of the reversed inst lines (plan_mapM)', 'Ref/Flatten.lean',
     '    (h : plan p e = .ok plans) : e.insts.mapM (planOne p) = .ok plans := by\n',
     '    (h : plan p e = .ok plans) : e.insts.mapM (planOne p) = .ok plans.reverse := by\n'),
    ('the flat file keeps the action constraints of the entry (flatOf_constraints)', 'Ref/Flatten.lean',
     '    fairs := e1.fairs\n',
     '    fairs := e1.fairs\n    constraints := e1.constraints\n'),
    ('with no action constraint each step stops (succOf_plain)', 'Ref/Inst.lean',
     '  | [], _, _ => pure false\n  | E :: rest, s, t => do\n',
     '  | [], _, _ => pure true\n  | E :: rest, s, t => do\n'),
    ('a bind that gives a result gives it from another result (bindOk_elim)', 'Ref/Steps.lean',
     '    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by\n',
     '    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a ≠ .ok b := by\n'),
    ('a bind of anything gives the result (bindOk_intro)', 'Ref/Steps.lean',
     '    (hx : x = .ok a) (h : f a = .ok b) : x >>= f = .ok b := by\n',
     '    (hx : True) (h : f a = .ok b) : x >>= f = .ok b := by\n'),
    ('mapM keeps a result with no fact on the two functions (mapM_weaken)', 'Ref/Steps.lean',
     '    (hfg : ∀ a b, f a = .ok b → g a = .ok b) :\n',
     '    (hfg : True) :\n'),
    ('the steps under a constraint are the plain steps with their flags, not with the flag false '
     '(succOf_sub)', 'Ref/Steps.lean',
     '      .ok { r with outs := r.outs.map (fun o => { o with stop := false }) } := by\n',
     '      .ok r := by\n'),
    ('mapM keeps the image of a result with no fact on the two functions (mapM_weakenMap)',
     'Ref/Steps.lean',
     '    (hfg : ∀ a b, f a = .ok b → g a = .ok (k b)) :\n',
     '    (hfg : True) :\n'),
    ('the entry has no action constraint with no fact from plan (noConstraint_ref)', 'Ref/Init.lean',
     '    (hplan : plan p e = .ok plans) (hclp : closure p p.entry = [e]) : entryConstraints p = [] := by\n',
     '    (hplan : True) (hclp : closure p p.entry = [e]) : entryConstraints p = [] := by\n'),
    ('the flat project has an action constraint (noConstraint_flat)', 'Ref/Init.lean',
     '    entryConstraints { files := [flatOf true {} p e plans], entry := e.name } = [] := by\n',
     '    entryConstraints { files := [flatOf true {} p e plans], entry := e.name } = [.bool true] := by\n'),
    ('an action constraint read at the angle place: !a.up is "a changed, or not a.up" '
     '(action_constraint_check)', 'Ref/Inst.lean',
     '  else (reading w deepFuel c [] E).rd .framed s t\n',
     '  else (reading w deepFuel c [] E).rd .angle s t\n'),
    ('a step that fails an action constraint is taken and not stopped, as if the constraint held '
     '(stepStops_fails)', 'Ref/Inst.lean',
     '    if b then stepStops w rest s t else pure true\n',
     '    if b then stepStops w rest s t else pure false\n'),
    # The rewrite proof, twenty-fourth part: the stopped state. The stutter repair (the case
    # acStutter): the reading on a step that changes no state (stutRF) in place of the three cases and the refusal
    # acStutter.
    ('a step that changes no state is read at the framed place, as before the stutter repair (acHolds_stutter, '
     'action_constraint_stutter_read)', 'Ref/Inst.lean',
     '  if s == t then (stutRF w deepFuel c [] E).rd .framed s t\n',
     '  if s == t then (reading w deepFuel c [] E).rd .framed s t\n'),
    ('the name of a step invariant of the entry keeps the frame of the entry on a step that changes no state '
     '(stutRF_name, action_constraint_stutter_read)', 'Ref/Inst.lean',
     "            | .ok c' => if c'.path == c.path then stutRF w n c' [] pr.body else declared w n c' pr\n",
     "            | .ok c' => declared w n c' pr\n"),
    ('a read of a step invariant of an instance is read as written on a step that changes no state '
     '(action_constraint_stutter_read)', 'Ref/Inst.lean',
     "            | .ok c' => if c'.path == c.path then stutRF w n c' [] pr.body else declared w n c' pr\n",
     "            | .ok c' => if c'.path == c.path then stutRF w n c' [] pr.body else whole\n"),
    ('a.up == gt on a step that changes no state is one formula as written: each side loses its sign '
     '(action_constraint_stutter_read)', 'Ref/Inst.lean',
     '      | .bin .eq a b =>\n        if isNamed tm then RF.sides false (stutRF w n c sc a) (stutRF w n c sc b) else whole\n',
     '      | .bin .eq a b =>\n        if false then RF.sides false (stutRF w n c sc a) (stutRF w n c sc b) else whole\n'),
    ('a binder of a step value reads a step invariant of the entry by name with the frame of the entry on a step '
     'that changes no state (action_constraint_stutter_read)', 'Ref/Inst.lean',
     '          if !primed && isStep w.proj c.files pr.body then do\n',
     '          if false then do\n'),
    ('succOf reads no action constraint (action_constraint_stopped)', 'Ref/Inst.lean',
     '    let stop ← stepStops w (entryConstraints w.proj) s t\n',
     '    let stop ← stepStops w [] s t\n'),
    ('the count of the report holds the stopped nodes (action_constraint_stopped)', 'Ref/Sem.lean',
     'def Graph.count (g : Graph) : Nat := g.states.size - g.stopped.length\n',
     'def Graph.count (g : Graph) : Nat := g.states.size\n'),
    ('a stopped node is expanded (action_constraint_stopped)', 'Ref/Sem.lean',
     '      if x.states[x.next]!.2 then exploreLoop succ fuel { x with next := x.next + 1 }\n',
     '      if false then exploreLoop succ fuel { x with next := x.next + 1 }\n'),
    ('a stopped node is the node of the same state reached by an allowed step (action_constraint_stopped)',
     'Ref/Sem.lean',
     '    match states.findIdx? (· == (o.next, o.stop)) with\n',
     '    match states.findIdx? (·.1 == o.next) with\n'),
    ('the graph names no stopped place (stoppedOf_mem)', 'Ref/Sem.lean',
     '  (List.range ns.size).filter (fun i => ns[i]!.2)\n',
     '  (List.range ns.size).filter (fun _ => false)\n'),
    ('a step into the stopped copy of the same state makes the action enabled (action_constraint_stutter)',
     'Ref/Sem.lean',
     '  g.edges.any (fun e => e.1 == i && g.states[e.2.1]! != g.states[i]! && e.2.2.contains u)\n',
     '  g.edges.any (fun e => e.1 == i && e.2.1 != i && e.2.2.contains u)\n'),
    ('the fair loop passes the stopped nodes (action_constraint_stopped)', 'Ref/Sem.lean',
     '  let okState := fun i => okState i && !g.stopped.contains i\n',
     '  let okState := fun i => okState i\n'),
    ('the map of the step names drops the flag stop (addOuts_map)', 'Ref/Graph.lean',
     '  { next := o.next, labels := o.labels.map φ, stop := o.stop }\n',
     '  { next := o.next, labels := o.labels.map φ }\n'),
    ('two related graphs may have other stopped places (fairLoop_map)', 'Ref/Graph.lean',
     '    (∀ e, e ∈ g.edges.toList → e.1 < g.states.size ∧ e.2.1 < g.states.size) ∧\n    g\'.stopped = g.stopped\n',
     '    (∀ e, e ∈ g.edges.toList → e.1 < g.states.size ∧ e.2.1 < g.states.size)\n'),
    ('no static test of an action constraint (action_constraint_refused)', 'Ref/Inst.lean',
     '    entry.flatMap (fun f => f.fairs.filterMap (fairDeclErr p f)) ++\n    constraintRefusals p entry\n',
     '    entry.flatMap (fun f => f.fairs.filterMap (fairDeclErr p f))\n'),
    ('no formErr in a temporal property of the owner: the reference before the twenty-second part '
     '(owner_temporal_let)', 'Ref/Inst.lean',
     '        if ownerCtx files then\n          (formErr p files deepFuel [] [] (shapePlace sh).1.1',
     '        if false then\n          (formErr p files deepFuel [] [] (shapePlace sh).1.1'),
    ('formErr is none with no fact on the names of the term (formErr_named)', 'Ref/Stage2Jobs.lean',
     '    (∀ n, namedT p n files bs tm = false) → formErr p files m inside bs ev neg tm = none := by\n',
     '    True → formErr p files m inside bs ev neg tm = none := by\n'),
    ('a formula of s2a with ! at its head reads its operand with the other operator (s2a_un)',
     'Ref/Stage2Jobs.lean',
     '    (Term.un op a).s1 (okX c oki) [] = true ∨ (op = .not ∧ a.s2a e plans c oki = true) := by\n',
     '    (Term.un op a).s1 (okX c oki) [] = true ∨ (op = .neg ∧ a.s2a e plans c oki = true) := by\n'),
    ('a formula of s2a has no => at its head (s2a_bin)', 'Ref/Stage2Jobs.lean',
     '      ((op = .and ∨ op = .or ∨ op = .imp) ∧ a.s2a e plans c oki = true ∧\n',
     '      ((op = .and ∨ op = .or) ∧ a.s2a e plans c oki = true ∧\n'),
    ('formErr passes the connectives with no fact on the left operand (formErr_conn)', 'Ref/Stage2Jobs.lean',
     '    (ha : ∀ neg\', formErr p files m inside bs ev neg\' a = none)\n',
     '    (ha : True)\n'),
    ('formErr is none on any term (formErr_s2a)', 'Ref/Stage2Jobs.lean',
     '    ∀ (tm : Term), tm.s2a e plans c oki = true →\n      ∀ m inside ev neg,',
     '    ∀ (tm : Term), True →\n      ∀ m inside ev neg,'),
    ('a formula of s2o with ! at its head reads its operand with the other operator (s2o_un)',
     'Ref/Stage2Jobs.lean',
     '    (Term.un op a).s2a e plans c oki = true ∨ (op = .not ∧ a.s2o e plans c oki = true) := by\n',
     '    (Term.un op a).s2a e plans c oki = true ∨ (op = .neg ∧ a.s2o e plans c oki = true) := by\n'),
    ('a formula of s2o has no => at its head (s2o_bin)', 'Ref/Stage2Jobs.lean',
     '      ((op = .and ∨ op = .or ∨ op = .imp) ∧ a.s2o e plans c oki = true ∧\n',
     '      ((op = .and ∨ op = .or) ∧ a.s2o e plans c oki = true ∧\n'),
    ('formErr is none on any term, through s2o (formErr_s2o)', 'Ref/Stage2Jobs.lean',
     '    ∀ (tm : Term), tm.s2o e plans c oki = true →\n      ∀ m inside ev neg,',
     '    ∀ (tm : Term), True →\n      ∀ m inside ev neg,'),
    ('the name of a formula whose body is a let goes into the body (formErr_name)', 'Ref/Stage2Jobs.lean',
     '    (hb : ∀ y v b, q.body ≠ .letE y v b)\n',
     '    (hb : True)\n'),
    ('formErr is none on any term of the entry (formErr_s2f)', 'Ref/Stage2Jobs.lean',
     '    ∀ (tm : Term), tm.s2f e plans (entryCtxOf e) (entryOki plans) = true →\n',
     '    ∀ (tm : Term), True →\n'),
    ('no formula of the owner stops a property in any template (hf_noowner)', 'Ref/Stage2Jobs.lean',
     '    (ho : ownerCtx files = false) :\n    ∀ sh, pr.kind = .temporal sh → ownerCtx files = true →\n',
     '    (ho : True) :\n    ∀ sh, pr.kind = .temporal sh → ownerCtx files = true →\n'),
    ('no formula of the owner stops a property with no fact on its body (hf_named)', 'Ref/Stage2Jobs.lean',
     '    (hb : ∀ n, namedT p n files [] pr.body = false) (hg : ∀ n, namedT p n files [] pr.goal = false) :\n',
     '    (hb : True) (hg : ∀ n, namedT p n files [] pr.goal = false) :\n'),
    # "The faulty walk gives the verdict of the reference" on `check` (faults 1, 4, 9) is no variant: Lean rejected each
    # only by a timeout in the report of `decide`. The proved theorems `fault1_check`, `fault4_check`, `fault9_check`
    # (Ref/TemporalCheck.lean) carry the fact: the verdict of the faulty walk is another verdict than that of the
    # reference. The variants `good1`.. `good9` above are the false statements that `decide` computes on a smaller term
    # (one reading on the two steps of the lasso). The liveness cycle search. Each variant names the
    # theorems it breaks.
    ("folding keeps the self-loops in E' (mem_E', f1b_cyclic, f1c_fact)", 'Search/LiveSearch.lean',
     "def Gr.E' (g : Gr) : List Edge := g.E.filter (fun x => x.src != x.dst)",
     "def Gr.E' (g : Gr) : List Edge := g.E"),
    ('T2: trimming keeps a vertex only with a predecessor of a smaller number, so it removes vertices of a cycle (trimStep_iff, t2_trimBits_cycle)', 'Search/LiveSearch.lean',
     'X v && E.any (fun x => x.dst == v && X x.src) && E.any (fun x => x.src == v && X x.dst)',
     'X v && E.any (fun x => x.dst == v && X x.src && decide (x.src < v)) && E.any (fun x => x.src == v && X x.dst)'),
    ('O1: the one-vertex pass drops the weak fairness bit (okOne_iff, o1_one)', 'Search/LiveToday.lean',
     '  (List.range g.C).all (fun c => g.strong c || !g.en c v || g.fold (fun f => f.tk c) v) &&\n',
     ''),
    ("M: today's check without the test of the recurring predicates (turn_refine, c3_decide)", 'Search/LiveToday.lean',
     '  else if RecFail g K then .reject\n',
     ''),
    ('C3: decide without the test of the recurring bits (c3_decide)', 'Search/LiveToday.lean',
     '  if !a.cyc || (List.range g.R).any (fun r => !a.rc r) || (List.range g.U).any (fun j => !a.fu j)',
     '  if !a.cyc || (List.range g.U).any (fun j => !a.fu j)'),
    ('C1: the root stack does not OR the bits of the merged entries into the entry that holds pw (merge_split, inv_merge)', 'Search/LiveRoot.lean',
     '  | a, (p, b) :: rs => if pw < p then mergeRS pw (a.or b) rs else (p, b.or a) :: rs',
     '  | a, (p, b) :: rs => if pw < p then mergeRS pw (a.or b) rs else (p, b) :: rs'),
    ('C1: the pop of a frame that is not a root does not OR its pending tree edge (run_eq_nonroot, inv_nonroot)', 'Search/LiveRoot.lean',
     "            | f' :: _ => run g L k fr base { st with CS := cs, RS := (p, a.or f'.pending) :: rs }",
     "            | _ :: _ => run g L k fr base { st with CS := cs, RS := (p, a) :: rs }"),
    ('LS: the walk of the lasso has no step to an answer edge of each leads-to clause (ls_lasso)', 'Search/LiveLasso.lean',
     '  (List.range g.N).filterMap (fun k =>\n    if HasE g.E K (fun f => f.an k) then some (Tgt.edge (fun f => f.an k)) else none) ++\n',
     ''),
    ('certificate check 2: the check of a trace takes the first state of the trace as the initial node (checkTraceIn_sound)', 'Ref/TraceCheck.lean',
     '      if s == s0 then walk w stmts 1 none (s0, false) rest',
     '      if s == s0 || true then walk w stmts 1 none (s, false) rest'),
    ('certificate check 2: the check of a trace accepts a state invariant that holds at the last state (checkTraceIn_sound)', 'Ref/TraceCheck.lean',
     '    | .ok b => if b then .error "rejected: the last state does not break the property" else .ok ()',
     '    | .ok _ => .ok ()'),
    ('certificate check 2: a step of a trace may leave a stopped node (stepNode_step)', 'Ref/TraceCheck.lean',
     '  if n.2 then\n    .error s!"rejected: step {i} leaves state {i - 1}, which a failed action constraint stops"\n  else\n',
     '  if false then\n    .error s!"rejected: step {i} leaves state {i - 1}, which a failed action constraint stops"\n  else\n'),
    ('certificate check 2: the rounds of the primed reads end with a primed read left (resolveWrites_clean)', 'Ref/ReadRules.lean',
     '  | 0, ws => if ws.any (fun w => w.2.primed) then none else some ws',
     '  | 0, ws => some ws'),
    ('the tutorial models: the selection takes the clauses of every spec (selectSpec_clauses)', 'Ref/Select.lean',
     '        fairs := if own then sp.fairs else []\n        allowDeadlock := own && sp.allowDeadlock',
     '        fairs := if own then sp.fairs else []\n        allowDeadlock := f.allowDeadlock || own && sp.allowDeadlock'),
    ('the tutorial models: the selection drops the step block (selectProject_keeps)', 'Ref/Select.lean',
     '        params := []\n        fairs := if own then sp.fairs else []',
     '        params := []\n        step := none\n        fairs := if own then sp.fairs else []'),
    ('the tutorial models: an unowned scenario runs although the run clause does not name it (runsScenario_iff)', 'Ref/Select.lean',
     '  | none => sp.runs.isEmpty || sp.runs.contains sc.name',
     '  | none => true'),
    ('the tutorial models: a param takes the first binding of any name (bindParams_spec)', 'Ref/Select.lean',
     '    | [b], some r => some ((x, b.2) :: r)',
     '    | [b], some r => some ((x, (binds.headD b).2) :: r)'),
    ('the tutorial models: True is stored as 0 in a Bool state (decode_encode, encode_bool)', 'Ref/Sem.lean',
     '  | .bool, .bool b => pure (if b then 1 else 0)', '  | .bool, .bool b => pure (if b then 0 else 1)'),
    ('the tutorial models: a Bool slot is read as an integer (decode_encode, decode_bool)', 'Ref/Sem.lean',
     '    if v = 0 then pure (.bool false)', '    if v = 0 then pure (.int 0)'),
    ('the tutorial models: a read of a Boolean state is not decoded as a Boolean (readName_state)', 'Ref/Inst.lean',
     '        decodeVal d.kind v', '        decodeVal (if d.kind == .bool then .int else d.kind) v'),
    ('the tutorial models: the codes of each enum type start at 0 (caseCode_inj, caseCode_offset)', 'Ref/Values.lean',
     '    else (caseCode rest T c).map (· + cs.length)', '    else caseCode rest T c'),
    ('the tutorial models: a case leaf is decoded by any type (slotValue_sound)', 'Ref/Values.lean',
     '    match caseCode tbl T c with\n    | some k => .ok k',
     '    match (tbl.map (·.1)).findSome? (fun U => caseCode tbl U c) with\n    | some k => .ok k'),
    ('the tutorial models: the selection drops the refusals of the selected spec (selFile_keeps)', 'Ref/Select.lean',
     '        refusals := f.refusals ++ (if own then sp.refusals else []) }', '        refusals := f.refusals }'),
    ('the tutorial models: the file of the spec keeps none of its fair clauses (selFile_keeps)', 'Ref/Select.lean',
     '        fairs := if own then sp.fairs else []\n        allowDeadlock', '        fairs := []\n        allowDeadlock'),
    ('the tutorial models: a file outside the template loses its params (selFile_keeps)', 'Ref/Select.lean',
     '        refusals := f.refusals ++ (if own then sp.refusals else []) }\n  else some f',
     '        refusals := f.refusals ++ (if own then sp.refusals else []) }\n  else some { f with params := [] }'),
    ('the tutorial models: a scenario may bind a name that is no param (selectProject_parts)', 'Ref/Select.lean',
     '      if !binds.all (fun b => (paramsOf p).contains b.1) then', '      if false then'),
    ('the tutorial models: the check does not check step 2 of a trace (walk_path)', 'Ref/TraceCheck.lean',
     "    match stepNode w stmts i n t with\n    | .error e => .error e\n    | .ok n' => walk",
     "    match (if i == 2 then .ok (t, false) else stepNode w stmts i n t) with\n    | .error e => .error e\n    | .ok n' => walk"),
    ('the tutorial models: the check of a claim checks the trace in the model, not in the project of the pair (checkClaim_sound)', 'Ref/Maps.lean',
     '    | .ok r => checkJobTrace r.2 actual job trace', '    | .ok _ => checkJobTrace p actual job trace'),
    ('the tutorial models: the check of a claim checks the trace in the project before the expansion of its maps (checkClaim_sound)', 'Ref/Maps.lean',
     '    | .ok r => checkJobTrace r.2 actual job trace', '    | .ok _ => checkJobTrace q actual job trace'),
    ('the tutorial models: the check reads the whole trace, the printed failing step of an assert too (checkJobTrace_path)', 'Ref/TraceCheck.lean',
     '            match toStates lay (statesFor e trace) with', '            match toStates lay trace with'),
    ('the tutorial models: the end of a walk forgets the node before the last (walk_path)', 'Ref/TraceCheck.lean',
     '  | p, n, [] => (p, n)\n  | _, n, m :: rest => lastTwo (some n) m rest', '  | _, n, [] => (none, n)\n  | _, n, m :: rest => lastTwo (some n) m rest'),
    ('the tutorial models: each state is checked as a step of the first node, not of the one before it (walk_path, walk_ok)', 'Ref/TraceCheck.lean',
     "    | .ok n' => walk w stmts (i + 1) (some n) n' rest", "    | .ok _ => walk w stmts (i + 1) (some n) n rest"),
]


SCHEDULE = json.loads(Path(__file__).with_name('schedule.json').read_text(encoding='utf-8'))
GROUPS = [item['group'] for item in SCHEDULE]

# The units of a call with no `--group`: (group, shard), each one call. Together they are all
# the variants: a group with no shard is (group, None).
UNITS = [(item['group'], (number, item['parts']) if item['parts'] > 1 else None)
         for item in SCHEDULE for number in range(1, item['parts'] + 1)]
# The time limit of one unit, in seconds.
UNIT_TIMEOUT = 1200
HEAVY_FILES = ('Ref/OnCheck.lean',)
HEAVY_GROUPS = tuple(item['group'] for item in SCHEDULE if item.get('heavy'))


def group_of(file):
    """The group of a variant, by the file that it changes."""
    if not file.startswith('Ref/'):
        return 'library'
    if file in ('Ref/Sem.lean', 'Ref/Inst.lean', 'Ref/Theorems.lean'):
        return 'ref'
    if file == 'Ref/Flatten.lean':
        return 'flatten'
    if file in ('Ref/TraceCheck.lean', 'Ref/ReadRules.lean', 'Ref/Select.lean', 'Ref/Values.lean',
                'Ref/Maps.lean', 'Ref/Fuel.lean', 'Ref/FuelRun.lean', 'Ref/MapBody.lean',
                'Ref/LiteralC3.lean', 'Ref/MapInit.lean'):
        return 'trace'
    return 'stage'


MESSAGE = re.compile(r'^\S+:\d+:\d+: (error|warning|info)')


def rejection(out):
    """The kind of a rejection and its first error line. The kind is read from the whole text of the
    first error: `timeout`, `lint`, `kernel says false` (a `decide` that computes false) or
    `proof failure`. A timeout or a lint is no evidence that the changed statement is false."""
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


def run_lean(lean, build, args, cwd, timeout=1800):
    env = {'LEAN_PATH': str(build), 'PATH': '/usr/bin:/bin'}
    return subprocess.run([lean, *args], cwd=cwd, capture_output=True, text=True,
                          timeout=timeout, env=env, encoding='utf-8')


def code_only(text):
    """The text without comments, for the escape scan."""
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*', '', text)


class Gate:
    """At most one compile of a heavy file for each slot file in a folder, across the processes
    that share the folder. With no folder, no limit."""

    def __init__(self, folder=None):
        self.slots = sorted(folder.glob('slot-*')) if folder else []
        if folder and not self.slots:
            raise ValueError(f'--heavy-gate {folder}: no slot-* file')
        self.held = None

    def __enter__(self):
        while self.slots:
            for slot in self.slots:
                handle = slot.open('a')
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    handle.close()
                    continue
                self.held = handle
                return self
            time.sleep(0.2)
        return self

    def __exit__(self, *_):
        if self.held:
            self.held.close()
            self.held = None


def build_all(lean, folder, build, first=0, gate=None):
    """Build each file in order, from the file at `first`; the first failure, or None. Also the
    output of Axioms.lean. The compile of a file of HEAVY_FILES waits for a slot of `gate`."""
    output = ''
    for name in ORDER[first:]:
        target = build / 'Talia' / Path(name).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        with gate if gate and name in HEAVY_FILES else Gate():
            result = run_lean(lean, build, ['-DwarningAsError=true', '-o', str(target),
                                            f'Talia/{name}'], folder)
        if result.returncode != 0 or 'sorryAx' in result.stdout:
            return name, result.stdout + result.stderr
        output = result.stdout
    return None, output


def shard_of(text):
    """K/N as (K, N), with 1 <= K <= N."""
    match = re.fullmatch(r'(\d+)/(\d+)', text)
    if not match or not 1 <= int(match.group(1)) <= int(match.group(2)):
        raise argparse.ArgumentTypeError(f'--shard needs K/N with 1 <= K <= N, not {text}')
    return int(match.group(1)), int(match.group(2))


def selected(group, shard):
    """The variants of a group, or of one shard of it."""
    variants = [v for v in VARIANTS if group_of(v[1]) == group]
    if shard is None:
        return variants
    k, n = shard
    return [v for i, v in enumerate(variants) if i % n == k - 1]


def base_check(lean, work, build, failed):
    """Parts 1 and 2: the build of each file with warnings as errors, and the axioms."""
    shutil.copytree(SOURCE, work / 'Talia')
    bad, output = build_all(lean, work, build)
    print(f'proofs: {"PASS" if bad is None else "FAIL in " + bad}', flush=True)
    if bad is not None:
        failed.append(f'build {bad}: {output}')
        return False
    used = set(re.findall(r'[A-Za-z_.]+', ' '.join(re.findall(r'\[(.*?)\]', output))))
    count = output.count('depends on axioms') + output.count('does not depend on any axioms')
    print(f'axioms of {count} theorems: {sorted(used)}', flush=True)
    if used - ALLOWED_AXIOMS or 'sorryAx' in output or count != THEOREM_COUNT:
        failed.append(f'axioms: {output}')
    return True


def run_variants(lean, temp, build, variants, failed, kinds, gate=None):
    """Part 3 for these variants, each on a copy of the sources and of the base build."""
    for name, file, before, after in variants:
        began = time.time()
        folder = temp / re.sub(r'\W+', '-', name)[:120]
        shutil.copytree(SOURCE, folder / 'Talia')
        text = (folder / 'Talia' / file).read_text(encoding='utf-8')
        if text.count(before) != 1:
            failed.append(f'variant {name}: no longer matches uniquely')
            print(f'variant {name}: NO MATCH')
            continue
        (folder / 'Talia' / file).write_text(text.replace(before, after), encoding='utf-8')
        # The files before the changed file are unchanged: their build is the build of the
        # library itself.
        shutil.copytree(build, folder / '.build')
        bad, out = build_all(lean, folder, folder / '.build', ORDER.index(file), gate)
        print(f'variant {name}: {"rejected in " + bad if bad else "NOT REJECTED"}')
        if bad:
            # The kind of the rejection and the first error, so that a reader sees which proof
            # broke. A lint or a timeout does not count as a rejection.
            kind, first = rejection(out)
            kinds[kind] = kinds.get(kind, 0) + 1
            print(f'  kind: {kind} ({time.time() - began:.0f} s)')
            print(f'  {first[:160]}', flush=True)
            if kind not in ('proof failure', 'kernel says false'):
                failed.append(f'variant {name}: rejected only by {kind}')
        if bad is None:
            failed.append(f'variant {name} was not rejected')
        # Each variant has its own copy of the build: remove it, or 253 copies fill the disk.
        shutil.rmtree(folder, ignore_errors=True)


def run_units(lean, build):
    """Each unit of UNITS as its own call with the base build; a line per unit with its time.
    The names of the failed units."""
    failed = []
    times = []
    for group, shard in UNITS:
        unit = group + (f' {shard[0]}/{shard[1]}' if shard else '')
        command = [sys.executable, str(Path(__file__).resolve()), '--lean', lean,
                   '--group', group, '--build', str(build)]
        if shard:
            command += ['--shard', f'{shard[0]}/{shard[1]}']
        began = time.time()
        # Its own process group, so that a unit stopped at its limit stops its lean child too.
        child = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, encoding='utf-8', start_new_session=True)
        try:
            text, _ = child.communicate(timeout=UNIT_TIMEOUT)
            status = child.returncode
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            text, _ = child.communicate()
            text += f'\nunit {unit}: stopped at the limit of {UNIT_TIMEOUT} s'
            status = 'timeout'
        spent = time.time() - began
        print(text, end='' if text.endswith('\n') else '\n')
        word = 'PASS' if status == 0 else f'FAIL ({status})'
        print(f'unit {unit}: {word} in {spent / 60:.1f} min', flush=True)
        times.append(f'{unit} {spent / 60:.1f} min {word}')
        if status != 0:
            failed.append(unit)
    print('units: ' + '; '.join(times))
    return failed


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--lean', default=lean_default(ROOT))
    parser.add_argument('--group', choices=GROUPS + ['base'],
                        help='run the variants of one group only (base: no variant)')
    parser.add_argument('--shard', type=shard_of, help='K/N: one shard of the group')
    builds = parser.add_mutually_exclusive_group()
    builds.add_argument('--build', type=Path,
                        help='the build of an earlier call of parts 1 and 2: skip them')
    builds.add_argument('--save-build', type=Path,
                        help='a new folder: keep the build of parts 1 and 2 in it')
    parser.add_argument('--heavy-gate', type=Path,
                        help='a folder of slot-* files: a compile of a file of HEAVY_FILES in a '
                             'variant takes one slot, shared with the other calls that name it')
    args = parser.parse_args()
    if args.group is None and (args.shard or args.build or args.save_build):
        parser.error('--shard, --build and --save-build need --group')
    if args.save_build is not None and args.save_build.exists():
        parser.error(f'--save-build needs a new folder: {args.save_build} exists')
    if args.group == 'base' and args.shard:
        parser.error('--shard needs a group with variants')
    failed = []
    kinds = {}
    for name in ORDER:
        if FORBIDDEN.search(code_only((SOURCE / name).read_text(encoding='utf-8'))):
            failed.append(f'{name}: a forbidden proof escape')
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        if args.build is not None:
            build = args.build
        else:
            began = time.time()
            build = args.save_build.resolve() if args.save_build else temp / 'build'
            built = base_check(args.lean, temp / 'main', build, failed)
            print(f'parts 1 and 2: {(time.time() - began) / 60:.1f} min', flush=True)
            if not built:
                args.group = 'base'
        if args.group is None:
            units = run_units(args.lean, build)
            failed += [f'unit {unit}' for unit in units]
            print(f'all: {len(UNITS)} units, {len(VARIANTS)} variants')
        else:
            variants = [] if args.group == 'base' else selected(args.group, args.shard)
            run_variants(args.lean, temp, build, variants, failed, kinds, Gate(args.heavy_gate))
            unit = args.group + (f' {args.shard[0]}/{args.shard[1]}' if args.shard else '')
            print(f'group {unit}: {len(variants)} of {len(VARIANTS)} variants; rejections by '
                  f'kind: {dict(sorted(kinds.items()))}')
    for line in failed:
        print(f'FAIL {line}')
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main())
