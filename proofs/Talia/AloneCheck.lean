import Talia.Alone
import Talia.Enabled
import Talia.TemporalRead

/-!
# The check "each call of the entry is a step of the cell alone"

The code checks the condition
that `Alone.lean` names for "P of the cell alone carries over to `a.P`", and warns at the
call where it fails. The verdict of `a.P` does not change.

The model. A cell (`Cell`) has named actions, each a relation with a parameter value, and a
`step` block: the set of (action, parameter value) pairs that it takes in a state
(`takes`). `step { inc }` takes `inc`; `step { choose k in 1..2 { go(k) } }` takes `go(1)`
and `go(2)`; `step { require n < 1  inc }` takes `inc` in the states with `n < 1`. The cell
alone (`Cell.alone`) is the cell at the SAME values of its `param`s as the instance: a
`Cell` is the cell with its params fixed. The entry is any model `M` with the calls that it
makes on the instance (`calls`, the guard of the entry included).

- S1 (`S1_refines`, `S1_carry`): `CallsWithinStep`, `OnlyThroughCalls` and `InitsAgree` give
  R, so an invariant and a step invariant of the cell alone hold as `a.P`, and a witness of
  `a.r` is a witness in the cell alone.
- S2 (`S2_no_converse`): they do not give the converse, the carry-over of a `reach`, or the
  carry-over of a temporal property.
- S3: what the check must flag (`S3_outside_action`, `S3_outside_value`, `S3_step_guard`).

Not covered by this model: a `step` block of the cell that takes two actions in one step (a
sequence), and a cell whose `step` block was not written (then there is no cell alone).
Under `maps` the entry makes no call: `refines` checks R itself, and this check adds
nothing there.
-/

set_option linter.unusedSectionVars false

namespace Talia

section Check

variable {Act K S α D E : Type}

/-- A cell at fixed values of its params: its initial states, its actions (`rel a k` is the
action `a` with the parameter value `k`, its guard included) and its `step` block (`takes s
a k`: in the state `s` the block takes `a(k)`; a `require` of the block and the domain of a
`choose` are in it). A `next` written in the `step` block is an action without a name. -/
structure Cell (Act K S : Type) where
  init : S → Prop
  rel : Act → K → S → S → Prop
  takes : S → Act → K → Prop

/-- The cell alone: what `talia check cell.tal` runs, at the same param values. -/
def Cell.alone (c : Cell Act K S) : Sys S :=
  ⟨c.init, fun s t => ∃ a k, c.takes s a k ∧ c.rel a k s t⟩

/-- ASSUMPTION: each call `a(k)` that the entry makes on
the instance in a state is a pair that the cell's `step` block takes in that state. A guard
of the entry is allowed: it only removes calls. -/
def CallsWithinStep (c : Cell Act K S) (obs : α → S) (calls : Act → K → α → Prop) : Prop :=
  ∀ a k x, calls a k x → c.takes (obs x) a k

/-- The comparison of the pairs alone, with the guard of the cell's `step` block ignored:
each call of the entry is a pair that the block takes in some state. It is not sufficient
(`S3_step_guard`). -/
def PairsWithinStep (c : Cell Act K S) (calls : Act → K → α → Prop) : Prop :=
  ∀ a k x, calls a k x → ∃ s, c.takes s a k

/-- ASSUMPTION the cell's `step` block has no guard of its own: the pairs that it takes do
not depend on the state (no `require` in the block, no `choose` over a state). -/
def StepUnguarded (c : Cell Act K S) : Prop :=
  ∀ s s' a k, c.takes s a k → c.takes s' a k

/-- ASSUMPTION the entry changes the state of the instance only through its calls: each
reachable step leaves the instance as it was, or is a call `a(k)` of the entry that runs the
action. The entry writes an instance only through its actions. -/
def OnlyThroughCalls (M : Sys α) (c : Cell Act K S) (obs : α → S)
    (calls : Act → K → α → Prop) : Prop :=
  ∀ x y, M.Reach x → M.step x y → obs y = obs x ∨ ∃ a k, calls a k x ∧ c.rel a k (obs x) (obs y)

/-- ASSUMPTION the instance starts as the cell alone starts: the same `init`, at the same
param values. -/
def InitsAgree (M : Sys α) (c : Cell Act K S) (obs : α → S) : Prop :=
  ∀ x, M.init x → c.init (obs x)

/-- The pair comparison is the check when the cell's `step` block has no guard of its own. -/
theorem pairs_within {c : Cell Act K S} {obs : α → S} {calls : Act → K → α → Prop}
    (hU : StepUnguarded c) (hP : PairsWithinStep c calls) : CallsWithinStep c obs calls :=
  fun a k x h => let ⟨s, hs⟩ := hP a k x h; hU s (obs x) a k hs

/-- S1: when each call of the entry is a pair of the cell's `step` block, the entry changes
the instance only through its calls, and the initial states agree, the model meets R for the
cell alone. -/
theorem S1_refines {M : Sys α} {c : Cell Act K S} {obs : α → S} {calls : Act → K → α → Prop}
    (hI : InitsAgree M c obs) (hO : OnlyThroughCalls M c obs calls)
    (hW : CallsWithinStep c obs calls) : RefinesObs M c.alone obs := by
  refine ⟨hI, fun x y hx hs => ?_⟩
  rcases hO x y hx hs with he | ⟨a, k, hc, hr⟩
  · exact Or.inl he
  · exact Or.inr ⟨a, k, hW a k x hc, hr⟩

/-- S1, what "no warning" means: each invariant of the cell alone holds as `a.P`, each step
invariant of the cell alone holds as the framed `a.P`, and each witness of `a.r` is a
witness of `r` in the cell alone (so "Unreachable in the cell alone" carries over). -/
theorem S1_carry {M : Sys α} {c : Cell Act K S} {obs : α → S} {calls : Act → K → α → Prop}
    (hI : InitsAgree M c obs) (hO : OnlyThroughCalls M c obs calls)
    (hW : CallsWithinStep c obs calls) :
    (∀ P, StateJob c.alone P → StateJob M (fun x => P (obs x))) ∧
      (∀ P, StepJob c.alone P → StepJob M (framed obs P)) ∧
      (∀ r, ReachJob M (fun x => r (obs x)) → ReachJob c.alone r) :=
  have h := refines_alone (S1_refines hI hO hW)
  ⟨(alone_inv_iff M c.alone obs).2 h.1, (alone_step_iff M c.alone obs).2 h.2,
    (alone_reach_iff M c.alone obs).2 h.1⟩

/-- S1 for an indexed instance `inst cs[i in D]`: the three conditions at each index give R
at each index. -/
theorem S1_indexed {M : Sys ((D → S) × E)} {c : Cell Act K S}
    {calls : D → Act → K → (D → S) × E → Prop}
    (hI : ∀ i, InitsAgree M c (at_ i)) (hO : ∀ i, OnlyThroughCalls M c (at_ i) (calls i))
    (hW : ∀ i, CallsWithinStep c (at_ i) (calls i)) : Refines M c.alone :=
  fun i => S1_refines (hI i) (hO i) (hW i)

end Check

/-! ### S2: what the check does not give -/

/-- The counter as a cell: `step { inc }`. -/
def incCell : Cell Unit Unit Nat :=
  ⟨fun s => s = 0, fun _ _ s t => t = s + 1, fun _ _ _ => True⟩

/-- A reachable state of the entry that never moves is 0. -/
theorem stays_reach {x : Nat} (hx : stays.Reach x) : x = 0 := by
  obtain ⟨x0, h0, hstar⟩ := hx
  cases hstar with
  | refl => exact h0
  | tail _ hs => exact hs.elim

/-- S2: an entry that never calls `a.inc` (a guard that is always false) passes the check,
and: (1) `a.P` holds for `P = (n == 0)` while `P` fails on the cell alone (no converse);
(2) `n == 1` is reachable in the cell alone and `a.r` is Unreachable (a `reach` does not
carry over); (3) the cell alone with `fair inc` meets `always { eventually { grows } }` and
the instance does not (a temporal property does not carry over: it needs `FairTransfers`). -/
theorem S2_no_converse :
    (InitsAgree stays incCell id ∧
      OnlyThroughCalls stays incCell id (fun _ _ _ => False) ∧
      CallsWithinStep incCell (id : Nat → Nat) (fun _ _ _ => False)) ∧
    (StateJob stays (fun n => n = 0) ∧ ¬ StateJob incCell.alone (fun n => n = 0)) ∧
    (ReachJob incCell.alone (fun n => n = 1) ∧ ¬ ReachJob stays (fun n => n = 1)) ∧
    (TemporalJob incCell.alone (WF (fun _ => True) incCell.alone.step)
        (often (angleStep grows)) ∧
      ¬ TemporalJob stays (fun _ => True) (often (angleStep grows))) := by
  have h1 : incCell.alone.Reach 1 :=
    Sys.Reach.step (Sys.Reach.init (M := incCell.alone) (x := 0) rfl) ⟨(), (), trivial, rfl⟩
  refine ⟨⟨fun _ h => h, fun _ _ _ hs => hs.elim, fun _ _ _ h => h.elim⟩,
    ⟨fun _ hx => stays_reach hx, fun h => ?_⟩, ⟨⟨1, h1, rfl⟩, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · exact absurd (h 1 h1) (by decide)
  · obtain ⟨x, hx, hr⟩ := h
    have e0 : x = 0 := stays_reach hx
    have e1 : x = 1 := hr
    omega
  · intro τ _ hw n
    obtain ⟨i, hni, hs⟩ := hw ⟨0, fun _ _ => trivial⟩ n
    obtain ⟨_, _, _, hst⟩ := hs
    have hs' : τ (i + 1) = τ i + 1 := hst
    refine ⟨i, hni, ?_, ?_⟩
    · show τ (i + 1) ≠ τ i
      omega
    · show τ i < τ (i + 1)
      omega
  · obtain ⟨i, _, hc⟩ := h (fun _ => 0) ⟨rfl, fun _ => Or.inl rfl⟩ trivial 0
    exact hc.1 rfl

/-! ### S3: what the check must flag -/

/-- The cell of `outside_call`: `inc` (`false`) and `reset` (`true`); `step { inc }`. -/
def resetCell : Cell Bool Unit Nat :=
  ⟨fun s => s = 0,
    fun a _ s t => (a = false ∧ s < 2 ∧ t = s + 1) ∨ (a = true ∧ t = 5),
    fun _ a _ => a = false⟩

/-- An entry that calls each action of `resetCell`: `step { a.inc  a.reset }`. -/
def callsBoth : Sys Nat := ⟨fun s => s = 0, fun s t => ∃ a k, resetCell.rel a k s t⟩

/-- S3 (a): a call of an action that the cell's `step` never takes. The initial states agree
and the entry changes the instance only through its calls; the check fails at `a.reset`;
`small` holds on the cell alone and `a.small` fails. -/
theorem S3_outside_action :
    InitsAgree callsBoth resetCell id ∧
      OnlyThroughCalls callsBoth resetCell id (fun _ _ _ => True) ∧
      ¬ CallsWithinStep resetCell (id : Nat → Nat) (fun _ _ _ => True) ∧
      StateJob resetCell.alone (fun n => n ≤ 2) ∧ ¬ StateJob callsBoth (fun n => n ≤ 2) := by
  have hsmall : StateJob resetCell.alone (fun n => n ≤ 2) := by
    refine Sys.Reach.induct (M := resetCell.alone) (fun x h => ?_) (fun x y _ ih hs => ?_)
    · have h' : x = 0 := h
      show x ≤ 2
      omega
    · obtain ⟨a, _, ha, hr⟩ := hs
      have ha' : a = false := ha
      show y ≤ 2
      rcases hr with ⟨_, h1, h2⟩ | ⟨h, _⟩
      · omega
      · rw [ha'] at h
        exact absurd h (by decide)
  have h5 : callsBoth.Reach 5 :=
    Sys.Reach.step (Sys.Reach.init (M := callsBoth) (x := 0) rfl)
      ⟨true, (), Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨fun _ h => h, fun _ _ _ hs => ?_, fun h => ?_, hsmall, fun h => ?_⟩
  · obtain ⟨a, k, hr⟩ := hs
    exact Or.inr ⟨a, k, trivial, hr⟩
  · have h' : true = false := h true () 0 trivial
    exact absurd h' (by decide)
  · exact absurd (h 5 h5) (by decide)

/-- A cell with `go(k)` that sets `n' = k`, and `step { choose k in 1..2 { go(k) } }`. -/
def goCell : Cell Unit Nat Nat :=
  ⟨fun s => s = 0, fun _ k _ t => t = k, fun _ _ k => k = 1 ∨ k = 2⟩

/-- An entry that calls `a.go(7)`. -/
def callsSeven : Sys Nat := ⟨fun s => s = 0, fun _ t => t = 7⟩

/-- S3 (b): a call with a parameter value outside the domain of the cell's `step`. The check
fails at `a.go(7)`; `n <= 2` holds on the cell alone and fails as `a.P`. -/
theorem S3_outside_value :
    InitsAgree callsSeven goCell id ∧
      OnlyThroughCalls callsSeven goCell id (fun _ k _ => k = 7) ∧
      ¬ CallsWithinStep goCell (id : Nat → Nat) (fun _ k _ => k = 7) ∧
      StateJob goCell.alone (fun n => n ≤ 2) ∧ ¬ StateJob callsSeven (fun n => n ≤ 2) := by
  have hsmall : StateJob goCell.alone (fun n => n ≤ 2) := by
    refine Sys.Reach.induct (M := goCell.alone) (fun x h => ?_) (fun x y _ ih hs => ?_)
    · have h' : x = 0 := h
      show x ≤ 2
      omega
    · obtain ⟨_, k, hk, hr⟩ := hs
      have hk' : k = 1 ∨ k = 2 := hk
      have hr' : y = k := hr
      show y ≤ 2
      omega
  have h7 : callsSeven.Reach 7 :=
    Sys.Reach.step (Sys.Reach.init (M := callsSeven) (x := 0) rfl) rfl
  refine ⟨fun _ h => h, fun _ _ _ hs => Or.inr ⟨(), 7, rfl, hs⟩, fun h => ?_, hsmall,
    fun h => ?_⟩
  · have h' : (7 : Nat) = 1 ∨ (7 : Nat) = 2 := h () 7 0 rfl
    omega
  · exact absurd (h 7 h7) (by decide)

/-- The counter with a guard in its `step` block: `step { require n < 1  inc }`. -/
def guardCell : Cell Unit Unit Nat :=
  ⟨fun s => s = 0, fun _ _ s t => t = s + 1, fun s _ _ => s < 1⟩

/-- S3 (c): a guard of the cell's `step` block that the entry does not keep. The entry calls
`a.inc` with no guard (the model is the counter). The comparison of the pairs alone passes
(`inc` is a pair of the block); `n <= 1` holds on the cell alone and fails as `a.P`. So the
check must compare the guard too, or accept only a `step` block without a guard
(`StepUnguarded`, `pairs_within`). -/
theorem S3_step_guard :
    InitsAgree counter guardCell id ∧
      OnlyThroughCalls counter guardCell id (fun _ _ _ => True) ∧
      PairsWithinStep guardCell (fun (_ : Unit) (_ : Unit) (_ : Nat) => True) ∧
      ¬ CallsWithinStep guardCell (id : Nat → Nat) (fun _ _ _ => True) ∧
      StateJob guardCell.alone (fun n => n ≤ 1) ∧ ¬ StateJob counter (fun n => n ≤ 1) := by
  have hsmall : StateJob guardCell.alone (fun n => n ≤ 1) := by
    refine Sys.Reach.induct (M := guardCell.alone) (fun x h => ?_) (fun x y _ ih hs => ?_)
    · have h' : x = 0 := h
      show x ≤ 1
      omega
    · obtain ⟨_, _, hg, hr⟩ := hs
      have hg' : x < 1 := hg
      have hr' : y = x + 1 := hr
      show y ≤ 1
      omega
  have h2 : counter.Reach 2 :=
    Sys.Reach.step (y := 2)
      (Sys.Reach.step (y := 1) (Sys.Reach.init (M := counter) (x := 0) rfl) rfl) rfl
  refine ⟨fun _ h => h, fun _ _ _ hs => Or.inr ⟨(), (), trivial, hs⟩,
    fun _ _ _ _ => ⟨0, Nat.zero_lt_one⟩, fun h => ?_, hsmall, fun h => ?_⟩
  · have h' : (1 : Nat) < 1 := h () () 1 trivial
    omega
  · exact absurd (h 2 h2) (by decide)

/-! ## A result of the module alone under its `constraint`

`talia check cell.tal` with `spec main { constraint n < 3 }` checks the cell alone under the
constraint: a state that fails `constraint` is checked but not expanded,
and a state that a step failing `action constraint` reaches is checked but not expanded.
`Cell.alone` is the search with no constraint; `Sys.constrain` is the search under one. An
instance is checked without the constraint of its module. The checker tests the constraint on
each reached state of the instance and the action constraint on each step that changes it
(`KeepsConstraint`), and warns where the instance breaks it. -/

section Constrained

variable {Act K S α D E : Type}

/-- The search of a module alone under a `constraint` `con` and an `action constraint` `act`
. A node is a state and a flag: the search expands the node. An initial
state is a node; it goes on when it meets `con`. A node that goes on takes each step of the
module, and the state that the step reaches is a node; it goes on when it meets `con` and the
step meets `act`. A node that does not go on is checked, but it takes no step. A spec with no
`constraint` has `con = True`, a spec with no `action constraint` has `act = True`
(`constrain_free`). -/
def Sys.constrain (C : Sys S) (con : S → Prop) (act : S → S → Prop) : Sys (S × Prop) :=
  ⟨fun x => C.init x.1 ∧ x.2 = con x.1,
    fun x y => x.2 ∧ C.step x.1 y.1 ∧ y.2 = (con y.1 ∧ act x.1 y.1)⟩

/-- ASSUMPTION (the hidden observation of the checker): each reached state of the model shows
a state of the instance that meets the constraint, and each reached step of the model that
changes the instance meets the action constraint. -/
def KeepsConstraint (M : Sys α) (obs : α → S) (con : S → Prop) (act : S → S → Prop) : Prop :=
  (∀ x, M.Reach x → con (obs x)) ∧
    (∀ x y, M.Reach x → M.step x y → obs x ≠ obs y → act (obs x) (obs y))

/-- With no constraint, the search under the constraint reaches the states of the module
alone, and no other. -/
theorem constrain_free (C : Sys S) (s : S) :
    (∃ p, (C.constrain (fun _ => True) (fun _ _ => True)).Reach (s, p)) ↔ C.Reach s := by
  constructor
  · rintro ⟨_, hr⟩
    have h : ∀ x, (C.constrain (fun _ => True) (fun _ _ => True)).Reach x → C.Reach x.1 :=
      Sys.Reach.induct (M := C.constrain (fun _ => True) (fun _ _ => True))
        (motive := fun x => C.Reach x.1) (fun _ h => Sys.Reach.init h.1)
        (fun _ _ _ ih hs => Sys.Reach.step ih hs.2.1)
    exact h _ hr
  · intro hs
    have h : ∀ t, C.Reach t → (C.constrain (fun _ => True) (fun _ _ => True)).Reach (t, True) :=
      Sys.Reach.induct (M := C) (motive := fun t =>
          (C.constrain (fun _ => True) (fun _ _ => True)).Reach (t, True))
        (fun _ h => Sys.Reach.init ⟨h, rfl⟩)
        (fun _ _ _ ih hst => Sys.Reach.step ih ⟨trivial, hst, (and_self True).symm⟩)
    exact ⟨True, h s hs⟩

/-- R for the module under the constraint: when R holds for the module alone and the model
keeps the constraint, R holds for the module alone under the constraint, and each state of
the instance is a node that goes on. -/
theorem keeps_refines {M : Sys α} {C : Sys S} {obs : α → S} {con : S → Prop}
    {act : S → S → Prop} (hR : RefinesObs M C obs) (hK : KeepsConstraint M obs con act) :
    RefinesObs M (C.constrain con act) (fun x => (obs x, True)) := by
  refine ⟨fun x hx => ⟨hR.1 x hx, (eq_true (hK.1 x (Sys.Reach.init hx))).symm⟩,
    fun x y hx hs => ?_⟩
  by_cases he : obs y = obs x
  · refine Or.inl ?_
    show (obs y, True) = (obs x, True)
    rw [he]
  · rcases hR.2 x y hx hs with h | h
    · exact absurd h he
    · exact Or.inr ⟨trivial, h,
        (eq_true ⟨hK.1 y (Sys.Reach.step hx hs), hK.2 x y hx hs (fun e => he e.symm)⟩).symm⟩

/-- C1 for any R (an instance, or `refines` with `maps`, where the mapped state is `obs`):
when the model keeps the constraint, each invariant and each step invariant of the module
alone UNDER the constraint holds on `obs`, and each witness of `r` on `obs` is a witness of
`r` in the module alone under the constraint (so "Unreachable under the constraint" carries
over). -/
theorem C1_of_refines {M : Sys α} {C : Sys S} {obs : α → S} {con : S → Prop}
    {act : S → S → Prop} (hR : RefinesObs M C obs) (hK : KeepsConstraint M obs con act) :
    (∀ P : S → Prop, StateJob (C.constrain con act) (fun x => P x.1) →
        StateJob M (fun x => P (obs x))) ∧
      (∀ P : S → S → Prop, StepJob (C.constrain con act) (framed Prod.fst P) →
        StepJob M (framed obs P)) ∧
      (∀ r : S → Prop, ReachJob M (fun x => r (obs x)) →
        ReachJob (C.constrain con act) (fun x => r x.1)) := by
  have h := refines_alone (keeps_refines hR hK)
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun r hr => ?_⟩
  · exact (alone_inv_iff M (C.constrain con act) _).2 h.1 (fun x => P x.1) hP
  · intro x y hx hs hne
    rcases (alone_step_iff M (C.constrain con act) _).2 h.2 (framed Prod.fst P) hP x y hx hs hne
      with e | e
    · exact Or.inl (congrArg Prod.fst e)
    · exact e
  · exact (alone_reach_iff M (C.constrain con act) _).2 h.1 (fun x => r x.1) hr

/-- C1, what "no warning" means for a module with a constraint: when each call of the model
on the instance is a step of the module alone (the conditions of `S1_carry`) and the instance
keeps the constraint (`KeepsConstraint`), the results of the module alone under the
constraint carry over: invariants, step invariants, and a `reach` Unreachable. -/
theorem C1_carry {M : Sys α} {c : Cell Act K S} {obs : α → S} {calls : Act → K → α → Prop}
    {con : S → Prop} {act : S → S → Prop}
    (hI : InitsAgree M c obs) (hO : OnlyThroughCalls M c obs calls)
    (hW : CallsWithinStep c obs calls) (hK : KeepsConstraint M obs con act) :
    (∀ P : S → Prop, StateJob (c.alone.constrain con act) (fun x => P x.1) →
        StateJob M (fun x => P (obs x))) ∧
      (∀ P : S → S → Prop, StepJob (c.alone.constrain con act) (framed Prod.fst P) →
        StepJob M (framed obs P)) ∧
      (∀ r : S → Prop, ReachJob M (fun x => r (obs x)) →
        ReachJob (c.alone.constrain con act) (fun x => r x.1)) :=
  C1_of_refines (S1_refines hI hO hW) hK

/-- C1 for an indexed instance `inst cs[i in D]`: the conditions at each index give the
results at each index. The checker tests the constraint at each index. -/
theorem C1_indexed {M : Sys ((D → S) × E)} {c : Cell Act K S}
    {calls : D → Act → K → (D → S) × E → Prop} {con : S → Prop} {act : S → S → Prop}
    (hI : ∀ i, InitsAgree M c (at_ i)) (hO : ∀ i, OnlyThroughCalls M c (at_ i) (calls i))
    (hW : ∀ i, CallsWithinStep c (at_ i) (calls i))
    (hK : ∀ i, KeepsConstraint M (at_ i) con act) :
    (∀ P : S → Prop, StateJob (c.alone.constrain con act) (fun x => P x.1) → csInv M P) ∧
      (∀ P : S → S → Prop, StepJob (c.alone.constrain con act) (framed Prod.fst P) →
        csStep M P) ∧
      (∀ (r : S → Prop) i, ReachJob M (fun x => r (x.1 i)) →
        ReachJob (c.alone.constrain con act) (fun x => r x.1)) := by
  refine ⟨fun P hP x hx i => ?_, fun P hP x y hx hs hne i => ?_, fun r i hr => ?_⟩
  · exact (C1_carry (hI i) (hO i) (hW i) (hK i)).1 P hP x hx
  · exact (C1_carry (hI i) (hO i) (hW i) (hK i)).2.1 P hP x y hx hs hne
  · exact (C1_carry (hI i) (hO i) (hW i) (hK i)).2.2 r hr

end Constrained

/-- C2 (a): the instance breaks the constraint. `cell.tal` is `incCell` (`step { inc }`,
`n' = n + 1`) with `spec main { constraint n < 3 }`; `invariant small { n <= 3 }` holds for
it alone under the constraint (3 is checked and not expanded). `main.tal` calls `a.inc` with
no bound: the model is `counter`. Each call is a step of the cell alone (the conditions of
`S1_carry` hold), the instance reaches 3, which the constraint excludes, and `a.small` fails
at 4. -/
theorem C2_broken :
    InitsAgree counter incCell id ∧
      OnlyThroughCalls counter incCell id (fun _ _ _ => True) ∧
      CallsWithinStep incCell (id : Nat → Nat) (fun _ _ _ => True) ∧
      ¬ KeepsConstraint counter (id : Nat → Nat) (fun n => n < 3) (fun _ _ => True) ∧
      StateJob (incCell.alone.constrain (fun n => n < 3) (fun _ _ => True))
        (fun x => x.1 ≤ 3) ∧
      ¬ StateJob counter (fun n => n ≤ 3) := by
  have hcon : ∀ x, (incCell.alone.constrain (fun n => n < 3) (fun _ _ => True)).Reach x →
      x.1 ≤ 3 ∧ (x.2 → x.1 < 3) := by
    refine Sys.Reach.induct (M := incCell.alone.constrain (fun n => n < 3) (fun _ _ => True))
      (fun x h => ?_) (fun x y _ ih hs => ?_)
    · obtain ⟨h1, _⟩ := h
      have h1' : x.1 = 0 := h1
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨hgo, ⟨_, _, _, hr⟩, hy⟩ := hs
      have hr' : y.1 = x.1 + 1 := hr
      have hx : x.1 < 3 := ih.2 hgo
      exact ⟨by omega, fun h => (Eq.mp hy h).1⟩
  have h3 : counter.Reach 3 :=
    Sys.Reach.step (y := 3) (Sys.Reach.step (y := 2)
      (Sys.Reach.step (y := 1) (Sys.Reach.init (M := counter) (x := 0) rfl) rfl) rfl) rfl
  have h4 : counter.Reach 4 := Sys.Reach.step (y := 4) h3 rfl
  refine ⟨fun _ h => h, fun _ _ _ hs => Or.inr ⟨(), (), trivial, hs⟩, fun _ _ _ _ => trivial,
    fun h => ?_, fun x hx => (hcon x hx).1, fun h => ?_⟩
  · exact absurd (h.1 3 h3 : 3 < 3) (by decide)
  · exact absurd (h 4 h4 : 4 ≤ 3) (by decide)

/-- C2 (b): the same with `action constraint n' <= 2` in the place of the constraint: the cell
alone under it reaches 3 by a step that fails it, and stops there; the instance takes that
step (from 2 to 3) and goes on to 4. -/
theorem C2_broken_act :
    ¬ KeepsConstraint counter (id : Nat → Nat) (fun _ => True) (fun _ t => t ≤ 2) ∧
      StateJob (incCell.alone.constrain (fun _ => True) (fun _ t => t ≤ 2))
        (fun x => x.1 ≤ 3) ∧
      ¬ StateJob counter (fun n => n ≤ 3) := by
  have hcon : ∀ x, (incCell.alone.constrain (fun _ => True) (fun _ t => t ≤ 2)).Reach x →
      x.1 ≤ 3 ∧ (x.2 → x.1 ≤ 2) := by
    refine Sys.Reach.induct (M := incCell.alone.constrain (fun _ => True) (fun _ t => t ≤ 2))
      (fun x h => ?_) (fun x y _ ih hs => ?_)
    · obtain ⟨h1, _⟩ := h
      have h1' : x.1 = 0 := h1
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨hgo, ⟨_, _, _, hr⟩, hy⟩ := hs
      have hr' : y.1 = x.1 + 1 := hr
      have hx : x.1 ≤ 2 := ih.2 hgo
      exact ⟨by omega, fun h => (Eq.mp hy h).2⟩
  have h2 : counter.Reach 2 :=
    Sys.Reach.step (y := 2) (Sys.Reach.step (y := 1)
      (Sys.Reach.init (M := counter) (x := 0) rfl) rfl) rfl
  have h4 : counter.Reach 4 :=
    Sys.Reach.step (y := 4) (Sys.Reach.step (y := 3) h2 rfl) rfl
  refine ⟨fun h => ?_, fun x hx => (hcon x hx).1, fun h => ?_⟩
  · exact absurd (h.2 2 3 h2 rfl (by decide) : 3 ≤ 2) (by decide)
  · exact absurd (h 4 h4 : 4 ≤ 3) (by decide)

end Talia
