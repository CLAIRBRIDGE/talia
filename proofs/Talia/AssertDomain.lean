import Talia.Assert
import Talia.AloneCheck

/-!
# An `assert` under `maps`, in an action with a parameter: which values

The assert is a job (the chosen rule): it is checked on each step of the entry
whose mapped values fit a call of the module's own `step` block, as `refines` reads them.

The model is the module of `AloneCheck.lean`: `c.calls go s k` is `c.takes s go k`, the calls
of `go` that the cell's `step` block takes in `s` (`step { choose k in 1..2 { go(k) } }`
takes `k = 1` and `k = 2`). The plain form is the cell alone, `c.alone`; its assert job reads
the same calls (`assertPlain`).

- Option A, D-b (`assertMapped` with `c.calls go`): the calls of the cell's `step` block.
- "All values of the type", D-a (`assertMapped` with `calls := fun _ _ => True`).
- Option B (`assertMapped` of `restrict a range`): the values of a declared finite range.

Results: A equals the plain form in the free case exactly when the rest of the action can be
taken (`D21_A_free`, `D21_A_free_exact`). "All values" and B are stricter than the plain
form: they fail on a value that the plain form never runs (`D21_all_values_stricter`,
`D21_B_stricter`). B equals A when the `step` block calls every value of the range
(`D21_B_eq_A`).
-/

set_option linter.unusedSectionVars false

namespace Talia

section Domain

variable {α K S Act : Type}

/-- ASSUMPTION in each reachable state, for each value that the `step` block calls and whose
path reaches the assert, the part of the action after the assert can be taken.
`RestEnabled` of the core on the reachable states and the called values. -/
def RestEnabledAt (C : Sys S) (calls : S → K → Prop) (a : Action K S) : Prop :=
  ∀ s k, C.Reach s → calls s k → a.before k s → ∃ t, a.rest k s t

def Cell.calls {Act : Type} (c : Cell Act K S) (go : Act) : S → K → Prop := fun s k => c.takes s go k

def Cell.Runs {Act : Type} (c : Cell Act K S) (go : Act) (a : Action K S) : Prop :=
  ∀ k s t, c.rel go k s t ↔ a.fits k s t

/-- The action with a declared range of its parameter (`go(k: 1..2)`): the range is a part
of what the path reads before the assert. -/
def restrict (a : Action K S) (range : K → Prop) : Action K S :=
  ⟨fun k s => range k ∧ a.before k s, a.cond, a.rest⟩

/-- The job with all values of the type implies the job of option A. -/
theorem D21_all_implies_A {M : Sys α} {obs : α → S} {a : Action K S} (calls : S → K → Prop)
    (h : assertMapped M obs (fun _ _ => True) a) : assertMapped M obs calls a :=
  fun x y k hx hs _ hf => h x y k hx hs trivial hf

/-- Option A, from the plain form: when each reachable mapped state is a reachable
state of the cell, the plain assert job gives the job of option A. -/
theorem D21_A_of_cell {M : Sys α} {c : Cell Act K S} {go : Act} {obs : α → S}
    {a : Action K S} (hR : MappedReach M c.alone obs) (h : assertPlain c.alone (c.calls go) a) :
    assertMapped M obs (c.calls go) a :=
  fun x _ k hx _ hc hf => h (obs x) k (hR x hx) hc hf.1

theorem D21_A_of_refines {M : Sys α} {c : Cell Act K S} {go : Act} {obs : α → S}
    {a : Action K S} (hR : RefinesObs M c.alone obs) (h : assertPlain c.alone (c.calls go) a) :
    assertMapped M obs (c.calls go) a :=
  D21_A_of_cell (refines_alone hR).1 h

/-- Option A, to the plain form: under `StepsCover`, the job of option A gives the
plain assert job. -/
theorem D21_A_to_cell {M : Sys α} {c : Cell Act K S} {go : Act} {obs : α → S}
    {a : Action K S} (hC : StepsCover M c.alone obs (c.calls go) a) (h : assertMapped M obs (c.calls go) a) :
    assertPlain c.alone (c.calls go) a := by
  intro s k hs hc hb
  obtain ⟨x, y, hx, hxy, hobs, hrest⟩ := hC s k hs hc hb
  subst hobs
  exact h x y k hx hxy hc ⟨hb, hrest⟩

/-- Case (a): in the free case (the entry is the cell with its `step` block), when the rest
of the action can be taken (`RestEnabledAt`), the job of option A equals the plain assert
job. -/
theorem D21_A_free (c : Cell Act K S) (go : Act) (a : Action K S) (hrel : c.Runs go a)
    (hE : RestEnabledAt c.alone (c.calls go) a) :
    assertMapped c.alone id (c.calls go) a ↔ assertPlain c.alone (c.calls go) a := by
  constructor
  · intro h
    refine D21_A_to_cell (M := c.alone) (obs := id) ?_ h
    intro s k hs hc hb
    obtain ⟨t, ht⟩ := hE s k hs hc hb
    exact ⟨s, t, hs, ⟨go, k, hc, (hrel k s t).mpr ⟨hb, ht⟩⟩, rfl, ht⟩
  · intro h
    exact D21_A_of_cell (fun x hx => hx) h

/-- Case (a), the assumption is exact: in the free case, the job of option A equals the plain
assert job for EVERY condition of the assert exactly when the rest of the action can be
taken. -/
theorem D21_A_free_exact (c : Cell Act K S) (go : Act) (a : Action K S) (runs : c.Runs go a) :
    (∀ cond : K → S → Prop,
        assertMapped c.alone id (c.calls go) ⟨a.before, cond, a.rest⟩ ↔
          assertPlain c.alone (c.calls go) ⟨a.before, cond, a.rest⟩) ↔
      RestEnabledAt c.alone (c.calls go) a := by
  constructor
  · intro h s k hs hc hb
    exact (h (fun k s => ∃ t, a.rest k s t)).1 (fun x y k' _ _ _ hf => ⟨y, hf.2⟩) s k hs hc hb
  · intro hE cond
    exact D21_A_free c go ⟨a.before, cond, a.rest⟩ runs hE

/-- `go(k: Int)`: `require n == 0`, `assert not_two { k != 2 }`, `next { n' = 1 }`. -/
def goK : Action Nat Nat where
  before _ n := n = 0
  cond k _ := k ≠ 2
  rest _ _ t := t = 1

/-- The cell with `step { go(1) }`. -/
def goOneCell : Cell Unit Nat Nat := ⟨fun n => n = 0, fun _ k => goK.fits k, fun _ _ k => k = 1⟩

/-- Case (b) and (c): with `step { go(1) }`, the step from `n = 0` to `n = 1` fits `go(2)`
too, and `not_two` is false for 2. The plain form never runs `go(2)`: its assert job holds.
The job of option A holds: it does not report the value 2, and that is equal to the plain
form, not a miss. The job with all values of the type FAILS where the plain form passes. -/
theorem D21_all_values_stricter :
    assertPlain goOneCell.alone (goOneCell.calls ()) goK ∧
      assertMapped goOneCell.alone id (goOneCell.calls ()) goK ∧
      ¬ assertMapped goOneCell.alone id (fun _ _ => True) goK := by
  refine ⟨fun s k _ hc _ => ?_, fun x y k _ _ hc _ => ?_, fun h => ?_⟩
  · have h : k = 1 := hc
    show k ≠ 2
    omega
  · have h : k = 1 := hc
    show k ≠ 2
    omega
  · have h0 : goOneCell.alone.Reach 0 := Sys.Reach.init (M := goOneCell.alone) rfl
    have hs : goOneCell.alone.step 0 1 := ⟨(), 1, rfl, rfl, rfl⟩
    have hc : (2 : Nat) ≠ 2 := h 0 1 2 h0 hs trivial ⟨rfl, rfl⟩
    exact hc rfl

/-- Case (d), option B is the job with all values, on the declared range: the job of the
action with the range `go(k: 1..2)` is the job of option A with the range in the place of
the values of the `step` block. -/
theorem D21_B_is_range (M : Sys α) (obs : α → S) (a : Action K S) (range : K → Prop) :
    assertMapped M obs (fun _ _ => True) (restrict a range) ↔ assertMapped M obs (fun _ k => range k) a :=
  ⟨fun h x y k hx hs hc hf => h x y k hx hs trivial ⟨⟨hc, hf.1⟩, hf.2⟩,
    fun h x y k hx hs _ hf => h x y k hx hs hf.1.1 ⟨hf.1.2, hf.2⟩⟩

/-- Case (d): option B implies option A, because the `step` block can call only values of the
range. -/
theorem D21_B_implies_A {M : Sys α} {obs : α → S} {a : Action K S} {range : K → Prop}
    {calls : S → K → Prop} (hsub : ∀ s k, calls s k → range k)
    (h : assertMapped M obs (fun _ k => range k) a) : assertMapped M obs calls a :=
  fun x y k hx hs hc hf => h x y k hx hs (hsub _ _ hc) hf

/-- Case (d): option B equals option A when the `step` block calls every value of the range
in every state. -/
theorem D21_B_eq_A {M : Sys α} {obs : α → S} {a : Action K S} {range : K → Prop}
    {calls : S → K → Prop} (hsub : ∀ s k, calls s k → range k)
    (hall : ∀ s k, range k → calls s k) :
    assertMapped M obs (fun _ k => range k) a ↔ assertMapped M obs calls a :=
  ⟨D21_B_implies_A hsub, fun h x y k hx hs hc hf => h x y k hx hs (hall _ _ hc) hf⟩

/-- Case (d), option B is stricter than the plain form: with `go(k: 1..2)` and
`step { go(1) }`, the plain assert job and option A hold, and option B fails on the value 2,
which the plain form never runs. -/
theorem D21_B_stricter :
    assertPlain goOneCell.alone (goOneCell.calls ()) goK ∧
      assertMapped goOneCell.alone id (goOneCell.calls ()) goK ∧
      ¬ assertMapped goOneCell.alone id (fun _ _ => True) (restrict goK (fun k => k = 1 ∨ k = 2)) := by
  refine ⟨D21_all_values_stricter.1, D21_all_values_stricter.2.1, fun h => ?_⟩
  have h0 : goOneCell.alone.Reach 0 := Sys.Reach.init (M := goOneCell.alone) rfl
  have hs : goOneCell.alone.step 0 1 := ⟨(), 1, rfl, rfl, rfl⟩
  have hc : (2 : Nat) ≠ 2 := h 0 1 2 h0 hs trivial ⟨⟨Or.inr rfl, rfl⟩, rfl⟩
  exact hc rfl

end Domain

end Talia
