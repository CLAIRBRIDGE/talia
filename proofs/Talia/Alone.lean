import Talia.Frame

/-!
# What "the cell alone" must be for a property of the cell to carry over to an instance

The job `a.P` is always a property of the composed model (`StateJob M`,
`StepJob M` with the frame, `ReachJob M`); it never reads the cell alone. The cell alone
`C` (its `init` and its `step` block, what `talia check cell.tal` runs) enters only the
theorems "P of the cell alone gives `a.P`" (`G3_of_cell`, `G4_of_cell`, `P2_plain`,
`G5_to_cell`), through the assumption `RefinesObs`.

This file gives the exact condition for each of them: `MappedReach` (each reachable state of
the model shows a reachable state of the cell alone) and `StepsInAlone` (each reachable step
that changes the instance is a reachable step of the cell alone). It shows that an entry
that calls an action of the cell that the cell's `step` never takes breaks them, while the
`step` block is well formed. So a compile check of the `step` block is not sufficient for
them; it is needed only for the cell alone to be a model at all.
-/

set_option linter.unusedSectionVars false

namespace Talia

section Alone

variable {α S : Type}

/-- ASSUMPTION each reachable step of the model that changes the instance is a step of the
cell alone from a reachable state of the cell alone. -/
def StepsInAlone (M : Sys α) (C : Sys S) (obs : α → S) : Prop :=
  ∀ x y, M.Reach x → M.step x y → obs x ≠ obs y → C.Reach (obs x) ∧ C.step (obs x) (obs y)

/-- Every invariant of the cell alone holds as `a.P` exactly when each reachable state of
the model shows a reachable state of the cell alone. -/
theorem alone_inv_iff (M : Sys α) (C : Sys S) (obs : α → S) :
    (∀ P, StateJob C P → StateJob M (fun x => P (obs x))) ↔ MappedReach M C obs := by
  constructor
  · intro h x hx
    exact h C.Reach (fun _ hs => hs) x hx
  · intro h P hC x hx
    exact hC _ (h x hx)

/-- Every step invariant of the cell alone holds as the framed `a.P` exactly when each
reachable step that changes the instance is a reachable step of the cell alone. -/
theorem alone_step_iff (M : Sys α) (C : Sys S) (obs : α → S) :
    (∀ P, StepJob C P → StepJob M (framed obs P)) ↔ StepsInAlone M C obs := by
  constructor
  · intro h x y hx hs hne
    have hxy : x ≠ y := fun e => hne (by rw [e])
    rcases h (fun s t => C.Reach s ∧ C.step s t) (fun s t hs hst _ => ⟨hs, hst⟩) x y hx hs hxy
      with heq | hp
    · exact absurd heq.symm hne
    · exact hp
  · intro h P hC x y hx hs _
    by_cases heq : obs y = obs x
    · exact Or.inl heq
    · have ⟨hr, hst⟩ := h x y hx hs (fun e => heq e.symm)
      exact Or.inr (hC _ _ hr hst (fun e => heq e.symm))

/-- Every witness of `a.r` is a witness of `r` in the cell alone exactly when each
reachable state of the model shows a reachable state of the cell alone. -/
theorem alone_reach_iff (M : Sys α) (C : Sys S) (obs : α → S) :
    (∀ r, ReachJob M (fun x => r (obs x)) → ReachJob C r) ↔ MappedReach M C obs := by
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨s, hs, hns⟩ := h (fun s => ¬ C.Reach s) ⟨x, hx, hn⟩
    exact hns hs
  · intro h r ⟨x, hx, hr⟩
    exact ⟨obs x, h x hx, hr⟩

/-- R gives both conditions. -/
theorem refines_alone {M : Sys α} {C : Sys S} {obs : α → S} (hR : RefinesObs M C obs) :
    MappedReach M C obs ∧ StepsInAlone M C obs := by
  refine ⟨fun x hx => reach_obs hR hx, fun x y hx hs hne => ?_⟩
  rcases hR.2 x y hx hs with heq | hst
  · exact absurd heq.symm hne
  · exact ⟨reach_obs hR hx, hst⟩

end Alone

/-! ## An entry that calls an action that the cell's `step` never takes

```text
// cell.tal                           // main.tal
pub state n: Int                      use cell
init { n = 0 }                        inst a = cell()
pub action inc { require n < 2        step { a.inc  a.reset }
  next { n' = n + 1 } }
pub action reset { next { n' = 5 } }
step { inc }
invariant small { n <= 2 }
```

`talia check cell.tal` gives Holds for `small`; `a.small` fails at `a.reset`. The `step`
block is well formed. -/

/-- The cell alone: its `step` block takes `inc` only. -/
def incOnly : Sys Nat := ⟨fun n => n = 0, fun n m => n < 2 ∧ m = n + 1⟩

/-- The cell with every action as a step: `inc` or `reset`. -/
def incOrReset : Sys Nat := ⟨fun n => n = 0, fun n m => (n < 2 ∧ m = n + 1) ∨ m = 5⟩

/-- The plain instance under an entry that calls `a.inc` and `a.reset`; the entry has no state
of its own, so the model is `incOrReset` with `obs = id`. -/
def callsReset : Sys Nat := incOrReset

/-- With a well-formed `step` block, an entry that calls `reset` breaks the transfer:
`small` holds on the cell alone, `a.small` fails, `MappedReach` fails for the cell's `step`,
and R holds for the cell with every action. -/
theorem outside_call :
    StateJob incOnly (fun n => n ≤ 2) ∧ ¬ StateJob callsReset (fun n => n ≤ 2) ∧
      ¬ MappedReach callsReset incOnly id ∧ RefinesObs callsReset incOrReset id := by
  have hsmall : StateJob incOnly (fun n => n ≤ 2) :=
    Sys.Reach.induct (M := incOnly) (fun x h => by rw [h]; decide)
      (fun _ _ _ _ hs => by have := hs.1; have := hs.2; omega)
  have h5 : callsReset.Reach 5 :=
    Sys.Reach.step (Sys.Reach.init (M := callsReset) rfl) (Or.inr rfl)
  refine ⟨hsmall, fun h => absurd (h 5 h5) (by decide), fun h => ?_, ?_⟩
  · exact absurd (hsmall 5 (h 5 h5)) (by decide)
  · exact ⟨fun _ h => h, fun _ _ _ hs => Or.inr hs⟩

end Talia
