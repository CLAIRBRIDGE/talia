import Talia.Core

/-!
# The frame of a step invariant of an instance

Tests: `tests/it/modules/instance_jobs.rs`.

The lemmas on one observation (`framed_iff`, `framed_of_cell`, `framed_read_inside`,
`framed_of_unframed`) hold for any `obs`: the plain instance (P1 to P5), each index of an
indexed instance (G1, G2) and the mapped values of an instance with `maps` (P5) are cases
of them. No lemma of this file assumes independent instances.
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

section Observation

variable {α β : Type}

/-- Under R, the cell state that `obs` shows in a reachable state is reachable in the cell
alone. Test:
`instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem reach_obs {M : Sys α} {C : Sys β} {obs : α → β} (hR : RefinesObs M C obs)
    {x : α} (hx : M.Reach x) : C.Reach (obs x) := by
  obtain ⟨x0, h0, hstar⟩ := hx
  induction hstar with
  | refl => exact Sys.Reach.init (hR.1 x0 h0)
  | @tail b c hb hs ih =>
    rcases hR.2 b c ⟨x0, h0, hb⟩ hs with heq | hstep
    · rw [heq]; exact ih
    · exact Sys.Reach.step ih hstep

/-- P1 and G1 for one observation: the framed job holds iff `P` holds on each reachable step
that changes `obs`. Test:
`instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem framed_iff (M : Sys α) (obs : α → β) (P : β → β → Prop) :
    StepJob M (framed obs P) ↔
      ∀ x y, M.Reach x → M.step x y → obs x ≠ obs y → P (obs x) (obs y) := by
  constructor
  · intro h x y hx hs hne
    have hxy : x ≠ y := fun e => hne (by rw [e])
    rcases h x y hx hs hxy with heq | hp
    · exact absurd heq.symm hne
    · exact hp
  · intro h x y hx hs _
    by_cases heq : obs y = obs x
    · exact Or.inl heq
    · exact Or.inr (h x y hx hs (fun e => heq e.symm))

/-- P2 and G4 for one observation: under R, a step invariant of the cell alone holds as the
framed job of the composed model. Test:
`instance_jobs::each_form_of_the_frame_gives_one_verdict`. -/
theorem framed_of_cell {M : Sys α} {C : Sys β} {obs : α → β} {P : β → β → Prop}
    (hR : RefinesObs M C obs) (hC : StepJob C P) : StepJob M (framed obs P) := by
  rw [framed_iff]
  intro x y hx hs hne
  rcases hR.2 x y hx hs with heq | hstep
  · exact absurd heq.symm hne
  · exact hC _ _ (reach_obs hR hx) hstep hne

/-- A step invariant `Q` of the cell that reads `P` by name, in any context `F`: the frame of
`P` changes nothing under the frame of `Q`. Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem framed_read_inside (obs : α → β) (P : β → β → Prop) (F : Prop → Prop) (x y : α) :
    (obs y = obs x ∨ F (framed obs P x y)) ↔ (obs y = obs x ∨ F (P (obs x) (obs y))) := by
  by_cases h : obs y = obs x
  · exact ⟨fun _ => Or.inl h, fun _ => Or.inl h⟩
  · have e : framed obs P x y = P (obs x) (obs y) :=
      propext ⟨fun hf => hf.resolve_left h, Or.inr⟩
    rw [e]

/-- The job without the frame implies the framed job. Test:
`instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem framed_of_unframed {M : Sys α} {obs : α → β} {P : β → β → Prop}
    (h : StepJob M (fun x y => P (obs x) (obs y))) : StepJob M (framed obs P) :=
  fun x y hx hs hne => Or.inr (h x y hx hs hne)

end Observation

/-! ## The plain instance: `inst a = cell()` and the rest of the model

The state is a pair; `Prod.fst` is the state of `a`. This is the indexed system with a
one-element `D` and the rest of the model as the entry state. -/

section Plain

/-- P1: the framed `a.P` holds iff `P` holds on each reachable step that changes `a`. Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P1_plain {S E : Type} (M : Sys (S × E)) (P : S → S → Prop) :
    StepJob M (framed Prod.fst P) ↔
      ∀ x y, M.Reach x → M.step x y → x.1 ≠ y.1 → P x.1 y.1 :=
  framed_iff M Prod.fst P

/-- P2: under R, a step invariant of the cell alone holds as the framed `a.P`. Test: `instance_jobs::each_form_of_the_frame_gives_one_verdict`. -/
theorem P2_plain {S E : Type} {M : Sys (S × E)} {C : Sys S} {P : S → S → Prop}
    (hR : RefinesObs M C Prod.fst) (hC : StepJob C P) : StepJob M (framed Prod.fst P) :=
  framed_of_cell hR hC

/-- Two plain instances `a` and `b` of a counter: init 0, a step adds one to one of them. -/
def twoCounters : Sys (Nat × Nat) where
  init x := x = (0, 0)
  step x y := (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1)

/-- The counter alone. -/
def counter : Sys Nat where
  init n := n = 0
  step n m := m = n + 1

/-- `invariant grows { n' > n }`. -/
def grows : Nat → Nat → Prop := fun n m => n < m

/-- P3 (a): with two instances, the framed `a.grows` holds.
Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P3_plain_framed : StepJob twoCounters (framed Prod.fst grows) := by
  intro x y _ hs _
  rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
  · right
    show x.1 < y.1
    omega
  · exact Or.inl h1

/-- P3 (b): the unframed `a.grows` fails: a step of `b` leaves `a` unchanged. Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P3_plain_unframed_fails : ¬ StepJob twoCounters (fun x y => grows x.1 y.1) := by
  intro h
  have hs : twoCounters.step (0, 0) (0, 1) := Or.inr ⟨rfl, rfl⟩
  have hr : twoCounters.Reach (0, 0) := Sys.Reach.init (M := twoCounters) rfl
  have := h (0, 0) (0, 1) hr hs (by decide)
  simp [grows] at this

/-- P3 (c): `grows` holds on each step of the counter alone.
Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P3_counter_grows : StepJob counter grows := by
  intro x y _ hs _
  show x < y
  have : y = x + 1 := hs
  omega

/-- P4 (a), a property `Q(s)` that reads no next state: the invariant `Q` implies the framed
and the unframed step forms. In Talia such a property is an invariant
(`src/check/step_names.rs`), so the frame never applies to it. Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P4_state_implies_both {S E : Type} {M : Sys (S × E)} {Q : S → Prop}
    (h : StateJob M (fun x => Q x.1)) :
    StepJob M (framed Prod.fst (fun s _ => Q s)) ∧ StepJob M (fun x _ => Q x.1) :=
  ⟨fun x _ hx _ _ => Or.inr (h x hx), fun x _ hx _ _ => h x hx⟩

/-- `a` stays at 1, `b` counts up. -/
def aStill : Sys (Nat × Nat) where
  init x := x = (1, 0)
  step x y := y.1 = x.1 ∧ y.2 = x.2 + 1

/-- P4 (b): the framed step form does not imply the invariant: when no step changes `a`, it
checks nothing. Test:
`instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P4_framed_not_state :
    StepJob aStill (framed Prod.fst (fun s _ => s = 0)) ∧
      ¬ StateJob aStill (fun x => x.1 = 0) := by
  refine ⟨fun x y _ hs _ => Or.inl hs.1, fun h => ?_⟩
  have := h (1, 0) (Sys.Reach.init (M := aStill) rfl)
  exact absurd this (by decide)

/-- P4 (c): the framed step form does not imply the unframed one. Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem P4_framed_not_unframed :
    StepJob aStill (framed Prod.fst (fun s _ => s = 0)) ∧
      ¬ StepJob aStill (fun x _ => x.1 = 0) := by
  refine ⟨fun x y _ hs _ => Or.inl hs.1, fun h => ?_⟩
  have hs : aStill.step (1, 0) (1, 1) := ⟨rfl, rfl⟩
  have := h (1, 0) (1, 1) (Sys.Reach.init (M := aStill) rfl) hs (by decide)
  exact absurd this (by decide)

/-- P5: one definition for the three forms. The plain form is `framed Prod.fst`, index `i`
of an indexed instance is `framed (at_ i)`, and an instance with `maps` is `framed m` for
the mapping `m`. For `maps`, P1 and P2 are `framed_iff` and `framed_of_cell` at `m`. Test: `instance_jobs::each_form_of_the_frame_gives_one_verdict`. -/
theorem P5_mapped {α β : Type} (M : Sys α) (C : Sys β) (m : α → β) (P : β → β → Prop)
    (hR : RefinesObs M C m) (hC : StepJob C P) :
    StepJob M (framed m P) ∧
      (StepJob M (framed m P) ↔
        ∀ x y, M.Reach x → M.step x y → m x ≠ m y → P (m x) (m y)) :=
  ⟨framed_of_cell hR hC, framed_iff M m P⟩

end Plain

/-! ## The indexed instance: the frame of each index -/

section Composed

variable {D S E : Type}

/-- G1: the framed `cs.P` holds iff `P(i)` holds on each reachable step that changes the
state of index `i`; a step that changes two indexes is checked at both. Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G1_frame (M : Sys ((D → S) × E)) (P : S → S → Prop) :
    csStep M P ↔ ∀ i x y, M.Reach x → M.step x y → x.1 i ≠ y.1 i → P (x.1 i) (y.1 i) := by
  constructor
  · intro h i x y hx hs hne
    have hxy : x ≠ y := fun e => hne (by rw [e])
    rcases h x y hx hs hxy i with heq | hp
    · exact absurd heq.symm hne
    · exact hp
  · intro h x y hx hs _ i
    by_cases heq : y.1 i = x.1 i
    · exact Or.inl heq
    · exact Or.inr (h i x y hx hs (fun e => heq e.symm))

/-- G2 (a): the job without the frame implies the framed job.
Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G2_unframed_implies (M : Sys ((D → S) × E)) (P : S → S → Prop)
    (h : csStepNoFrame M P) : csStep M P :=
  fun x y hx hs hne i => Or.inr (h x y hx hs hne i)

/-- Two indexes, each a counter; a step adds one to one index. -/
def twoIndexes : Sys ((Bool → Nat) × Unit) where
  init x := ∀ i, x.1 i = 0
  step x y := ∃ i, y.1 i = x.1 i + 1 ∧ ∀ j, j ≠ i → y.1 j = x.1 j

/-- G2 (b): with `P = n' > n` and two indexes, the framed job holds. Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G2_framed_holds : csStep twoIndexes grows := by
  intro x y _ hs _ i
  obtain ⟨k, hk, hj⟩ := hs
  by_cases e : i = k
  · rw [e]
    right
    show x.1 k < y.1 k
    omega
  · exact Or.inl (hj i e)

/-- G2 (c): with `P = n' > n` and two indexes, the job without the frame fails. Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G2_unframed_fails : ¬ csStepNoFrame twoIndexes grows := by
  intro h
  have hs : twoIndexes.step ((fun _ => 0), ()) ((fun i => if i = true then 1 else 0), ()) := by
    refine ⟨true, rfl, ?_⟩
    intro j hj
    show (if j = true then 1 else 0) = 0
    simp [hj]
  have hne : ((fun _ => 0), ()) ≠ (((fun i => if i = true then 1 else 0), ()) :
      (Bool → Nat) × Unit) := by
    intro e
    have := congrArg (fun z : (Bool → Nat) × Unit => z.1 true) e
    simp at this
  have := h _ _ (Sys.Reach.init (M := twoIndexes) (fun _ => rfl)) hs hne false
  simp [grows] at this

end Composed

end Talia
