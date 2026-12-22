import Talia.Instance

/-!
# `reach` of an indexed instance: one witness trace per index

Already proved: `G5_*`, `T4_reach` (`Instance.lean`). This file adds what the form
of the report needs.

A trace is a first state and the list of the states after it. A checker verifies it with one
test of `init` and one test of `step` for each state after the first (`IsTrace`), and one
test of `r` on the last state (`WitnessTrace`).

- `D20_certificate`, `D20_certificate_list`: `cs.r` is a Witness exactly when there is one
  witness trace for each index; each trace is checked alone.
- `D20_no_single_trace`: in the model `linked` (an index moves to 1 only when every other
  index is at 0) each index has a witness trace, and no single trace shows `r` at both
  indexes, not at its last state and not at two different states.
- `D20_unreachable_index`: `cs.r` is Unreachable exactly when some index has no witness.
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

section Traces

variable {α D S E : Type}

/-- Each state of the list is a step from the state before it; `x` is before the first. -/
def stepsOk (M : Sys α) : α → List α → Prop
  | _, [] => True
  | x, y :: l => M.step x y ∧ stepsOk M y l

/-- The last state of the trace that starts at `x` and goes on with the list. -/
def lastOf : α → List α → α
  | x, [] => x
  | _, y :: l => lastOf y l

/-- A trace of `M`: the first state `x0` is initial and each later state is a step. -/
def IsTrace (M : Sys α) (x0 : α) (l : List α) : Prop := M.init x0 ∧ stepsOk M x0 l

/-- A witness trace of `Q`: a trace whose last state meets `Q`. -/
def WitnessTrace (M : Sys α) (Q : α → Prop) (x0 : α) (l : List α) : Prop :=
  IsTrace M x0 l ∧ Q (lastOf x0 l)

/-- The last state of a checked list of steps is reached by a run. -/
theorem steps_star {M : Sys α} : ∀ (l : List α) (x : α), stepsOk M x l →
    Star M.step x (lastOf x l) := by
  intro l
  induction l with
  | nil => intro x _; exact Star.refl
  | cons y l ih =>
    intro x h
    exact Star.trans (Star.single h.1) (ih y h.2)

/-- A witness trace that a checker verified proves the reach job. -/
theorem witness_sound {M : Sys α} {Q : α → Prop} {x0 : α} {l : List α}
    (h : WitnessTrace M Q x0 l) : ReachJob M Q :=
  ⟨lastOf x0 l, ⟨x0, h.1.1, steps_star l x0 h.1.2⟩, h.2⟩

/-- A checked list of steps with one more step at its end. -/
theorem steps_snoc {M : Sys α} : ∀ (l : List α) (x c : α), stepsOk M x l →
    M.step (lastOf x l) c → stepsOk M x (l ++ [c]) ∧ lastOf x (l ++ [c]) = c := by
  intro l
  induction l with
  | nil => intro x c _ hs; exact ⟨⟨hs, trivial⟩, rfl⟩
  | cons y l ih =>
    intro x c h hs
    have h' := ih y c h.2 hs
    exact ⟨⟨h.1, h'.1⟩, h'.2⟩

theorem reachAt_steps {M : Sys α} (l : List α) {n : Nat} {x : α}
    (hx : M.ReachAt n x) (hs : stepsOk M x l) :
    M.ReachAt (n + l.length) (lastOf x l) := by
  induction l generalizing n x with
  | nil => exact hx
  | cons y l ih =>
    have h := ih (n := n + 1) (x := y) ⟨x, hx, hs.1⟩ hs.2
    simpa only [List.length_cons, lastOf, Nat.succ_add] using h

theorem reachAt_iff_trace {M : Sys α} {n : Nat} {x : α} :
    M.ReachAt n x ↔ ∃ start l, IsTrace M start l ∧ l.length = n ∧ lastOf start l = x := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => exact ⟨x, [], ⟨h, trivial⟩, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hs⟩ := h
      obtain ⟨start, l, ht, hl, he⟩ := ih hy
      obtain ⟨hstep, hend⟩ := steps_snoc l start x ht.2 (he ▸ hs)
      exact ⟨start, l ++ [x], ⟨ht.1, hstep⟩, by simp [hl], hend⟩
  · rintro ⟨start, l, ht, rfl, rfl⟩
    simpa using reachAt_steps l (n := 0) ht.1 ht.2

/-- A run to `x` is a checked list of steps that ends at `x`. -/
theorem star_trace {M : Sys α} {x0 x : α} (hstar : Star M.step x0 x) :
    ∃ l, stepsOk M x0 l ∧ lastOf x0 l = x := by
  induction hstar with
  | refl => exact ⟨[], trivial, rfl⟩
  | @tail b c _ hs ih =>
    obtain ⟨l, h1, h2⟩ := ih
    have h3 := steps_snoc l x0 c h1 (by rw [h2]; exact hs)
    exact ⟨l ++ [c], h3.1, h3.2⟩

/-- A reach job that holds has a witness trace. -/
theorem witness_complete {M : Sys α} {Q : α → Prop} (h : ReachJob M Q) :
    ∃ x0 l, WitnessTrace M Q x0 l := by
  obtain ⟨x, ⟨x0, h0, hstar⟩, hq⟩ := h
  obtain ⟨l, h1, h2⟩ := star_trace hstar
  exact ⟨x0, l, ⟨h0, h1⟩, by rw [h2]; exact hq⟩

/-- The certificate: `cs.r` is a Witness exactly when there is one witness trace for
each index. The trace of index `i` is checked alone: it proves the reach job of index `i`
(`witness_sound`), and it reads no other trace. -/
theorem D20_certificate (M : Sys ((D → S) × E)) (r : S → Prop) :
    csReach M r ↔
      ∃ w : D → ((D → S) × E) × List ((D → S) × E),
        ∀ i, WitnessTrace M (fun x => r (x.1 i)) (w i).1 (w i).2 := by
  constructor
  · intro h
    have h' : ∀ i, ∃ p : ((D → S) × E) × List ((D → S) × E),
        WitnessTrace M (fun x => r (x.1 i)) p.1 p.2 := by
      intro i
      obtain ⟨x0, l, hw⟩ := witness_complete (h i)
      exact ⟨(x0, l), hw⟩
    exact ⟨fun i => Classical.choose (h' i), fun i => Classical.choose_spec (h' i)⟩
  · intro ⟨w, h⟩ i
    exact witness_sound (h i)

/-- The certificate as a list: with a finite index set, `cs.r` is a Witness exactly
when a list with one entry for each element of the index list holds, for each index, a
witness trace of that index. -/
theorem D20_certificate_list (hD : FiniteIndex D) (M : Sys ((D → S) × E)) (r : S → Prop) :
    csReach M r ↔
      ∃ ws : List (D × (((D → S) × E) × List ((D → S) × E))),
        ws.length = hD.elems.length ∧
          ∀ i, ∃ p, p ∈ ws ∧ p.1 = i ∧ WitnessTrace M (fun x => r (x.1 i)) p.2.1 p.2.2 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (D20_certificate M r).1 h
    refine ⟨hD.elems.map (fun i => (i, w i)), List.length_map _, fun i => ?_⟩
    exact ⟨(i, w i), List.mem_map.2 ⟨i, hD.complete i, rfl⟩, rfl, hw i⟩
  · intro ⟨ws, _, h⟩ i
    obtain ⟨p, _, hp, hw⟩ := h i
    subst hp
    exact witness_sound hw

/-- `cs.r` is Unreachable exactly when some index has no witness; the report names that
index. -/
theorem D20_unreachable_index (M : Sys ((D → S) × E)) (r : S → Prop) :
    ¬ csReach M r ↔ ∃ i, ¬ ReachJob M (fun x => r (x.1 i)) :=
  Classical.not_forall

end Traces

/-- No single trace can serve: in `linked` (an index moves to 1 only when every other
index is at 0) each index has a witness of `n == 1`, and no trace shows `n == 1` at both
indexes, at one state or at two different states of the trace. `G5_each_not_all` for
traces. -/
theorem D20_no_single_trace :
    csReach linked (fun n => n = 1) ∧
      ¬ ∃ x0 l, IsTrace linked x0 l ∧ ∀ i : Bool, ∃ s, s ∈ x0 :: l ∧ s.1 i = 1 := by
  refine ⟨G5_each_not_all.1, ?_⟩
  intro ⟨x0, l, ⟨h0, hs⟩, hall⟩
  have h0' : ∀ i, x0.1 i = 0 := h0
  cases l with
  | nil =>
    obtain ⟨s, hm, h1⟩ := hall true
    have e : s = x0 := List.mem_singleton.1 hm
    have h2 := h0' true
    rw [e] at h1
    omega
  | cons y l' =>
    have hstep : linked.step x0 y := hs.1
    obtain ⟨i, hi0, hi1, hj⟩ := hstep
    cases l' with
    | cons z l'' =>
      have hyz : linked.step y z := hs.2.1
      obtain ⟨i', hi'0, _, hj'⟩ := hyz
      by_cases e : i = i'
      · rw [e] at hi1
        omega
      · have h3 := (hj' i e).2
        omega
    | nil =>
      obtain ⟨s, hm, h1⟩ := hall (!i)
      have hne : (!i) ≠ i := by cases i <;> decide
      have h3 := hj (!i) hne
      have h4 := h0' (!i)
      rcases List.mem_cons.1 hm with e | e
      · rw [e] at h1
        omega
      · have e' : s = y := List.mem_singleton.1 e
        rw [e'] at h1
        omega

end Talia
