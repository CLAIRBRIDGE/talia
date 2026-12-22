import Talia.Frame

/-!
# The jobs of a property of an indexed instance

Tests: `tests/it/modules/instance_jobs.rs`.

Group G holds for every model: any initial states and any step relation, with guards,
links between two indexes and steps that change several indexes. Group F is the special
case of independent indexes (`Independent`: the free product); it gives "equal to the cell
alone". A real model whose entry links the indexes has group G only.
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

section GroupG

variable {D S E : Type}

/-- G3 (a): `cs.P` holds iff `P(i)` is an invariant of the composed model for each `i`.
Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G3_each (M : Sys ((D → S) × E)) (P : S → Prop) :
    csInv M P ↔ ∀ i, StateJob M (fun x => P (x.1 i)) :=
  ⟨fun h i x hx => h x hx i, fun h x hx i => h i x hx⟩

/-- G3 (b): under R, an invariant of the cell alone gives `cs.P`. Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G3_of_cell {M : Sys ((D → S) × E)} {C : Sys S} {P : S → Prop}
    (hR : Refines M C) (hC : StateJob C P) : csInv M P :=
  fun _ hx i => hC _ (reach_obs (hR i) hx)

/-- The counter under an entry whose guard is always false: no step. -/
def frozen : Sys ((Unit → Nat) × Unit) where
  init x := ∀ i, x.1 i = 0
  step _ _ := False

/-- `frozen` meets R: it has no step. -/
theorem frozen_refines : Refines frozen counter :=
  fun _ => ⟨fun _ hx => hx (), fun _ _ _ hs => hs.elim⟩

/-- A reachable state of `frozen` is its initial state. -/
theorem frozen_reach {x : (Unit → Nat) × Unit} (hx : frozen.Reach x) : ∀ i, x.1 i = 0 := by
  obtain ⟨x0, h0, hstar⟩ := hx
  cases hstar with
  | refl => exact h0
  | tail _ hs => exact hs.elim

/-- G3 (c): the converse of G3 (b) fails. Under R, `cs.P` holds with `P = (n == 0)`, and `P`
is not an invariant of the counter alone: the guard of the entry keeps `n = 1` unreachable.
Test: `instance_jobs::a_guard_of_the_entry_changes_the_jobs`. -/
theorem G3_converse_fails :
    Refines frozen counter ∧ csInv frozen (fun n => n = 0) ∧
      ¬ StateJob counter (fun n => n = 0) := by
  refine ⟨frozen_refines, fun x hx i => frozen_reach hx i, fun h => ?_⟩
  have := h 1 ⟨0, rfl, Star.single rfl⟩
  exact absurd this (by decide)

/-- An entry that writes 1 into a cell. -/
def overwrite : Sys ((Unit → Nat) × Unit) where
  init x := ∀ i, x.1 i = 0
  step _ y := ∀ i, y.1 i = 1

/-- A cell with no step. -/
def still : Sys Nat where
  init n := n = 0
  step _ _ := False

/-- G3 (d): R cannot be dropped from G3 (b): `n == 0` is an invariant of the cell alone, and
`cs.P` fails when the entry writes the cell. Test: none
(the language has no write of an instance state from the entry; the theorem shows why R is
needed). -/
theorem G3_needs_R :
    StateJob still (fun n => n = 0) ∧ ¬ csInv overwrite (fun n => n = 0) := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨x0, h0, hstar⟩ := hx
    cases hstar with
    | refl => exact h0
    | tail _ hs => exact hs.elim
  · have h0 : overwrite.Reach ((fun _ => 0), ()) := Sys.Reach.init (M := overwrite) (fun _ => rfl)
    have hr : overwrite.Reach ((fun _ => 1), ()) := Sys.Reach.step h0 (fun _ => rfl)
    have := h _ hr ()
    exact absurd this (by decide)

/-- G4: under R, a step invariant of the cell alone gives the framed `cs.P`. Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem G4_of_cell {M : Sys ((D → S) × E)} {C : Sys S} {P : S → S → Prop}
    (hR : Refines M C) (hC : StepJob C P) : csStep M P :=
  fun x y hx hs hxy i => framed_of_cell (hR i) hC x y hx hs hxy

/-- G4, the converse fails: the framed `cs.P` holds when the entry never steps, and `n' < n`
fails on the counter alone.
Test:
`instance_jobs::a_guard_of_the_entry_changes_the_jobs`. -/
theorem G4_converse_fails :
    Refines frozen counter ∧ csStep frozen (fun n m => m < n) ∧
      ¬ StepJob counter (fun n m => m < n) := by
  refine ⟨frozen_refines, fun _ _ _ hs => hs.elim, fun h => ?_⟩
  have hs : counter.step 0 1 := rfl
  have := h 0 1 (Sys.Reach.init (M := counter) rfl) hs (by decide)
  exact absurd this (by decide)

/-- G5 (a): under R and with an index `i0`, `cs.r` gives a witness of the cell alone. The product builds one reach job per index when supported
(`src/check/indexed_reach.rs`); this theorem is about the core model. -/
theorem G5_to_cell {M : Sys ((D → S) × E)} {C : Sys S} {r : S → Prop}
    (hR : Refines M C) (i0 : D) (h : csReach M r) : ReachJob C r := by
  obtain ⟨x, hx, hr⟩ := h i0
  exact ⟨x.1 i0, reach_obs (hR i0) hx, hr⟩

/-- The two counters under an entry whose guard lets only index `false` step. -/
def guarded : Sys ((Bool → Nat) × Unit) where
  init x := ∀ i, x.1 i = 0
  step x y := y.1 false = x.1 false + 1 ∧ y.1 true = x.1 true

/-- Index `true` of `guarded` stays at 0. -/
theorem guarded_true_zero {x : (Bool → Nat) × Unit} (hx : guarded.Reach x) :
    x.1 true = 0 := by
  obtain ⟨x0, h0, hstar⟩ := hx
  induction hstar with
  | refl => exact h0 true
  | tail _ hs ih => rw [hs.2]; exact ih

/-- G5 (b): the converse of G5 (a) fails in a linked model. R holds, `n == 1` is reachable in
the counter alone, and index `true` has no witness, so `cs.r` is Unreachable.
This is a
counterexample in the core model, not a run of the indexed reach implementation. -/
theorem G5_converse_fails :
    Refines guarded counter ∧ ReachJob counter (fun n => n = 1) ∧
      ¬ csReach guarded (fun n => n = 1) := by
  refine ⟨fun i => ⟨fun x hx => hx i, fun x y _ hs => ?_⟩,
    ⟨1, ⟨0, rfl, Star.single rfl⟩, rfl⟩, fun h => ?_⟩
  · cases i
    · exact Or.inr hs.1
    · exact Or.inl hs.2
  · obtain ⟨x, hx, hr⟩ := h true
    have := guarded_true_zero hx
    have hr' : x.1 true = 1 := hr
    omega

/-- Two indexes with values 0 or 1, linked: an index moves to 1 only when every other index
is at 0. -/
def linked : Sys ((Bool → Nat) × Unit) where
  init x := ∀ i, x.1 i = 0
  step x y := ∃ i, x.1 i = 0 ∧ y.1 i = 1 ∧ (∀ j, j ≠ i → y.1 j = x.1 j ∧ x.1 j = 0)

/-- No reachable state of `linked` has both indexes at 1. -/
theorem linked_not_both {x : (Bool → Nat) × Unit} (hx : linked.Reach x) :
    x.1 true = 0 ∨ x.1 false = 0 := by
  obtain ⟨x0, h0, hstar⟩ := hx
  induction hstar with
  | refl => exact Or.inl (h0 true)
  | tail _ hs _ =>
    obtain ⟨i, _, _, hj⟩ := hs
    cases i
    · have h := hj true (by decide)
      exact Or.inl (h.1.trans h.2)
    · have h := hj false (by decide)
      exact Or.inr (h.1.trans h.2)

/-- G5 (c): one witness per index does not give one state where `r` holds at every index:
in `linked` each index reaches 1, and no state has both at 1. This
is a counterexample in the core model. -/
theorem G5_each_not_all :
    csReach linked (fun n => n = 1) ∧ ¬ allReach linked (fun n => n = 1) := by
  constructor
  · intro i
    have h0 : linked.Reach ((fun _ => 0), ()) := Sys.Reach.init (M := linked) (fun _ => rfl)
    have hs : linked.step ((fun _ => 0), ()) ((fun j => if j = i then 1 else 0), ()) := by
      refine ⟨i, rfl, by simp, ?_⟩
      intro j hj
      exact ⟨by simp [hj], rfl⟩
    exact ⟨_, Sys.Reach.step h0 hs, by simp⟩
  · intro ⟨x, hx, hall⟩
    have ht : x.1 true = 1 := hall true
    have hf : x.1 false = 1 := hall false
    rcases linked_not_both hx with h | h <;> omega

/-- G6 (a): with `D` empty, each job holds; `cs.r` holds by its definition (each index of an
empty `D` has a witness). Test:
`instance_jobs::an_empty_index_set_checks_nothing`. -/
theorem G6_empty (hD : EmptyIndex D) (M : Sys ((D → S) × E)) (P : S → Prop)
    (Q : S → S → Prop) (r : S → Prop)
    (fair : (Nat → (D → S) × E) → Prop) (T : (Nat → S) → Prop) :
    csInv M P ∧ csStep M Q ∧ csStepNoFrame M Q ∧ csReach M r ∧ csTemporal M fair T :=
  ⟨fun _ _ i => (hD i).elim, fun _ _ _ _ _ i => (hD i).elim,
    fun _ _ _ _ _ i => (hD i).elim, fun i => (hD i).elim, fun i => (hD i).elim⟩

/-- G6 (b): with `D` empty, "one state where `r` holds at every index" holds iff the model
has a reachable state. Test:
`instance_jobs::an_empty_index_set_checks_nothing`. -/
theorem G6_all_reach (hD : EmptyIndex D) (M : Sys ((D → S) × E)) (r : S → Prop) :
    allReach M r ↔ ∃ x, M.Reach x :=
  ⟨fun ⟨x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx, fun i => (hD i).elim⟩⟩

end GroupG

/-! ## Group F: independent indexes (`Independent`, the free product) -/

section GroupF

variable {D S E : Type} [DecidableEq D]

/-- The free product meets R at each index. -/
theorem free_refines (C : Sys S) (entry : Sys E) : Refines (free (D := D) C entry) C := by
  intro i
  refine ⟨fun x hx => hx.1 i, fun x y _ hs => ?_⟩
  rcases hs with ⟨k, hk, hj, _⟩ | ⟨h1, _⟩
  · by_cases e : i = k
    · subst e; exact Or.inr hk
    · exact Or.inl (hj i e)
  · exact Or.inl (congrFun h1 i)

/-- The free product meets R for the entry state. -/
theorem free_refines_entry (C : Sys S) (entry : Sys E) :
    RefinesObs (free (D := D) C entry) entry Prod.snd := by
  refine ⟨fun x hx => hx.2, fun x y _ hs => ?_⟩
  rcases hs with ⟨_, _, _, h2⟩ | ⟨_, h2⟩
  · exact Or.inl h2
  · exact Or.inr h2

/-- One index moves along a run of the cell; the other indexes and the entry stay. -/
theorem free_move (C : Sys S) (entry : Sys E) (e : E) (i : D) {a b : S}
    (h : Star C.step a b) : ∀ c : D → S, c i = a →
      Star (free C entry).step (c, e) (upd c i b, e) := by
  induction h with
  | refl =>
    intro c hc
    have : upd c i a = c := by
      funext j
      unfold upd
      by_cases hj : j = i
      · rw [if_pos hj, hj, hc]
      · rw [if_neg hj]
    rw [this]; exact Star.refl
  | @tail b' t _ hs ih =>
    intro c hc
    refine Star.tail (ih c hc) (Or.inl ⟨i, ?_, ?_, rfl⟩)
    · show C.step (upd c i b' i) (upd c i t i)
      unfold upd; simp; exact hs
    · intro j hj
      show upd c i t j = upd c i b' j
      unfold upd; simp [hj]

/-- Every index moves to its target, one after the other. -/
theorem free_move_all (C : Sys S) (entry : Sys E) (e : E) (tgt : D → S) :
    ∀ (l : List D) (c : D → S), (∀ j, j ∉ l → c j = tgt j) →
      (∀ j, Star C.step (c j) (tgt j)) → Star (free C entry).step (c, e) (tgt, e) := by
  intro l
  induction l with
  | nil =>
    intro c hout _
    have : c = tgt := funext fun j => hout j (by simp)
    rw [this]; exact Star.refl
  | cons i l ih =>
    intro c hout hrun
    have h1 := free_move C entry e i (hrun i) c rfl
    refine Star.trans h1 (ih (upd c i (tgt i)) ?_ ?_)
    · intro j hj
      unfold upd
      by_cases e : j = i
      · rw [if_pos e, e]
      · rw [if_neg e]
        exact hout j (by simp [e, hj])
    · intro j
      unfold upd
      by_cases e : j = i
      · rw [if_pos e, e]; exact Star.refl
      · rw [if_neg e]; exact hrun j

/-- The entry moves along its own run; the cells stay. -/
theorem free_entry_move (C : Sys S) (entry : Sys E) (c : D → S) {a b : E}
    (h : Star entry.step a b) : Star (free C entry).step (c, a) (c, b) := by
  induction h with
  | refl => exact Star.refl
  | tail _ hs ih => exact Star.tail ih (Or.inr ⟨rfl, hs⟩)

/-- T1: with independent indexes and a finite `D`, a state is reachable iff the state of
each index is reachable in the cell alone and the entry state is reachable in the entry
alone.
Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem T1_reach {M : Sys ((D → S) × E)} {C : Sys S} {entry : Sys E}
    (hI : Independent M C entry) (hD : FiniteIndex D) (x : (D → S) × E) :
    M.Reach x ↔ (∀ i, C.Reach (x.1 i)) ∧ entry.Reach x.2 := by
  subst hI
  constructor
  · intro hx
    exact ⟨fun i => reach_obs (free_refines C entry i) hx,
      reach_obs (free_refines_entry C entry) hx⟩
  · intro ⟨hc, he⟩
    let s0 : D → S := fun i => Classical.choose (hc i)
    have hs0 : ∀ i, C.init (s0 i) ∧ Star C.step (s0 i) (x.1 i) :=
      fun i => Classical.choose_spec (hc i)
    obtain ⟨e0, he0, hestar⟩ := he
    refine ⟨(s0, e0), ⟨fun i => (hs0 i).1, he0⟩, ?_⟩
    have h1 := free_move_all C entry e0 x.1 hD.elems s0
      (fun j hj => absurd (hD.complete j) hj) (fun j => (hs0 j).2)
    have h2 := free_entry_move C entry x.1 hestar
    have := Star.trans h1 h2
    cases x
    exact this

/-- Each index at the same reachable cell state, with an initial entry state, is reachable. -/
theorem T1_diagonal {M : Sys ((D → S) × E)} {C : Sys S} {entry : Sys E}
    (hI : Independent M C entry) (hD : FiniteIndex D) {s : S} {e0 : E}
    (hs : C.Reach s) (he : entry.init e0) : M.Reach ((fun _ => s), e0) :=
  (T1_reach hI hD _).2 ⟨fun _ => hs, Sys.Reach.init he⟩

/-- T2: with independent indexes, a finite non-empty `D` and an entry that starts, `cs.P`
holds iff `P` is an invariant of the cell alone. Test:
`instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem T2_inv {M : Sys ((D → S) × E)} {C : Sys S} {entry : Sys E}
    (hI : Independent M C entry) (hD : FiniteIndex D) (i0 : D) (hE : EntryStarts entry)
    (P : S → Prop) : csInv M P ↔ StateJob C P := by
  constructor
  · intro h s hs
    obtain ⟨e0, he0⟩ := hE
    exact h _ (T1_diagonal hI hD hs he0) i0
  · intro h
    have hR : Refines M C := by subst hI; exact free_refines C entry
    exact G3_of_cell hR h

/-- T3: with independent indexes, a finite non-empty `D` and an entry that starts, the framed
`cs.P` holds iff `P` holds on each step of the cell alone.
Test: `instance_jobs::indexed_jobs_equal_hand_models_on_native`. -/
theorem T3_step {M : Sys ((D → S) × E)} {C : Sys S} {entry : Sys E}
    (hI : Independent M C entry) (hD : FiniteIndex D) (i0 : D) (hE : EntryStarts entry)
    (P : S → S → Prop) : csStep M P ↔ StepJob C P := by
  constructor
  · intro h s t hs hst hne
    obtain ⟨e0, he0⟩ := hE
    have hx := T1_diagonal hI hD hs he0
    have hstep : M.step ((fun _ => s), e0) (upd (fun _ => s) i0 t, e0) := by
      subst hI
      refine Or.inl ⟨i0, ?_, ?_, rfl⟩
      · show C.step s (upd (fun _ => s) i0 t i0)
        unfold upd; simp; exact hst
      · intro j hj
        show upd (fun _ => s) i0 t j = s
        unfold upd; simp [hj]
    have hxy : ((fun _ => s), e0) ≠ (upd (fun _ => s) i0 t, e0) := by
      intro e
      have := congrArg (fun z : (D → S) × E => z.1 i0) e
      simp [upd] at this
      exact hne this
    rcases h _ _ hx hstep hxy i0 with heq | hp
    · have : t = s := by
        have h' : upd (fun _ => s) i0 t i0 = s := heq
        simpa [upd] using h'
      exact absurd this.symm hne
    · have h' : P s (upd (fun _ => s) i0 t i0) := hp
      simpa [upd] using h'
  · intro h
    have hR : Refines M C := by subst hI; exact free_refines C entry
    exact G4_of_cell hR h

/-- T3, without the frame: in the free product of two counters (no entry step),
`n' > n` holds on each step of the counter alone and the job without the frame fails.
Test: `instance_jobs::a_plain_step_invariant_has_the_frame`. -/
theorem T3_unframed_fails :
    StepJob counter grows ∧
      ¬ csStepNoFrame (free (D := Bool) counter (⟨fun _ => True, fun _ _ => False⟩ : Sys Unit))
        grows := by
  refine ⟨P3_counter_grows, fun h => ?_⟩
  let M := free (D := Bool) counter (⟨fun _ => True, fun _ _ => False⟩ : Sys Unit)
  have h0 : M.Reach ((fun _ => 0), ()) :=
    Sys.Reach.init (M := M) ⟨fun _ => (rfl : (0 : Nat) = 0), trivial⟩
  have hs : M.step ((fun _ => 0), ()) (upd (fun _ => 0) true 1, ()) := by
    refine Or.inl ⟨true, ?_, ?_, rfl⟩
    · show upd (fun _ => 0) true 1 true = 0 + 1
      simp [upd]
    · intro j hj
      show upd (fun _ => 0) true 1 j = 0
      simp [upd, hj]
  have hne : ((fun _ => 0), ()) ≠ ((upd (fun _ => 0) true 1, ()) : (Bool → Nat) × Unit) := by
    intro e
    have := congrArg (fun z : (Bool → Nat) × Unit => z.1 true) e
    simp [upd] at this
  have := h _ _ h0 hs hne false
  simp [grows, upd] at this

/-- T4: with independent indexes, a finite non-empty `D` and an entry that starts, `cs.r`
(one witness per index), "`r` reachable in the cell alone" and "one state with `r` at every
index" are equal. The product's indexed reach jobs are separate from
this theorem (`src/check/indexed_reach.rs`). -/
theorem T4_reach {M : Sys ((D → S) × E)} {C : Sys S} {entry : Sys E}
    (hI : Independent M C entry) (hD : FiniteIndex D) (i0 : D) (hE : EntryStarts entry)
    (r : S → Prop) :
    (csReach M r ↔ ReachJob C r) ∧ (allReach M r ↔ ReachJob C r) := by
  have hR : Refines M C := by subst hI; exact free_refines C entry
  have back : ReachJob C r → allReach M r := by
    intro ⟨s, hs, hr⟩
    obtain ⟨e0, he0⟩ := hE
    exact ⟨_, T1_diagonal hI hD hs he0, fun _ => hr⟩
  refine ⟨⟨G5_to_cell hR i0, fun h i => ?_⟩, ⟨fun ⟨x, hx, hall⟩ => ?_, back⟩⟩
  · obtain ⟨x, hx, hall⟩ := back h
    exact ⟨x, hx, hall i⟩
  · exact G5_to_cell hR i0 (fun i => ⟨x, hx, hall i⟩)

/-- T5: with `D` empty, each job holds whatever the model is (G6).
Test: `instance_jobs::an_empty_index_set_checks_nothing`. -/
theorem T5_empty (hD : EmptyIndex D) (M : Sys ((D → S) × E)) (P : S → Prop)
    (Q : S → S → Prop) (r : S → Prop) :
    csInv M P ∧ csStep M Q ∧ csReach M r :=
  let h := G6_empty hD M P Q r (fun _ => True) (fun _ => True)
  ⟨h.1, h.2.1, h.2.2.2.1⟩

end GroupF

end Talia
