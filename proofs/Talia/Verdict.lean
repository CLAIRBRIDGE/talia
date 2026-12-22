import Talia.Core

/-!
# A verdict that a stop of the search cannot change

The rule: a search after a deadlock, and a found result before a stop. Code: `src/explore/result_order.rs` (`complete_match`, `mark_stop`) and
`src/explore/reporting.rs` (`job_result`: the job's own event, then a deadlock, then Holds or
Unreachable).

A search that stops has found part of the model: some states, some steps, and some states
whose steps it has all found (expanded). The reason of the stop (a timeout, a memory limit,
Ctrl-C, a run-time error) does not appear here: each theorem holds for every sound search,
so it holds for every reason.

The verdict of a job on the default path is the job's own event first, then a deadlock,
then Holds (or Unreachable for a reach). Found counterexamples and witnesses are final.
Holds, Unreachable and Deadlock are not: a deeper state can change each of them.
-/

set_option linter.unusedSectionVars false

namespace Talia

open Classical

/-- The verdict of one job. -/
inductive Verdict where
  | counterexample
  | witness
  | deadlock
  | holds
  | unreachable
  deriving DecidableEq

section Search

variable {α : Type}

/-- What a search has found when it stops: the states it saw, the steps it saw, and the
states whose every step it has seen. -/
structure Search (α : Type) where
  seen : α → Prop
  edge : α → α → Prop
  expanded : α → Prop

/-- ASSUMPTION a sound search: each seen state is reachable, each seen step is a step of
the model between seen states, and an expanded state is seen and has each of its steps
seen. -/
def SoundSearch (M : Sys α) (f : Search α) : Prop :=
  (∀ x, f.seen x → M.Reach x) ∧
  (∀ x y, f.edge x y → f.seen x ∧ f.seen y ∧ M.step x y) ∧
  (∀ x, f.expanded x → f.seen x) ∧
  (∀ x y, f.expanded x → M.step x y → f.edge x y)

/-- The search that ran to its end: every reachable state and step, every reachable state
expanded. -/
def complete (M : Sys α) : Search α :=
  ⟨M.Reach, fun x y => M.Reach x ∧ M.step x y, M.Reach⟩

/-- A later point of the same search: it has found at least as much. -/
def Search.le (f g : Search α) : Prop :=
  (∀ x, f.seen x → g.seen x) ∧ (∀ x y, f.edge x y → g.edge x y) ∧
    (∀ x, f.expanded x → g.expanded x)

/-- A deadlock that the search found: an expanded state with no seen step. -/
def Search.deadlock (f : Search α) : Prop := ∃ x, f.expanded x ∧ ∀ y, ¬ f.edge x y

/-- The verdict of an invariant `Q` (`job_result`): a seen state that fails `Q`, else a
found deadlock, else Holds. -/
noncomputable def invVerdict (f : Search α) (Q : α → Prop) : Verdict :=
  if ∃ x, f.seen x ∧ ¬ Q x then .counterexample
  else if f.deadlock then .deadlock else .holds

/-- The verdict of a step invariant `Q`: a seen step that changes the state and fails `Q`,
else a found deadlock, else Holds. -/
noncomputable def stepVerdict (f : Search α) (Q : α → α → Prop) : Verdict :=
  if ∃ x y, f.edge x y ∧ x ≠ y ∧ ¬ Q x y then .counterexample
  else if f.deadlock then .deadlock else .holds

/-- The verdict of a reach `r`: a seen state where `r` holds, else a found deadlock, else
Unreachable. -/
noncomputable def reachVerdict (f : Search α) (r : α → Prop) : Verdict :=
  if ∃ x, f.seen x ∧ r x then .witness
  else if f.deadlock then .deadlock else .unreachable

/-- The first test of a verdict decides it. -/
theorem verdict_first {c d : Prop} [Decidable c] [Decidable d] {a b e : Verdict}
    (hb : b ≠ a) (he : e ≠ a) : (if c then a else if d then b else e) = a ↔ c := by
  constructor
  · intro h
    by_cases hc : c
    · exact hc
    · rw [if_neg hc] at h
      by_cases hd : d
      · rw [if_pos hd] at h; exact absurd h hb
      · rw [if_neg hd] at h; exact absurd h he
  · intro hc
    rw [if_pos hc]

/-- The verdict of an invariant is Counterexample iff a seen state fails it. -/
theorem invVerdict_cex (f : Search α) (Q : α → Prop) :
    invVerdict f Q = .counterexample ↔ ∃ x, f.seen x ∧ ¬ Q x :=
  verdict_first (by decide) (by decide)

/-- The verdict of a step invariant is Counterexample iff a seen step fails it. -/
theorem stepVerdict_cex (f : Search α) (Q : α → α → Prop) :
    stepVerdict f Q = .counterexample ↔ ∃ x y, f.edge x y ∧ x ≠ y ∧ ¬ Q x y :=
  verdict_first (by decide) (by decide)

/-- The verdict of a reach is Witness iff a seen state meets it. -/
theorem reachVerdict_wit (f : Search α) (r : α → Prop) :
    reachVerdict f r = .witness ↔ ∃ x, f.seen x ∧ r x :=
  verdict_first (by decide) (by decide)

/-- The complete search is sound. -/
theorem complete_sound (M : Sys α) : SoundSearch M (complete M) :=
  ⟨fun _ h => h, fun _ _ h => ⟨h.1, Sys.Reach.step h.1 h.2, h.2⟩, fun _ h => h,
    fun _ _ hx hs => ⟨hx, hs⟩⟩

/-- A sound search has found part of the complete search. -/
theorem le_complete {M : Sys α} {f : Search α} (h : SoundSearch M f) : f.le (complete M) :=
  ⟨fun x hx => h.1 x hx, fun x y he => ⟨h.1 x (h.2.1 x y he).1, (h.2.1 x y he).2.2⟩,
    fun x hx => h.1 x (h.2.2.1 x hx)⟩

/-- A counterexample of an invariant that a search found stays the verdict at each later
point of the search. -/
theorem inv_found_stays {f g : Search α} {Q : α → Prop} (hle : f.le g)
    (h : invVerdict f Q = .counterexample) : invVerdict g Q = .counterexample := by
  rw [invVerdict_cex] at h ⊢
  obtain ⟨x, hx, hq⟩ := h
  exact ⟨x, hle.1 x hx, hq⟩

/-- A found counterexample of an invariant is the verdict of the complete search, and
the invariant is false. It holds for every sound search, so for every reason of the stop. -/
theorem inv_found_final {M : Sys α} {f : Search α} {Q : α → Prop} (hS : SoundSearch M f)
    (h : invVerdict f Q = .counterexample) :
    invVerdict (complete M) Q = .counterexample ∧ ¬ StateJob M Q := by
  refine ⟨inv_found_stays (le_complete hS) h, fun hj => ?_⟩
  rw [invVerdict_cex] at h
  obtain ⟨x, hx, hq⟩ := h
  exact hq (hj x (hS.1 x hx))

/-- The verdict of the complete search is Counterexample exactly when the invariant job of
`Core` fails. -/
theorem inv_complete_iff (M : Sys α) (Q : α → Prop) :
    invVerdict (complete M) Q = .counterexample ↔ ¬ StateJob M Q := by
  rw [invVerdict_cex]
  constructor
  · intro ⟨x, hx, hq⟩ hj
    exact hq (hj x hx)
  · intro hj
    apply Classical.byContradiction
    intro hn
    exact hj fun x hx => Classical.byContradiction fun hq => hn ⟨x, hx, hq⟩

/-- A found counterexample of a step invariant (a seen step that changes the state and
fails `Q`) is final, and the step invariant is false. -/
theorem step_found_final {M : Sys α} {f g : Search α} {Q : α → α → Prop}
    (hS : SoundSearch M f) (hle : f.le g) (h : stepVerdict f Q = .counterexample) :
    stepVerdict g Q = .counterexample ∧ stepVerdict (complete M) Q = .counterexample ∧
      ¬ StepJob M Q := by
  rw [stepVerdict_cex, stepVerdict_cex]
  rw [stepVerdict_cex] at h
  obtain ⟨x, y, he, hne, hq⟩ := h
  have hc := (le_complete hS).2.1 x y he
  exact ⟨⟨x, y, hle.2.1 x y he, hne, hq⟩, ⟨x, y, hc, hne, hq⟩,
    fun hj => hq (hj x y hc.1 hc.2 hne)⟩

/-- A found witness of a reach is final, and the reach job holds. -/
theorem reach_found_final {M : Sys α} {f g : Search α} {r : α → Prop}
    (hS : SoundSearch M f) (hle : f.le g) (h : reachVerdict f r = .witness) :
    reachVerdict g r = .witness ∧ reachVerdict (complete M) r = .witness ∧ ReachJob M r := by
  rw [reachVerdict_wit, reachVerdict_wit]
  rw [reachVerdict_wit] at h
  obtain ⟨x, hx, hr⟩ := h
  exact ⟨⟨x, hle.1 x hx, hr⟩, ⟨x, hS.1 x hx, hr⟩, ⟨x, hS.1 x hx, hr⟩⟩

/-- A found deadlock is a real deadlock: a reachable state with no step. The fact is final;
the verdict Deadlock is not (`deadlock_can_change`). -/
theorem deadlock_found_real {M : Sys α} {f : Search α} (hS : SoundSearch M f)
    (h : f.deadlock) : ∃ x, M.Reach x ∧ ∀ y, ¬ M.step x y := by
  obtain ⟨x, hx, hn⟩ := h
  exact ⟨x, hS.1 x (hS.2.2.1 x hx), fun y hs => hn y (hS.2.2.2 x y hx hs)⟩

end Search

/-! ## The verdicts that a deeper state can change

One model for the three: from 0 a step goes to 1 (a deadlock) or to 2, and from 2 to 3. -/

/-- `0 → 1`, `0 → 2 → 3`. -/
def branchy : Sys Nat where
  init x := x = 0
  step x y := (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 2 ∧ y = 3)

/-- State 3 of `branchy` is reachable. -/
theorem branchy_reach3 : branchy.Reach 3 := by
  have h0 : branchy.Reach 0 := Sys.Reach.init (M := branchy) rfl
  have h2 : branchy.Reach 2 := Sys.Reach.step h0 (Or.inl ⟨rfl, Or.inr rfl⟩)
  exact Sys.Reach.step h2 (Or.inr ⟨rfl, rfl⟩)

/-- The search stopped at the start: it saw 0 and nothing else. -/
def atStart : Search Nat := ⟨fun x => x = 0, fun _ _ => False, fun _ => False⟩

/-- `atStart` is sound. -/
theorem atStart_sound : SoundSearch branchy atStart :=
  ⟨fun x hx => by rw [hx]; exact Sys.Reach.init (M := branchy) rfl, fun _ _ h => h.elim,
    fun _ h => h.elim, fun _ _ h => h.elim⟩

/-- The search stopped after it expanded 0 and 1: it saw 0, 1, 2 and found the deadlock 1. -/
def atDeadlock : Search Nat :=
  ⟨fun x => x = 0 ∨ x = 1 ∨ x = 2, fun x y => x = 0 ∧ (y = 1 ∨ y = 2),
    fun x => x = 0 ∨ x = 1⟩

/-- `atDeadlock` is sound. -/
theorem atDeadlock_sound : SoundSearch branchy atDeadlock := by
  have h0 : branchy.Reach 0 := Sys.Reach.init (M := branchy) rfl
  have h1 : branchy.Reach 1 := Sys.Reach.step h0 (Or.inl ⟨rfl, Or.inl rfl⟩)
  have h2 : branchy.Reach 2 := Sys.Reach.step h0 (Or.inl ⟨rfl, Or.inr rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with e | e | e <;> rw [e]
    · exact h0
    · exact h1
    · exact h2
  · intro x y ⟨hx, hy⟩
    refine ⟨Or.inl hx, ?_, Or.inl ⟨hx, hy⟩⟩
    rcases hy with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · intro x hx
    rcases hx with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · intro x y hx hs
    rcases hx with e | e <;> subst e
    · rcases hs with ⟨_, hy⟩ | ⟨h, _⟩
      · exact ⟨rfl, hy⟩
      · exact absurd h (by decide)
    · rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- FALSE for Holds: a stopped search says Holds for `x != 3`, and the complete search
finds the counterexample 3. -/
theorem holds_can_change :
    SoundSearch branchy atStart ∧ invVerdict atStart (fun x => x ≠ 3) = .holds ∧
      invVerdict (complete branchy) (fun x => x ≠ 3) = .counterexample := by
  refine ⟨atStart_sound, ?_, ?_⟩
  · unfold invVerdict Search.deadlock atStart
    have h1 : ¬ ∃ x : Nat, x = 0 ∧ ¬ x ≠ 3 := fun ⟨x, hx, hq⟩ => hq (by rw [hx]; decide)
    have h2 : ¬ ∃ x : Nat, False ∧ ∀ y : Nat, ¬ False := fun ⟨_, h, _⟩ => h
    rw [if_neg h1, if_neg h2]
  · rw [invVerdict_cex]
    exact ⟨3, branchy_reach3, fun h => h rfl⟩

/-- FALSE for Unreachable: a stopped search says Unreachable for `x == 3`, and the
complete search finds the witness. -/
theorem unreachable_can_change :
    SoundSearch branchy atStart ∧ reachVerdict atStart (fun x => x = 3) = .unreachable ∧
      reachVerdict (complete branchy) (fun x => x = 3) = .witness := by
  refine ⟨atStart_sound, ?_, ?_⟩
  · unfold reachVerdict Search.deadlock atStart
    have h1 : ¬ ∃ x : Nat, x = 0 ∧ x = 3 := fun ⟨x, hx, hr⟩ => absurd (hx.symm.trans hr) (by decide)
    have h2 : ¬ ∃ x : Nat, False ∧ ∀ y : Nat, ¬ False := fun ⟨_, h, _⟩ => h
    rw [if_neg h1, if_neg h2]
  · rw [reachVerdict_wit]
    exact ⟨3, branchy_reach3, rfl⟩

/-- FALSE for Deadlock under "a deeper violation replaces it": the search stops after it
found the deadlock 1, and its verdict for `x != 3` is Deadlock; the complete search gives
Counterexample (state 3). The deadlock itself is real (`deadlock_found_real`). So `expect
Deadlock` cannot be matched after a stop. -/
theorem deadlock_can_change :
    SoundSearch branchy atDeadlock ∧ invVerdict atDeadlock (fun x => x ≠ 3) = .deadlock ∧
      invVerdict (complete branchy) (fun x => x ≠ 3) = .counterexample := by
  refine ⟨atDeadlock_sound, ?_, holds_can_change.2.2⟩
  unfold invVerdict
  have h1 : ¬ ∃ x : Nat, atDeadlock.seen x ∧ ¬ x ≠ 3 := by
    intro ⟨x, hx, hq⟩
    have e : x = 3 := Classical.byContradiction hq
    subst e
    rcases hx with h | h | h <;> exact absurd h (by decide)
  have h2 : atDeadlock.deadlock := by
    refine ⟨1, Or.inr rfl, fun y h => ?_⟩
    exact absurd h.1 (by decide)
  rw [if_neg h1, if_pos h2]

end Talia
