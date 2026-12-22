import Talia.Core

/-!
# An `assert` in an action of a module under `maps`

Tests: `tests/it/modules/instance_jobs.rs`.

Under `maps` the action never runs. A step of the entry is a step of a call `k` of the module's
`step` block when its mapped values fit the action (`Action.fits`): what the path reads before the
assert, and the rest of the action. The plain form evaluates the assert where the path
reaches it, before the rest of the action. So the two forms agree only when the rest can
be taken (`identity_mapping_iff`); a `require` after the assert separates them (`A2_needs_cover`).
-/

set_option linter.unusedSectionVars false

namespace Talia

section Asserts

variable {α K S : Type}

/-- `go` with a `require False` after the assert: the assert fails on the plain form (the
path reaches it), and no step fits `go`. -/
def blocked : Action Unit Nat where
  before _ n := n = 0
  cond _ _ := False
  rest _ _ _ := False

/-- The cell: `n` starts at 0 and `go` is its only action. -/
def blockedCell : Sys Nat where
  init n := n = 0
  step n m := ∃ k, blocked.fits k n m

/-- A2, the counterexample without `StepsCover`: with a `require` after the assert that never
holds, the plain assert job fails and the mapped one (here the cell itself as the entry,
`obs = id`) holds. Test: none;
the assert job under `maps` is not built. -/
theorem A2_needs_cover :
    ¬ assertPlain blockedCell (fun _ _ => True) blocked ∧ assertMapped blockedCell id (fun _ _ => True) blocked := by
  refine ⟨fun h => h 0 () (Sys.Reach.init (M := blockedCell) rfl) trivial rfl, ?_⟩
  intro _ _ _ _ _ _ hfit
  exact hfit.2.elim

end Asserts

section MappedJob

variable {α K S : Type}

def assertStep (obs : α → S) (calls : S → K → Prop) (a : Action K S) (x y : α) : Prop :=
  ∀ k, calls (obs x) k → a.fits k (obs x) (obs y) → a.cond k (obs x)

def CallsWithin (calls : S → K → Prop) (D : S → List K) : Prop := ∀ s k, calls s k → k ∈ D s

def Action.FitsWithin (a : Action K S) (calls : S → K → Prop) (D : S → S → List K) : Prop :=
  ∀ k s t, calls s k → a.fits k s t → k ∈ D s t

def flagged (M : Sys α) (Q : α → α → Prop) : Sys (α × Bool) :=
  ⟨fun p => M.init p.1 ∧ p.2 = false,
    fun p q => M.step p.1 q.1 ∧ (q.2 = true ↔ (p.2 = true ∨ ¬ Q p.1 q.1))⟩

def flaggedPre (M : Sys α) (Q : α → α → Prop) : Sys (α × Bool) :=
  ⟨fun p => M.init p.1 ∧ p.2 = false,
    fun p q => (M.step p.1 q.1 ∧ q.2 = p.2) ∨
      ((∃ y, M.step p.1 y ∧ ¬ Q p.1 y) ∧ q.1 = p.1 ∧ q.2 = true)⟩

theorem flaggedPre_iff (M : Sys α) (Q : α → α → Prop) :
    EveryStepJob M Q ↔ StateJob (flaggedPre M Q) (fun p => p.2 = false) := by
  rw [everyStepJob_iff]
  constructor
  · intro h p hp
    have both : M.Reach p.1 ∧ p.2 = false := by
      refine Sys.Reach.induct (M := flaggedPre M Q) (motive := fun q => M.Reach q.1 ∧ q.2 = false)
        (fun q hq => ⟨Sys.Reach.init hq.1, hq.2⟩) ?_ p hp
      rintro q r _ ⟨rq, fq⟩ (⟨step, same⟩ | ⟨⟨y, st, bad⟩, _, _⟩)
      · exact ⟨rq.step step, same.trans fq⟩
      · exact absurd (h q.1 y rq st) bad
    exact both.2
  · intro h x y hx hxy
    have lifted : (flaggedPre M Q).Reach (x, false) := by
      refine Sys.Reach.induct (M := M) (motive := fun z => (flaggedPre M Q).Reach (z, false))
        (fun z hz => Sys.Reach.init ⟨hz, rfl⟩) ?_ x hx
      intro z w _ ih step
      exact ih.step (Or.inl ⟨step, rfl⟩)
    apply Classical.byContradiction
    intro bad
    have flagged : (flaggedPre M Q).Reach (x, true) := lifted.step (Or.inr ⟨⟨y, hxy, bad⟩, rfl, rfl⟩)
    exact Bool.noConfusion (h _ flagged)

def assertMappedSome (M : Sys α) (obs : α → S) (calls : S → K → Prop) (a : Action K S) : Prop :=
  ∀ x y, M.Reach x → M.step x y → (∃ k, calls (obs x) k ∧ a.fits k (obs x) (obs y)) →
    ∃ k, calls (obs x) k ∧ a.fits k (obs x) (obs y) ∧ a.cond k (obs x)

theorem assertMapped_iff (M : Sys α) (obs : α → S) (calls : S → K → Prop) (a : Action K S) :
    assertMapped M obs calls a ↔ EveryStepJob M (assertStep obs calls a) := by
  rw [everyStepJob_iff]
  exact ⟨fun h x y hx hxy k hc hfit => h x y k hx hxy hc hfit, fun h x y k hx hxy hc hfit => h x y hx hxy k hc hfit⟩

theorem assertMapped_flaggedPre_iff (M : Sys α) (obs : α → S) (calls : S → K → Prop) (a : Action K S) :
    assertMapped M obs calls a ↔ StateJob (flaggedPre M (assertStep obs calls a)) (fun p => p.2 = false) :=
  (assertMapped_iff M obs calls a).trans (flaggedPre_iff M _)

theorem everyStep_iff (M : Sys α) (Q : α → α → Prop) :
    EveryStepJob M Q ↔ StepJob M Q ∧ ∀ x, M.Reach x → M.step x x → Q x x := by
  rw [everyStepJob_iff]
  constructor
  · exact fun h => ⟨fun x y hx hxy _ => h x y hx hxy, fun x hx hxx => h x x hx hxx⟩
  · rintro ⟨changes, stays⟩ x y hx hxy
    by_cases same : x = y
    · subst same
      exact stays x hx hxy
    · exact changes x y hx hxy same

theorem stepJob_misses_stutter :
    ∃ (M : Sys Unit) (Q : Unit → Unit → Prop), StepJob M Q ∧ ¬ EveryStepJob M Q :=
  ⟨⟨fun _ => True, fun _ _ => True⟩, fun _ _ => False, fun _ _ _ _ ne => absurd rfl ne,
    fun h => (everyStepJob_iff _ _).mp h () () (Sys.Reach.init trivial) trivial⟩

theorem identity_mapping_iff (M : Sys S) (calls : S → K → Prop) (a : Action K S) (hE : RestEnabled a)
    (inModel : ∀ k s t, calls s k → a.fits k s t → M.step s t) :
    assertMapped M id calls a ↔ assertPlain M calls a := by
  constructor
  · intro h s k hs hc hb
    obtain ⟨t, ht⟩ := hE k s hb
    exact h s t k hs (inModel k s t hc ⟨hb, ht⟩) hc ⟨hb, ht⟩
  · intro h x y k hx _ hc hfit
    exact h x k hx hc hfit.1

theorem callsWithin_fitsWithin {a : Action K S} {calls : S → K → Prop} {D : S → List K}
    (h : CallsWithin calls D) : a.FitsWithin calls (fun s _ => D s) :=
  fun k s _ hc _ => h s k hc

theorem assertStep_fit_list {obs : α → S} {calls : S → K → Prop} {a : Action K S} {D : S → S → List K}
    (h : a.FitsWithin calls D) {x y : α} :
    assertStep obs calls a x y ↔
      ∀ k ∈ D (obs x) (obs y), calls (obs x) k → a.fits k (obs x) (obs y) → a.cond k (obs x) :=
  ⟨fun f k _ hc hfit => f k hc hfit, fun f k hc hfit => f k (h k (obs x) (obs y) hc hfit) hc hfit⟩

theorem assertMapped_fit_list_iff (M : Sys α) (obs : α → S) (calls : S → K → Prop) {a : Action K S}
    {D : S → S → List K} (h : a.FitsWithin calls D) :
    assertMapped M obs calls a ↔ EveryStepJob M (fun x y =>
      ∀ k ∈ D (obs x) (obs y), calls (obs x) k → a.fits k (obs x) (obs y) → a.cond k (obs x)) := by
  rw [assertMapped_iff, everyStepJob_iff, everyStepJob_iff]
  exact ⟨fun f x y hx hxy => (assertStep_fit_list h).mp (f x y hx hxy),
    fun f x y hx hxy => (assertStep_fit_list h).mpr (f x y hx hxy)⟩

theorem assertMapped_calls_list_iff (M : Sys α) (obs : α → S) {calls : S → K → Prop} (a : Action K S)
    {D : S → List K} (h : CallsWithin calls D) :
    assertMapped M obs calls a ↔ EveryStepJob M (fun x y =>
      ∀ k ∈ D (obs x), calls (obs x) k → a.fits k (obs x) (obs y) → a.cond k (obs x)) :=
  assertMapped_fit_list_iff M obs calls (D := fun s _ => D s) (callsWithin_fitsWithin h)

theorem infinite_calls_no_list : ¬ ∃ D : Nat → List Int, CallsWithin (fun (_ : Nat) (_ : Int) => True) D := by
  rintro ⟨D, h⟩
  have upper : ∀ l : List Int, ∃ n : Int, ∀ x ∈ l, x < n := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons a t ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n (a + 1), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hn x hx
        omega
  obtain ⟨n, hn⟩ := upper (D 0)
  exact absurd (hn n (h 0 n trivial)) (Int.lt_irrefl n)

def narrowGo : Action Nat Nat where
  before _ n := n = 0
  cond k _ := k ≠ 2
  rest _ _ m := m = 1

def narrowModel : Sys Nat where
  init n := n = 0
  step n m := narrowGo.fits 1 n m

theorem missing_call_passes :
    EveryStepJob narrowModel (fun x y => ∀ k ∈ [1], (k = 1 ∨ k = 2) → narrowGo.fits k x y → narrowGo.cond k x) ∧
      ¬ assertMapped narrowModel id (fun _ k => k = 1 ∨ k = 2) narrowGo := by
  refine ⟨(everyStepJob_iff _ _).mpr fun x y _ _ k hk _ _ => ?_, fun h => ?_⟩
  · rw [List.mem_singleton.mp hk]
    exact fun e => Nat.noConfusion (Nat.succ.inj e)
  · exact h 0 1 2 (Sys.Reach.init rfl) ⟨rfl, rfl⟩ (Or.inr rfl) ⟨rfl, rfl⟩ rfl

theorem fewer_calls :
    assertPlain narrowModel (fun _ k => k = 1) narrowGo ∧
      assertMapped narrowModel id (fun _ k => k = 1) narrowGo ∧
      ¬ assertMapped narrowModel id (fun _ k => k = 1 ∨ k = 2) narrowGo := by
  refine ⟨fun _ k _ hc _ => ?_, fun _ _ k _ _ hc _ => ?_, missing_call_passes.2⟩
  · show k ≠ 2
    omega
  · show k ≠ 2
    omega

theorem flagged_iff (M : Sys α) (Q : α → α → Prop) :
    EveryStepJob M Q ↔ StateJob (flagged M Q) (fun p => p.2 = false) := by
  rw [everyStepJob_iff]
  constructor
  · intro h p hp
    have both : M.Reach p.1 ∧ p.2 = false := by
      refine Sys.Reach.induct (M := flagged M Q) (motive := fun q => M.Reach q.1 ∧ q.2 = false)
        (fun q hq => ⟨Sys.Reach.init hq.1, hq.2⟩) ?_ p hp
      rintro q r _ ⟨rq, fq⟩ ⟨step, flag⟩
      refine ⟨rq.step step, ?_⟩
      cases hr : r.2
      · rfl
      · rcases flag.mp hr with bad | bad
        · rw [fq] at bad
          cases bad
        · exact absurd (h q.1 r.1 rq step) bad
    exact both.2
  · intro h x y hx hxy
    have lifted : (flagged M Q).Reach (x, false) := by
      refine Sys.Reach.induct (M := M) (motive := fun z => (flagged M Q).Reach (z, false))
        (fun z hz => Sys.Reach.init ⟨hz, rfl⟩) ?_ x hx
      intro z w _ ih step
      classical
      have next : (flagged M Q).Reach (w, decide (¬ Q z w)) := ih.step ⟨step, by simp⟩
      have off : decide (¬ Q z w) = false := h _ next
      rw [off] at next
      exact next
    classical
    have next : (flagged M Q).Reach (y, decide (¬ Q x y)) := lifted.step ⟨hxy, by simp⟩
    have off := h _ next
    simpa using off

theorem require_fails_no_obligation (obs : α → S) (calls : S → K → Prop) (a : Action K S) (x y : α)
    (blocked : ∀ k, ¬ a.before k (obs x) ∨ ¬ a.rest k (obs x) (obs y)) : assertStep obs calls a x y := by
  intro k _ hfit
  rcases blocked k with b | b
  · exact absurd hfit.1 b
  · exact absurd hfit.2 b

theorem stutter_obligation (obs : α → S) (calls : S → K → Prop) (a : Action K S) {x y : α}
    (same : obs y = obs x) :
    assertStep obs calls a x y ↔ ∀ k, calls (obs x) k → a.fits k (obs x) (obs x) → a.cond k (obs x) := by
  unfold assertStep
  rw [same]

def stayAction : Action Nat Unit where
  before _ _ := True
  cond k _ := k ≠ 2
  rest _ _ _ := True

theorem frame_hides_stutter :
    let M : Sys Unit := ⟨fun _ => True, fun _ _ => True⟩
    EveryStepJob M (fun x y => id y = id x ∨ assertStep id (fun _ k => k = 2) stayAction x y) ∧
      ¬ assertMapped M id (fun _ k => k = 2) stayAction := by
  intro M
  exact ⟨(everyStepJob_iff _ _).mpr fun _ _ _ _ => Or.inl rfl,
    fun h => h () () 2 (Sys.Reach.init trivial) trivial rfl ⟨trivial, trivial⟩ rfl⟩

def csAssert {D E : Type} (M : Sys ((D → S) × E)) (calls : S → K → Prop) (a : Action K S) : Prop :=
  ∀ i, assertMapped M (at_ i) calls a

theorem csAssert_iff {D E : Type} (M : Sys ((D → S) × E)) (calls : S → K → Prop) (a : Action K S) :
    csAssert M calls a ↔ EveryStepJob M (fun x y => ∀ i, assertStep (at_ i) calls a x y) := by
  rw [everyStepJob_iff]
  exact ⟨fun h x y hx hxy i k hc hfit => h i x y k hx hxy hc hfit,
    fun h i x y k hx hxy hc hfit => h x y hx hxy i k hc hfit⟩

theorem csAssert_witness {D E : Type} {M : Sys ((D → S) × E)} {calls : S → K → Prop} {a : Action K S}
    (h : ¬ csAssert M calls a) :
    ∃ i x y k, M.Reach x ∧ M.step x y ∧ calls (x.1 i) k ∧ a.fits k (x.1 i) (y.1 i) ∧ ¬ a.cond k (x.1 i) := by
  apply Classical.byContradiction
  intro none
  apply h
  intro i x y k hx hxy hc hfit
  exact Classical.byContradiction fun bad => none ⟨i, x, y, k, hx, hxy, hc, hfit, bad⟩

theorem reading1_gives_reading2 {M : Sys α} {obs : α → S} {calls : S → K → Prop} {a : Action K S}
    (h : assertMapped M obs calls a) : assertMappedSome M obs calls a :=
  fun x y hx hxy ⟨k, hc, hfit⟩ => ⟨k, hc, hfit, h x y k hx hxy hc hfit⟩

theorem reading2_not_reading1 :
    assertMappedSome narrowModel id (fun _ k => k = 1 ∨ k = 2) narrowGo ∧
      ¬ assertMapped narrowModel id (fun _ k => k = 1 ∨ k = 2) narrowGo := by
  refine ⟨fun x y _ hxy _ => ⟨1, Or.inl rfl, hxy, fun e => Nat.noConfusion (Nat.succ.inj e)⟩,
    missing_call_passes.2⟩

end MappedJob

end Talia
