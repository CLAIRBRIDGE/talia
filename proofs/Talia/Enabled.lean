import Talia.Core

/-!
# `enabled` of an action of an instance with `maps`

`enabled X` is the guard `G(X)`; refinement fairness reads the abstract guard on the mapped state, on native and TLC.
Code: `src/explore/liveness/refinement_conditions.rs` (`refinement_guard_enabled`),
`src/modules/guards.rs`, `src/modules/relations.rs` (an upper limit at 1,000 paths).

An action `go` of the cell, read through the mapping `m` of the entry state, is a relation
`rel` on cell states and a guard `guard` on cell states. Three meanings of `enabled go` at an
entry state `x`:

- `enabledA` (option A): the guard on the mapped values, `guard (m x)`.
- `enabledB` (option B): a step of the entry from `x` whose mapped values fit
  `go`.
- `enabledSubst`: TLA+ `ENABLED` of `go` with the mapping substituted (Specifying Systems,
  section 17.8): some entry state `y`, a step of the entry or
  not, with `rel (m x) (m y)`.

`rel` is any relation, so every theorem also holds for the form with a change,
`rel s t ∧ s ≠ t` (`ENABLED <<go>>_v`, the form of fairness).
-/

set_option linter.unusedSectionVars false

namespace Talia

section Mapped

variable {α S : Type}

/-- An action of the cell over cell states: its relation and its guard. -/
structure MappedAction (S : Type) where
  rel : S → S → Prop
  guard : S → Prop

/-- Option A: the guard of `go` on the mapped values. -/
def enabledA (m : α → S) (a : MappedAction S) (x : α) : Prop := a.guard (m x)

/-- Option B: a step of the entry from `x` whose mapped values fit `go`. -/
def enabledB (M : Sys α) (m : α → S) (a : MappedAction S) (x : α) : Prop :=
  ∃ y, M.step x y ∧ a.rel (m x) (m y)

/-- TLA+ `ENABLED` of `go` with the mapping substituted: some entry state `y` whose mapped
values fit `go`. -/
def enabledSubst (m : α → S) (a : MappedAction S) (x : α) : Prop :=
  ∃ y, a.rel (m x) (m y)

/-- ASSUMPTION the guard covers the relation: each state with a step of `go` passes the
guard. The code builds the guard as an upper limit (`relations.rs`, `fair_path.rs`). -/
def GuardCovers (a : MappedAction S) : Prop := ∀ s t, a.rel s t → a.guard s

/-- ASSUMPTION the guard is tight: a state that passes the guard has a step of `go`. -/
def GuardTight (a : MappedAction S) : Prop := ∀ s, a.guard s → ∃ t, a.rel s t

/-- ASSUMPTION the mapping reaches each target of `go`: each cell state that `go` can reach
from a mapped state is the mapped value of some entry state. -/
def MapOnto (m : α → S) (a : MappedAction S) : Prop :=
  ∀ x t, a.rel (m x) t → ∃ y, m y = t

/-- ASSUMPTION the entry realizes `go`: in each reachable entry state where the guard holds on
the mapped values, the entry has a step whose mapped values fit `go`. -/
def StepsRealize (M : Sys α) (m : α → S) (a : MappedAction S) : Prop :=
  ∀ x, M.Reach x → a.guard (m x) → ∃ y, M.step x y ∧ a.rel (m x) (m y)

/-- A step of the entry that fits `go` gives TLA+ `ENABLED`. No assumption. -/
theorem enabledB_subst (M : Sys α) (m : α → S) (a : MappedAction S) (x : α)
    (h : enabledB M m a x) : enabledSubst m a x :=
  let ⟨y, _, hr⟩ := h
  ⟨y, hr⟩

/-- When the guard covers the relation, TLA+ `ENABLED` implies option A. -/
theorem enabledSubst_A {m : α → S} {a : MappedAction S} (hG : GuardCovers a) (x : α)
    (h : enabledSubst m a x) : enabledA m a x :=
  let ⟨_, hr⟩ := h
  hG _ _ hr

/-- When the guard is tight and the mapping reaches each target, option A implies TLA+
`ENABLED`. -/
theorem enabledA_subst {m : α → S} {a : MappedAction S} (hT : GuardTight a)
    (hO : MapOnto m a) (x : α) (h : enabledA m a x) : enabledSubst m a x := by
  obtain ⟨t, ht⟩ := hT (m x) h
  obtain ⟨y, hy⟩ := hO x t ht
  exact ⟨y, by rw [hy]; exact ht⟩

/-- When the guard covers the relation, options A and B agree on each reachable state
exactly when the entry realizes `go` (`StepsRealize`). -/
theorem enabledA_iff_B {M : Sys α} {m : α → S} {a : MappedAction S} (hG : GuardCovers a) :
    (∀ x, M.Reach x → (enabledA m a x ↔ enabledB M m a x)) ↔ StepsRealize M m a := by
  constructor
  · intro h x hx hg
    exact (h x hx).1 hg
  · intro h x hx
    exact ⟨fun hg => h x hx hg, fun ⟨y, _, hr⟩ => hG _ _ hr⟩

/-! ### The counterexamples -/

/-- The cell action `go`: `require n == 0`, `next { n' = 1 }`. -/
def goOnce : MappedAction Nat := ⟨fun s t => s = 0 ∧ t = 1, fun s => s = 0⟩

/-- The guard of `goOnce` covers its relation. -/
theorem goOnce_covers : GuardCovers goOnce := fun _ _ h => h.1

/-- The guard of `goOnce` is tight. -/
theorem goOnce_tight : GuardTight goOnce := fun _ h => ⟨1, h, rfl⟩

/-- An entry that never steps: `x` starts at 0. -/
def stays : Sys Nat := ⟨fun x => x = 0, fun _ _ => False⟩

/-- A and TLA+ `ENABLED` hold and B fails, with the guard tight and covering and the
mapping `n = x` onto: the entry never takes `go`. So A is not B without `StepsRealize`. -/
theorem A_not_B :
    GuardCovers goOnce ∧ GuardTight goOnce ∧ MapOnto id goOnce ∧
      enabledA id goOnce 0 ∧ enabledSubst id goOnce 0 ∧ ¬ enabledB stays id goOnce 0 :=
  ⟨goOnce_covers, goOnce_tight, fun _ t _ => ⟨t, rfl⟩, rfl, ⟨1, rfl, rfl⟩,
    fun ⟨_, h, _⟩ => h⟩

/-- With the mapping `n = 0` (a constant), A holds and TLA+ `ENABLED` fails: no entry
state maps to `n = 1`. -/
theorem A_not_subst :
    GuardCovers goOnce ∧ GuardTight goOnce ∧
      enabledA (fun _ : Nat => 0) goOnce 0 ∧ ¬ enabledSubst (fun _ : Nat => 0) goOnce 0 :=
  ⟨goOnce_covers, goOnce_tight, rfl, fun ⟨_, h⟩ => absurd h.2 (by decide : ¬ (0 : Nat) = 1)⟩

/-! ### Fairness -/

/-- A larger enabled set gives a stronger `WF`: `WF` with `en2` implies `WF` with `en1` when
`en1` implies `en2`. Code comment in `fair_path.rs`: "a larger enabled set can add a failure
and cannot hide one". -/
theorem WF_antitone {en1 en2 : α → Prop} {tk : α → α → Prop} (σ : Nat → α)
    (h : ∀ x, en1 x → en2 x) (hw : WF en2 tk σ) : WF en1 tk σ := by
  intro ⟨n, hn⟩
  exact hw ⟨n, fun i hi => h _ (hn i hi)⟩

/-- The same for `SF`. -/
theorem SF_antitone {en1 en2 : α → Prop} {tk : α → α → Prop} (σ : Nat → α)
    (h : ∀ x, en1 x → en2 x) (hs : SF en2 tk σ) : SF en1 tk σ := by
  intro hi
  exact hs fun n => let ⟨i, hni, he⟩ := hi n; ⟨i, hni, h _ he⟩

/-- Refinement fairness: when the guard covers the relation, a behaviour that meets `WF`
of `go` with option A meets `WF` of `go` with TLA+ `ENABLED`. So a refinement fairness check
that reads option A and says Holds is right by TLA+. -/
theorem fair_A_sound {m : α → S} {a : MappedAction S} (hG : GuardCovers a) (σ : Nat → α)
    (h : WF (enabledA m a) (fun x y => a.rel (m x) (m y)) σ) :
    WF (enabledSubst m a) (fun x y => a.rel (m x) (m y)) σ :=
  WF_antitone σ (enabledSubst_A hG) h

/-- Refinement fairness with option B gives a false Holds. The entry `stays` never moves
and the mapping is `n = x`: TLA+ `ENABLED go` holds in every state and `go` is never taken,
so `WF(go)` fails on the one behaviour; `WF` read with option B holds, because B is never
true. -/
theorem fair_B_false_holds :
    stays.Run (fun _ => 0) ∧
      WF (enabledB stays id goOnce) (fun x y => goOnce.rel x y) (fun _ => 0) ∧
      ¬ WF (enabledSubst id goOnce) (fun x y => goOnce.rel x y) (fun _ => 0) := by
  refine ⟨⟨rfl, fun _ => Or.inl rfl⟩, fun ⟨n, hn⟩ => ?_, fun hw => ?_⟩
  · obtain ⟨_, h, _⟩ := hn n (Nat.le_refl n)
    exact h.elim
  · obtain ⟨i, _, h⟩ := hw ⟨0, fun _ _ => ⟨1, rfl, rfl⟩⟩ 0
    exact absurd h.2 (by decide : ¬ (0 : Nat) = 1)

/-- Refinement fairness with option A gives a failure that TLA+ does not: under the
constant mapping `n = 0` the guard always holds and `go` is never taken, while TLA+ `ENABLED`
never holds. Native and TLC report this failure. -/
theorem fair_A_stricter :
    stays.Run (fun _ => 0) ∧
      ¬ WF (enabledA (fun _ : Nat => 0) goOnce)
        (fun x y => goOnce.rel ((fun _ : Nat => 0) x) ((fun _ : Nat => 0) y)) (fun _ => 0) ∧
      WF (enabledSubst (fun _ : Nat => 0) goOnce)
        (fun x y => goOnce.rel ((fun _ : Nat => 0) x) ((fun _ : Nat => 0) y)) (fun _ => 0) := by
  refine ⟨⟨rfl, fun _ => Or.inl rfl⟩, fun hw => ?_, fun ⟨n, hn⟩ => ?_⟩
  · obtain ⟨i, _, h⟩ := hw ⟨0, fun _ _ => rfl⟩ 0
    exact absurd h.2 (by decide : ¬ (0 : Nat) = 1)
  · obtain ⟨_, h⟩ := hn n (Nat.le_refl n)
    exact absurd h.2 (by decide : ¬ (0 : Nat) = 1)

end Mapped

end Talia
