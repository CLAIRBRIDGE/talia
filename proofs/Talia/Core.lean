/-!
# Talia: the shared definitions

The rules of the language are lemmas of this one system. Each rule file imports this file:
`Frame.lean` (the frame of a step invariant of an instance), `Instance.lean` (the jobs of a
property of an indexed instance), `Assert.lean` (an `assert` under `maps`).

This file holds:

1. A transition system (`Sys`): initial states and a step relation. A model as the user
   wrote it, with any guards, any links between instances and any number of instances
   changed in one step, is a `Sys` over its whole state.
2. What a job checks: `StateJob` (invariant), `StepJob` (step invariant; in this model a step
   that changes no state is not checked), `ReachJob` (reach), and
   `TemporalJob` (a temporal property, on the behaviours `Sys.Run` that meet the fairness).
   For the view rule and the fairness proofs: `Sys.Reach.induct`, the labelled system
   `LSys` with `LStepJob`, `LSys.Path` and `LTemporalJob`, and `Inf`, `Ev`, `WF`, `SF`.
3. The frame `framed obs P`: the step leaves the observation `obs` as it was, or `P` holds
   on it. One definition for the three forms of an instance: `obs` is the state of a plain
   instance, the state of index `i` of an indexed instance (`at_ i`), or the mapped values
   of an instance with `maps`.
4. The composed state of an indexed instance, `(D → S) × E` (the state of each index and
   the rest of the model), and the jobs of a property of the cell: `csInv`, `csStep`,
   `csReach`, `csTemporal`.
5. An action with an assert (`Action`) and the assert job of the plain and of the mapped
   form (`assertPlain`, `assertMapped`).
6. Each assumption that a theorem may use, as a named definition: `RefinesObs` and
   `Refines` (R), `Independent` (the free product), `FiniteIndex`, `EntryStarts`,
   `MappedReach`, `StepsCover`, `RestEnabled`. A change of an assumption shows each
   theorem that uses it.
-/

namespace Talia

/-- The steps from `a`, zero or more. -/
inductive Star {α : Type} (R : α → α → Prop) (a : α) : α → Prop
  | refl : Star R a a
  | tail {b c : α} : Star R a b → R b c → Star R a c

/-- Two runs, one after the other, are a run. -/
theorem Star.trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : Star R a b) (h2 : Star R b c) : Star R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Star.tail ih hs

/-- One step is a run. -/
theorem Star.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) : Star R a b :=
  Star.tail Star.refl h

/-- A transition system. -/
structure Sys (α : Type u) where
  init : α → Prop
  step : α → α → Prop

structure MapValue (K V : Type) where
  dom : K → Bool
  value : K → V
  size : Int

/-- A state that a run from an initial state reaches. -/
def Sys.Reach {α : Type} (M : Sys α) (x : α) : Prop :=
  ∃ x0, M.init x0 ∧ Star M.step x0 x

/-- A step from a reachable state reaches a reachable state. -/
theorem Sys.Reach.step {α : Type} {M : Sys α} {x y : α} (h : M.Reach x) (hs : M.step x y) :
    M.Reach y := by
  obtain ⟨x0, h0, hstar⟩ := h
  exact ⟨x0, h0, Star.tail hstar hs⟩

/-- An initial state is reachable. -/
theorem Sys.Reach.init {α : Type} {M : Sys α} {x : α} (h : M.init x) : M.Reach x :=
  ⟨x, h, Star.refl⟩

/-- Induction on a reachable state. -/
theorem Sys.Reach.induct {α : Type} {M : Sys α} {motive : α → Prop}
    (h0 : ∀ x, M.init x → motive x)
    (hs : ∀ x y, M.Reach x → motive x → M.step x y → motive y) :
    ∀ x, M.Reach x → motive x := by
  intro x ⟨x0, hinit, hstar⟩
  induction hstar with
  | refl => exact h0 x0 hinit
  | @tail b c hb hbc ih => exact hs b c ⟨x0, hinit, hb⟩ ih hbc

def Sys.ReachAt {α : Type u} (M : Sys α) : Nat → α → Prop
  | 0, x => M.init x
  | n + 1, y => ∃ x, M.ReachAt n x ∧ M.step x y

/-- A labelled transition system. `E` is what a check reads of a step (an action label, or a
whole step observation). Two labels may join the same two states. -/
structure LSys (α E : Type) where
  init : α → Prop
  step : α → E → α → Prop

/-- The same system with the labels forgotten. -/
def LSys.toSys {α E : Type} (M : LSys α E) : Sys α :=
  ⟨M.init, fun x y => ∃ e, M.step x e y⟩

/-- One notion of reachability: the one of `Sys`. -/
def LSys.Reach {α E : Type} (M : LSys α E) (x : α) : Prop := M.toSys.Reach x

/-- A step job that reads the label: `Q` on each reachable labelled step, stutters included
when the system has them as steps. -/
def LStepJob {α E : Type} (M : LSys α E) (Q : α → E → α → Prop) : Prop :=
  ∀ x e y, M.Reach x → M.step x e y → Q x e y

/-! ### Behaviours -/

/-- `[]<>P` on the positions of a behaviour. -/
def Inf (P : Nat → Prop) : Prop := ∀ n, ∃ i, n ≤ i ∧ P i

/-- `<>[]P` on the positions of a behaviour. -/
def Ev (P : Nat → Prop) : Prop := ∃ n, ∀ i, n ≤ i → P i

def Sys.withStutter {α : Type} (M : Sys α) : Sys α :=
  ⟨M.init, fun x y => y = x ∨ M.step x y⟩

def Sys.Prefix {α : Type} (M : Sys α) (n : Nat) (σ : Nat → α) : Prop :=
  M.init (σ 0) ∧ ∀ i, i < n → M.step (σ i) (σ (i + 1))

theorem Sys.reachAt_iff_prefix {α : Type} {M : Sys α} {n : Nat} {x : α} :
    M.ReachAt n x ↔ ∃ σ, M.Prefix n σ ∧ σ n = x := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => exact ⟨fun _ => x, ⟨h, by simp⟩, rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, step⟩ := h
      obtain ⟨σ, hp, last⟩ := ih hy
      let τ i := if i = n + 1 then x else σ i
      refine ⟨τ, ⟨?_, ?_⟩, by simp [τ]⟩
      · simpa [τ] using hp.1
      · intro i hi
        have first : i ≠ n + 1 := by omega
        by_cases same : i = n
        · subst i
          simpa [τ, first, last] using step
        · have before : i < n := by omega
          have second : i + 1 ≠ n + 1 := by omega
          simpa only [τ, if_neg first, if_neg second] using hp.2 i before
  · rintro ⟨σ, hp, rfl⟩
    have reaches : ∀ i, i ≤ n → M.ReachAt i (σ i) := by
      intro i
      induction i with
      | zero => intro _; exact hp.1
      | succ i ih =>
        intro hi
        exact ⟨σ i, ih (by omega), hp.2 i (by omega)⟩
    exact reaches n (Nat.le_refl n)

/-- A behaviour of `M` (TLA+): it starts in an initial state, and each step is a step of `M`
or a stutter. -/
def Sys.Run {α : Type} (M : Sys α) (σ : Nat → α) : Prop :=
  M.init (σ 0) ∧ ∀ i, M.withStutter.step (σ i) (σ (i + 1))

theorem Sys.Run.reach {α : Type} {M : Sys α} {σ : Nat → α} (h : M.Run σ) (n : Nat) :
    M.Reach (σ n) := by
  induction n with
  | zero => exact Sys.Reach.init h.1
  | succ n ih =>
    rcases h.2 n with same | step
    · exact same.symm ▸ ih
    · exact ih.step step

/-- A labelled behaviour: each step is a labelled step. No implicit stutter: a model that
stutters has a stutter step with its own label. -/
structure LSys.Path {α E : Type} (M : LSys α E) where
  node : Nat → α
  label : Nat → E
  start : M.init (node 0)
  step : ∀ i, M.step (node i) (label i) (node (i + 1))

/-- `WF(A)` with `en` the state predicate ENABLED <<A>> and `tk` the step <<A>>. They are
separate arguments: a clause of another module, read through a mapping, has an `en` that is
not `∃ t, tk s t` on this module. -/
def WF {α : Type} (en : α → Prop) (tk : α → α → Prop) (σ : Nat → α) : Prop :=
  Ev (fun i => en (σ i)) → Inf (fun i => tk (σ i) (σ (i + 1)))

/-- `SF(A)`, with `en` and `tk` as for `WF`. -/
def SF {α : Type} (en : α → Prop) (tk : α → α → Prop) (σ : Nat → α) : Prop :=
  Inf (fun i => en (σ i)) → Inf (fun i => tk (σ i) (σ (i + 1)))

/-- A temporal job: `T` on each behaviour of `M` that meets the fairness `fair`. -/
def TemporalJob {α : Type} (M : Sys α) (fair : (Nat → α) → Prop) (T : (Nat → α) → Prop) :
    Prop :=
  ∀ σ, M.Run σ → fair σ → T σ

/-- A temporal job on what a check reads: the observation of each state and the label of
each step. The fairness is part of `Φ`. -/
def LTemporalJob {α E O : Type} (M : LSys α E) (obs : α → O) (Φ : (Nat → O × E) → Prop) :
    Prop :=
  ∀ p : M.Path, Φ (fun i => (obs (p.node i), p.label i))

/-- An invariant job: `Q` in each reachable state. -/
def StateJob {α : Type} (M : Sys α) (Q : α → Prop) : Prop :=
  ∀ x, M.Reach x → Q x

/-- A step invariant job: `Q` on each reachable step that changes the state (TLA+
`[][Q]_vars`). -/
def StepJob {α : Type} (M : Sys α) (Q : α → α → Prop) : Prop :=
  ∀ x y, M.Reach x → M.step x y → x ≠ y → Q x y

def Sys.labelled {α : Type} (M : Sys α) : LSys α Unit := ⟨M.init, fun x _ y => M.step x y⟩

def EveryStepJob {α : Type} (M : Sys α) (Q : α → α → Prop) : Prop :=
  LStepJob M.labelled (fun x _ y => Q x y)

theorem Sys.labelled_toSys {α : Type} (M : Sys α) : M.labelled.toSys = M := by
  cases M with
  | mk init step =>
    simp only [LSys.toSys, Sys.labelled, Sys.mk.injEq, true_and]
    funext x y
    exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem everyStepJob_iff {α : Type} (M : Sys α) (Q : α → α → Prop) :
    EveryStepJob M Q ↔ ∀ x y, M.Reach x → M.step x y → Q x y := by
  unfold EveryStepJob LStepJob LSys.Reach
  rw [Sys.labelled_toSys]
  exact ⟨fun h x y hx hxy => h x () y hx hxy, fun h x _ y hx hxy => h x y hx hxy⟩

/-- A reach job: one reachable state where `Q` holds. -/
def ReachJob {α : Type} (M : Sys α) (Q : α → Prop) : Prop :=
  ∃ x, M.Reach x ∧ Q x

/-- The frame: the step leaves `obs` as it was, or `P` holds on
the values of `obs` before and after. -/
def framed {α β : Type} (obs : α → β) (P : β → β → Prop) (x y : α) : Prop :=
  obs y = obs x ∨ P (obs x) (obs y)

/-- ASSUMPTION R for one observation: each initial state shows an initial state of the cell,
and each reachable step leaves `obs` as it was or is a step of the cell on it. -/
def RefinesObs {α β : Type} (M : Sys α) (C : Sys β) (obs : α → β) : Prop :=
  (∀ x, M.init x → C.init (obs x)) ∧
  (∀ x y, M.Reach x → M.step x y → obs y = obs x ∨ C.step (obs x) (obs y))

section Composed

variable {D S E : Type}

/-- The state of index `i`. -/
def at_ (i : D) : (D → S) × E → S := fun x => x.1 i

/-- ASSUMPTION R for an indexed instance: R for the state of each index. -/
def Refines (M : Sys ((D → S) × E)) (C : Sys S) : Prop :=
  ∀ i, RefinesObs M C (at_ i)

/-- The job `cs.P` of an invariant `P`: `all i in D { P(i) }`. -/
def csInv (M : Sys ((D → S) × E)) (P : S → Prop) : Prop :=
  StateJob M (fun x => ∀ i, P (x.1 i))

/-- The job `cs.P` of a step invariant `P`, with the frame of each index:
`all i in D { cs.s'[i] == cs.s[i] || P(i) }`. -/
def csStep (M : Sys ((D → S) × E)) (P : S → S → Prop) : Prop :=
  StepJob M (fun x y => ∀ i, framed (at_ i) P x y)

/-- The same job without the frame: `all i in D { P(i) }`. -/
def csStepNoFrame (M : Sys ((D → S) × E)) (P : S → S → Prop) : Prop :=
  StepJob M (fun x y => ∀ i, P (x.1 i) (y.1 i))

/-- The job `cs.r` of a reach `r`: one witness per index. -/
def csReach (M : Sys ((D → S) × E)) (r : S → Prop) : Prop :=
  ∀ i, ReachJob M (fun x => r (x.1 i))

/-- One state where `r` holds at every index. Not the job; compared in
`Instance.G5_each_not_all`. -/
def allReach (M : Sys ((D → S) × E)) (r : S → Prop) : Prop :=
  ReachJob M (fun x => ∀ i, r (x.1 i))

/-- The job `cs.T` of a temporal property `T` of the cell: for each `i`, the temporal job
of `T` read on index `i`, over the behaviours of `M` that meet the fairness `fair` of the
spec. TLA+ `\A i \in D : T(i)`. -/
def csTemporal (M : Sys ((D → S) × E)) (fair : (Nat → (D → S) × E) → Prop)
    (T : (Nat → S) → Prop) : Prop :=
  ∀ i, TemporalJob M fair (fun σ => T (fun n => (σ n).1 i))

/-- The state `c` with index `i` set to `t`. -/
def upd [DecidableEq D] (c : D → S) (i : D) (t : S) : D → S :=
  fun j => if j = i then t else c j

/-- The free product: each index runs the cell with no guard of the entry, one index per
step, and the entry steps on its own state alone. A hand-written model with one plain
instance per index and the same entry is this system with `D` the instance names. -/
def free [DecidableEq D] (C : Sys S) (entry : Sys E) : Sys ((D → S) × E) where
  init x := (∀ i, C.init (x.1 i)) ∧ entry.init x.2
  step x y :=
    (∃ i, C.step (x.1 i) (y.1 i) ∧ (∀ j, j ≠ i → y.1 j = x.1 j) ∧ y.2 = x.2) ∨
    (y.1 = x.1 ∧ entry.step x.2 y.2)

/-- ASSUMPTION independent indexes: the model is the free product of the cell and the
entry. -/
def Independent [DecidableEq D] (M : Sys ((D → S) × E)) (C : Sys S) (entry : Sys E) : Prop :=
  M = free C entry

/-- ASSUMPTION a finite index set: a list that holds every index. -/
structure FiniteIndex (D : Type) where
  elems : List D
  complete : ∀ d, d ∈ elems

/-- ASSUMPTION the entry has an initial state. -/
def EntryStarts (entry : Sys E) : Prop := ∃ e, entry.init e

/-- ASSUMPTION an empty index set (a scenario where `D` is empty). -/
def EmptyIndex (D : Type) : Prop := D → False

end Composed

section Asserts

variable {K S : Type}

/-- An action with parameters `k : K` (its parameters and the `choose` binders on the path to
the assert): `before k s` is what the path reads before the assert (its `require`s and the
domains of its binders), `cond k s` the condition of the assert, `rest k s t` the part after
the assert (later `require`s and the `next`). The assert reads the state before the step
and the bound values, where the plain form evaluates it on the path
(`src/backend/resolve/actions.rs`, `ActionKind::Assert`). -/
structure Action (K S : Type) where
  before : K → S → Prop
  cond : K → S → Prop
  rest : K → S → S → Prop

/-- The step `s → t` fits the action with `k`: the relation that the refinement check uses
for an action under `maps`. -/
def Action.fits (a : Action K S) (k : K) (s t : S) : Prop := a.before k s ∧ a.rest k s t

/-- The assert job of the plain form: in each reachable state, for each `k` that the model
calls (`calls s k`) and whose path reaches the assert, the condition holds. -/
def assertPlain (C : Sys S) (calls : S → K → Prop) (a : Action K S) : Prop :=
  ∀ s k, C.Reach s → calls s k → a.before k s → a.cond k s

/-- The assert job under `maps` (the chosen rule): for each reachable step of the entry and
each call `k` of the module's own `step` block on the mapped values for which the step fits
the action, the condition holds on the mapped values before the step. -/
def assertMapped {α : Type} (M : Sys α) (obs : α → S) (calls : S → K → Prop) (a : Action K S) : Prop :=
  ∀ x y k, M.Reach x → M.step x y → calls (obs x) k → a.fits k (obs x) (obs y) → a.cond k (obs x)

/-- ASSUMPTION for A1: each reachable state of the entry shows a reachable state of the cell
alone. -/
def MappedReach {α : Type} (M : Sys α) (C : Sys S) (obs : α → S) : Prop :=
  ∀ x, M.Reach x → C.Reach (obs x)

/-- ASSUMPTION for A2: for each reachable state `s` of the cell and each called `k` whose path
reaches the assert, the entry has a reachable step from a state that shows `s` and that
fits the rest of the action with `k`. -/
def StepsCover {α : Type} (M : Sys α) (C : Sys S) (obs : α → S) (calls : S → K → Prop)
    (a : Action K S) : Prop :=
  ∀ s k, C.Reach s → calls s k → a.before k s →
    ∃ x y, M.Reach x ∧ M.step x y ∧ obs x = s ∧ a.rest k s (obs y)

/-- ASSUMPTION for A3: the part of the action after the assert can always be taken (no
`require` after the assert, and the `next` has a value). -/
def RestEnabled (a : Action K S) : Prop :=
  ∀ k s, a.before k s → ∃ t, a.rest k s t

end Asserts

end Talia
