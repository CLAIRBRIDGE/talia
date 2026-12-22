import Talia.Core

/-!
# A reference for weak and strong fairness on a finite graph, on the core

This file reads no Talia code. It defines:

1. A plain graph: initial states and edges with labels (`Graph`), the input of the
   checker, and its system of the core (`Graph.toSys`). A behavior is a run of the core
   (`Sys.Run`): stuttering is allowed in every state.
2. WF and SF on infinite behaviors (`Clause.Holds`, through `WF` and `SF` of the core), and
   the temporal forms of the fairness matrix: `[]P`, `<>P`, `[]<>P`, `P => <>[]Q` and a fair
   clause (`Goal.Holds`). `[]<>` and `<>[]` are `Inf` and `Ev` of the core.
3. A decision for one lasso (`lassoRun`, `lassoClause`, `lassoGoal`).
4. A checker for a whole graph (`check`).

The theorems at the end of the file say what the checker is known to do:

- `lasso_run_iff`, `lasso_clause_iff`, `lasso_goal_iff`: the decision on a lasso is
  equal to the definition on the infinite behavior of that lasso.
- `check_holds_sound`: `holds` means that every fair infinite run satisfies the goal: the
  temporal job of the core (`TemporalJob`) holds.
- `check_counterexample_sound`: `counterexample l` means that `l` is a fair run that
  violates the goal.
- `check_agrees_on_lassos`: the two statements above, on lassos.

No theorem says that `check` never returns `internal`. That result means that the
witness builder gave a lasso that the decision does not accept. A caller must treat
it as a failure.
-/

set_option linter.unusedSectionVars false

namespace Talia.Fairness

/-! ## The graph -/

structure Edge (S L : Type) where
  src : S
  label : L
  dst : S
  deriving Repr

structure Graph (S L : Type) where
  init : List S
  edges : List (Edge S L)
  deriving Repr

inductive Strength where
  | weak
  | strong
  deriving DecidableEq, Repr

/-- One fair clause, read through two functions on states. -/
structure Clause (S : Type) where
  strength : Strength
  enabled : S → Bool
  taken : S → S → Bool

/-- `clauseOf g strength label changed` is `WF_v(A)` or `SF_v(A)`, where `A` is the
set of edges with `label` and `changed s t` says that the frame `v` changes. The action
is enabled in a state when an edge with its label, and a change of the frame, leaves
that state. A step is a pair of states, so a step counts as `A` when any edge with
this label joins the two states. -/
def clauseOf {S L : Type} [DecidableEq S] [DecidableEq L] (g : Graph S L) (strength : Strength)
    (label : L) (changed : S → S → Bool) : Clause S where
  strength := strength
  enabled s := g.edges.any fun e => decide (e.src = s) && decide (e.label = label) && changed s e.dst
  taken s t :=
    g.edges.any (fun e => decide (e.src = s) && decide (e.dst = t) && decide (e.label = label))
      && changed s t

/-- The action is enabled exactly when one of its steps leaves the state.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem clauseOf_enabled_iff {S L : Type} [DecidableEq S] [DecidableEq L] (g : Graph S L)
    (strength : Strength) (label : L) (changed : S → S → Bool) (s : S) :
    (clauseOf g strength label changed).enabled s = true ↔
      ∃ t, (clauseOf g strength label changed).taken s t = true := by
  simp only [clauseOf, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩, h3⟩
    exact ⟨e.dst, ⟨e, he, ⟨h1, rfl⟩, h2⟩, h3⟩
  · rintro ⟨t, ⟨e, he, ⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨e, he, ⟨h1, h3⟩, by rw [h2]; exact h4⟩

/-- A clause of another module, read on this module through a mapping of states. -/
def Clause.along {S A : Type} (m : S → A) (c : Clause A) : Clause S where
  strength := c.strength
  enabled s := c.enabled (m s)
  taken s t := c.taken (m s) (m t)

/-! ## The definitions on infinite behaviors -/

/-- `WF_v(A) == <>[]ENABLED <<A>>_v => []<><<A>>_v` and
`SF_v(A) == []<>ENABLED <<A>>_v => []<><<A>>_v`: `WF` and `SF` of the core, with the
Boolean tests of the clause. -/
def Clause.Holds {S : Type} (c : Clause S) (σ : Nat → S) : Prop :=
  match c.strength with
  | .weak => WF (fun s => c.enabled s = true) (fun s t => c.taken s t = true) σ
  | .strong => SF (fun s => c.enabled s = true) (fun s t => c.taken s t = true) σ

/-- The graph as a system of the core: a step is an edge, whatever its label. A run of
it (`Sys.Run`) starts in an initial state, and each step is an edge or a stutter. -/
def Graph.toSys {S L : Type} (g : Graph S L) : Sys S where
  init s := s ∈ g.init
  step s t := ∃ e ∈ g.edges, e.src = s ∧ e.dst = t

/-- The temporal forms of the matrix. -/
inductive Goal (S : Type) where
  /-- `[]P` -/
  | always (p : S → Bool)
  /-- `<>P` -/
  | eventually (p : S → Bool)
  /-- `[]<>P` -/
  | recurs (p : S → Bool)
  /-- `P => <>[]Q`, with `P` read in the first state. -/
  | implies (p q : S → Bool)
  /-- A fair clause as an obligation, as for the abstract clause of a refinement. -/
  | clause (c : Clause S)

def Goal.Holds {S : Type} (goal : Goal S) (σ : Nat → S) : Prop :=
  match goal with
  | .always p => ∀ i, p (σ i) = true
  | .eventually p => ∃ i, p (σ i) = true
  | .recurs p => Inf (fun i => p (σ i) = true)
  | .implies p q => p (σ 0) = true → Ev (fun i => q (σ i) = true)
  | .clause c => c.Holds σ

/-! ## Lassos -/

structure Lasso (S : Type) where
  pre : List S
  cyc : List S
  deriving Repr, DecidableEq

/-- The state at position `i` of the infinite behavior of a lasso. -/
def Lasso.at {S : Type} [Inhabited S] (l : Lasso S) (i : Nat) : S :=
  if i < l.pre.length then l.pre.getD i default
  else l.cyc.getD ((i - l.pre.length) % l.cyc.length) default

section Lassos

variable {S L : Type} [Inhabited S] [DecidableEq S]

/-- Some position of the cycle satisfies `f`. -/
def Lasso.onCycleAny (l : Lasso S) (f : Nat → Bool) : Bool :=
  (List.range l.cyc.length).any fun k => f (l.pre.length + k)

/-- All positions of the cycle satisfy `f`. -/
def Lasso.onCycleAll (l : Lasso S) (f : Nat → Bool) : Bool :=
  (List.range l.cyc.length).all fun k => f (l.pre.length + k)

def lassoRun (g : Graph S L) (l : Lasso S) : Bool :=
  decide (l.at 0 ∈ g.init) &&
    (List.range (l.pre.length + l.cyc.length)).all fun i =>
      decide (l.at (i + 1) = l.at i) ||
        g.edges.any fun e => decide (e.src = l.at i) && decide (e.dst = l.at (i + 1))

def lassoClause (c : Clause S) (l : Lasso S) : Bool :=
  match c.strength with
  | .weak =>
    !(l.onCycleAll fun i => c.enabled (l.at i)) ||
      l.onCycleAny fun i => c.taken (l.at i) (l.at (i + 1))
  | .strong =>
    !(l.onCycleAny fun i => c.enabled (l.at i)) ||
      l.onCycleAny fun i => c.taken (l.at i) (l.at (i + 1))

def lassoGoal (goal : Goal S) (l : Lasso S) : Bool :=
  match goal with
  | .always p => (List.range (l.pre.length + l.cyc.length)).all fun i => p (l.at i)
  | .eventually p => (List.range (l.pre.length + l.cyc.length)).any fun i => p (l.at i)
  | .recurs p => l.onCycleAny fun i => p (l.at i)
  | .implies p q => !(p (l.at 0)) || l.onCycleAll fun i => q (l.at i)
  | .clause c => lassoClause c l

/-! ### Periodic functions -/

/-- A function that repeats with period P from N keeps its value after any number of periods.
Test: none of its own; a step of `the lasso theorems`. -/
theorem periodic_shift {α : Type} {f : Nat → α} {N P : Nat}
    (hp : ∀ i, N ≤ i → f (i + P) = f i) (i m : Nat) (hi : N ≤ i) : f (i + m * P) = f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : i + (m + 1) * P = (i + m * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [this, hp _ (by omega), ih]

/-- A position after N of a periodic function has the value of a position in the first period.
Test: none of its own; a step of `the lasso theorems`. -/
theorem periodic_reduce {α : Type} {f : Nat → α} {N P : Nat}
    (hp : ∀ i, N ≤ i → f (i + P) = f i) (hP : 0 < P) :
    ∀ i, N ≤ i → ∃ k, k < P ∧ f i = f (N + k) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i < N + P
    · exact ⟨i - N, by omega, by congr; omega⟩
    · obtain ⟨k, hk, he⟩ := ih (i - P) (by omega) (by omega)
      refine ⟨k, hk, ?_⟩
      have := hp (i - P) (by omega)
      have e : i - P + P = i := by omega
      rw [e] at this
      rw [this, he]

/-- `[]<>` of a periodic Boolean function is "some position of one period".
Test: none of its own; a step of `the lasso theorems`. -/
theorem periodic_inf {f : Nat → Bool} {N P : Nat}
    (hp : ∀ i, N ≤ i → f (i + P) = f i) (hP : 0 < P) :
    Inf (fun i => f i = true) ↔ (List.range P).any (fun k => f (N + k)) = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · intro h
    obtain ⟨i, hi, hf⟩ := h N
    obtain ⟨k, hk, he⟩ := periodic_reduce hp hP i hi
    exact ⟨k, hk, by rw [← he]; exact hf⟩
  · rintro ⟨k, _, hf⟩ n
    refine ⟨N + k + n * P, ?_, ?_⟩
    · have : n ≤ n * P := Nat.le_mul_of_pos_right n hP
      omega
    · show f (N + k + n * P) = true
      rw [periodic_shift hp (N + k) n (by omega)]; exact hf

/-- `<>[]` of a periodic Boolean function is "all positions of one period".
Test: none of its own; a step of `the lasso theorems`. -/
theorem periodic_ev {f : Nat → Bool} {N P : Nat}
    (hp : ∀ i, N ≤ i → f (i + P) = f i) (hP : 0 < P) :
    Ev (fun i => f i = true) ↔ (List.range P).all (fun k => f (N + k)) = true := by
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨n, h⟩ k _
    have : f (N + k + n * P) = true := h (N + k + n * P) (by
      have : n ≤ n * P := Nat.le_mul_of_pos_right n hP
      omega)
    rwa [periodic_shift hp (N + k) n (by omega)] at this
  · intro h
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨k, hk, he⟩ := periodic_reduce hp hP i hi
    rw [he]; exact h k hk

/-- "Always" of a periodic Boolean function is "all positions up to the end of one period".
Test: none of its own; a step of `the lasso theorems`. -/
theorem periodic_all {f : Nat → Bool} {N P : Nat}
    (hp : ∀ i, N ≤ i → f (i + P) = f i) (hP : 0 < P) :
    (∀ i, f i = true) ↔ (List.range (N + P)).all f = true := by
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i _; exact h i
  · intro h i
    by_cases hi : i < N + P
    · exact h i hi
    · obtain ⟨k, hk, he⟩ := periodic_reduce hp hP i (by omega)
      rw [he]; exact h _ (by omega)

/-- "Some time" of a periodic Boolean function is "some position up to the end of one period".
Test: none of its own; a step of `the lasso theorems`. -/
theorem periodic_any {f : Nat → Bool} {N P : Nat}
    (hp : ∀ i, N ≤ i → f (i + P) = f i) (hP : 0 < P) :
    (∃ i, f i = true) ↔ (List.range (N + P)).any f = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hf⟩
    by_cases hi : i < N + P
    · exact ⟨i, hi, hf⟩
    · obtain ⟨k, hk, he⟩ := periodic_reduce hp hP i (by omega)
      exact ⟨N + k, by omega, by rw [← he]; exact hf⟩
  · rintro ⟨i, _, hf⟩; exact ⟨i, hf⟩

/-- The behavior of a lasso repeats with the length of its cycle after its prefix.
Test: none of its own; a step of `the lasso theorems`. -/
theorem Lasso.at_periodic (l : Lasso S) (i : Nat) (hi : l.pre.length ≤ i) :
    l.at (i + l.cyc.length) = l.at i := by
  unfold Lasso.at
  have h1 : ¬ i + l.cyc.length < l.pre.length := by omega
  have h2 : ¬ i < l.pre.length := by omega
  rw [if_neg h1, if_neg h2]
  have : i + l.cyc.length - l.pre.length = (i - l.pre.length) + l.cyc.length := by omega
  rw [this, Nat.add_mod_right]

/-! ### The decision on a lasso equals the definition -/

/-- The decision `lassoRun` on a lasso is the run of the core on its behavior.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem lasso_run_iff (g : Graph S L) (l : Lasso S) (hc : l.cyc ≠ []) :
    g.toSys.Run l.at ↔ lassoRun g l = true := by
  have hP : 0 < l.cyc.length := List.length_pos_iff.mpr hc
  have hp : ∀ i, l.pre.length ≤ i →
      (fun i => decide (l.at (i + 1) = l.at i) ||
        g.edges.any fun e => decide (e.src = l.at i) && decide (e.dst = l.at (i + 1))) (i + l.cyc.length)
      = (fun i => decide (l.at (i + 1) = l.at i) ||
        g.edges.any fun e => decide (e.src = l.at i) && decide (e.dst = l.at (i + 1))) i := by
    intro i hi
    have e1 := l.at_periodic i hi
    have e2 := l.at_periodic (i + 1) (by omega)
    have e3 : i + l.cyc.length + 1 = i + 1 + l.cyc.length := by omega
    simp only [e1, e3, e2]
  have key := periodic_all (f := fun i => decide (l.at (i + 1) = l.at i) ||
        g.edges.any fun e => decide (e.src = l.at i) && decide (e.dst = l.at (i + 1)))
      (N := l.pre.length) hp hP
  unfold Sys.Run Sys.withStutter lassoRun
  simp only [Graph.toSys, Bool.and_eq_true, decide_eq_true_eq]
  rw [← key]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]

/-- The decision `lassoClause` on a lasso is WF or SF of the core on its behavior.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem lasso_clause_iff (c : Clause S) (l : Lasso S) (hc : l.cyc ≠ []) :
    c.Holds l.at ↔ lassoClause c l = true := by
  have hP : 0 < l.cyc.length := List.length_pos_iff.mpr hc
  have he : ∀ i, l.pre.length ≤ i →
      (fun i => c.enabled (l.at i)) (i + l.cyc.length) = (fun i => c.enabled (l.at i)) i := by
    intro i hi
    simp only [l.at_periodic i hi]
  have ht : ∀ i, l.pre.length ≤ i →
      (fun i => c.taken (l.at i) (l.at (i + 1))) (i + l.cyc.length)
        = (fun i => c.taken (l.at i) (l.at (i + 1))) i := by
    intro i hi
    have e3 : i + l.cyc.length + 1 = i + 1 + l.cyc.length := by omega
    simp only [e3, l.at_periodic i hi, l.at_periodic (i + 1) (by omega)]
  have hT := periodic_inf (f := fun i => c.taken (l.at i) (l.at (i + 1))) (N := l.pre.length) ht hP
  unfold Clause.Holds lassoClause Lasso.onCycleAny Lasso.onCycleAll
  cases hs : c.strength with
  | weak =>
    have hE := periodic_ev (f := fun i => c.enabled (l.at i)) (N := l.pre.length) he hP
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      by_cases hb : (List.range l.cyc.length).all (fun k => c.enabled (l.at (l.pre.length + k))) = true
      · exact Or.inr (hT.mp (h (hE.mpr hb)))
      · exact Or.inl (by simpa using hb)
    · rintro (h | h) hev
      · have := hE.mp hev
        rw [h] at this; cases this
      · exact hT.mpr h
  | strong =>
    have hE := periodic_inf (f := fun i => c.enabled (l.at i)) (N := l.pre.length) he hP
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      by_cases hb : (List.range l.cyc.length).any (fun k => c.enabled (l.at (l.pre.length + k))) = true
      · exact Or.inr (hT.mp (h (hE.mpr hb)))
      · exact Or.inl (by simpa using hb)
    · rintro (h | h) hev
      · have := hE.mp hev
        rw [h] at this; cases this
      · exact hT.mpr h

/-- The decision `lassoGoal` on a lasso is the temporal form on its behavior.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem lasso_goal_iff (goal : Goal S) (l : Lasso S) (hc : l.cyc ≠ []) :
    goal.Holds l.at ↔ lassoGoal goal l = true := by
  have hP : 0 < l.cyc.length := List.length_pos_iff.mpr hc
  have lift : ∀ p : S → Bool, ∀ i, l.pre.length ≤ i →
      (fun i => p (l.at i)) (i + l.cyc.length) = (fun i => p (l.at i)) i := by
    intro p i hi
    simp only [l.at_periodic i hi]
  cases goal with
  | always p => exact periodic_all (f := fun i => p (l.at i)) (N := l.pre.length) (lift p) hP
  | eventually p => exact periodic_any (f := fun i => p (l.at i)) (N := l.pre.length) (lift p) hP
  | recurs p => exact periodic_inf (f := fun i => p (l.at i)) (N := l.pre.length) (lift p) hP
  | implies p q =>
    have hq := periodic_ev (f := fun i => q (l.at i)) (N := l.pre.length) (lift q) hP
    simp only [Goal.Holds, lassoGoal, Lasso.onCycleAll, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      by_cases hb : p (l.at 0) = true
      · exact Or.inr (hq.mp (h hb))
      · exact Or.inl (by simpa using hb)
    · rintro (h | h) hb
      · rw [h] at hb; cases hb
      · exact hq.mpr h
  | clause c => exact lasso_clause_iff c l hc

end Lassos

/-! ## Reachability -/

section Search

variable {S L : Type} [Inhabited S] [DecidableEq S]

/-- A path through the pairs of `K`. -/
inductive PairPath (K : List (S × S)) (a : S) : S → Prop where
  | refl : PairPath K a a
  | step {b c : S} : PairPath K a b → (b, c) ∈ K → PairPath K a c

/-- Two paths through a list of pairs join.
Test: none of its own; a step of `check_holds_sound`. -/
theorem PairPath.trans {K : List (S × S)} {a b c : S} (h1 : PairPath K a b) (h2 : PairPath K b c) :
    PairPath K a c := by
  induction h2 with
  | refl => exact h1
  | step _ h ih => exact PairPath.step ih h

def swapPairs (K : List (S × S)) : List (S × S) := K.map fun p => (p.2, p.1)

/-- A path through a list of pairs is a path back through the swapped pairs.
Test: none of its own; a step of `check_holds_sound`. -/
theorem PairPath.swap {K : List (S × S)} {a b : S} (h : PairPath K a b) :
    PairPath (swapPairs K) b a := by
  induction h with
  | refl => exact PairPath.refl
  | step _ h ih =>
    refine PairPath.trans (PairPath.step PairPath.refl ?_) ih
    exact List.mem_map.mpr ⟨_, h, rfl⟩

/-- Removes repeated items. -/
def dedup : List S → List S
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

/-- `dedup` keeps exactly the items of the list.
Test: none of its own; a step of `check_holds_sound`. -/
theorem mem_dedup (l : List S) (x : S) : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact (ih).mp h
        · exact hx
    · simp [ih]

def newStates (K : List (S × S)) (R : List S) : List S :=
  K.filterMap fun p => if p.1 ∈ R ∧ p.2 ∉ R then some p.2 else none

/-- When the fuel ends, the result takes all targets. That is too much, not too little,
so a state that a path reaches is always in the result. -/
def reachFuel (K : List (S × S)) : Nat → List S → List S
  | 0, R => R ++ K.map Prod.snd
  | n + 1, R =>
    let new := newStates K R
    if new.isEmpty then R else reachFuel K n (R ++ dedup new)

def reach (K : List (S × S)) (starts : List S) : List S :=
  reachFuel K (K.length + 1) starts

/-- Each start is in the result of `reachFuel`.
Test: none of its own; a step of `check_holds_sound`. -/
theorem reachFuel_start (K : List (S × S)) (n : Nat) (R : List S) (x : S) (h : x ∈ R) :
    x ∈ reachFuel K n R := by
  induction n generalizing R with
  | zero => simp [reachFuel, h]
  | succ n ih =>
    simp only [reachFuel]
    split
    · exact h
    · exact ih _ (List.mem_append_left _ h)

/-- The result of `reachFuel` is closed under the pairs.
Test: none of its own; a step of `check_holds_sound`. -/
theorem reachFuel_closed (K : List (S × S)) (n : Nat) (R : List S) (u v : S) (hp : (u, v) ∈ K)
    (hu : u ∈ reachFuel K n R) : v ∈ reachFuel K n R := by
  induction n generalizing R with
  | zero =>
    simp only [reachFuel]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
  | succ n ih =>
    simp only [reachFuel] at hu ⊢
    split at hu
    · rename_i hnew
      rw [if_pos hnew]
      apply Classical.byContradiction
      intro hv
      have : v ∈ newStates K R := by
        simp only [newStates, List.mem_filterMap]
        exact ⟨(u, v), hp, by simp [hu, hv]⟩
      simp only [List.isEmpty_iff] at hnew
      rw [hnew] at this
      cases this
    · rename_i hnew
      rw [if_neg hnew]
      exact ih _ hu

/-- Each state that a path reaches from a start is in `reach`.
Test: none of its own; a step of `check_holds_sound`. -/
theorem mem_reach {K J : List (S × S)} {starts : List S} {a b : S} (hsub : ∀ p ∈ J, p ∈ K)
    (ha : a ∈ starts) (h : PairPath J a b) : b ∈ reach K starts := by
  induction h with
  | refl => exact reachFuel_start _ _ _ _ ha
  | step _ hp ih => exact reachFuel_closed _ _ _ _ _ (hsub _ hp) ih

/-! ## The search for a fair strongly connected set of steps -/

/-- The pairs of `K` with both ends on a cycle through `r`. -/
def scc (K : List (S × S)) (r : S) : List (S × S) :=
  let fw := reach K [r]
  let bw := reach (swapPairs K) [r]
  K.filter fun p => decide (p.1 ∈ fw) && decide (p.1 ∈ bw) && decide (p.2 ∈ fw) && decide (p.2 ∈ bw)

def weakFails (K : List (S × S)) (c : Clause S) : Bool :=
  decide (c.strength = .weak) && K.all (fun p => c.enabled p.1) && !K.any (fun p => c.taken p.1 p.2)

def strongBinds (K : List (S × S)) (c : Clause S) : Bool :=
  decide (c.strength = .strong) && K.any (fun p => c.enabled p.1) && !K.any (fun p => c.taken p.1 p.2)

/-- Looks for a set of steps that a fair cycle can cover. A clause that this set can never
satisfy removes the set (weak) or the states where the clause is enabled (strong). When the
fuel ends, the set stands as a candidate, and the witness check decides. -/
def search (cs : List (Clause S)) (buchi : List (S → Bool)) : Nat → List (S × S) → Option (List (S × S))
  | 0, K => if K.isEmpty then none else some K
  | n + 1, K =>
    (dedup (K.map Prod.fst)).findSome? fun r =>
      let C := scc K r
      if C.isEmpty then none
      else if buchi.any (fun b => !C.any fun p => b p.1) then none
      else if cs.any (weakFails C) then none
      else
        match cs.find? (strongBinds C) with
        | some c => search cs buchi n (C.filter fun p => !c.enabled p.1 && !c.enabled p.2)
        | none => some C

/-! ## The steps of an infinite behavior -/

def pairAt (σ : Nat → S) (i : Nat) : S × S := (σ i, σ (i + 1))

/-- `C` is the set of steps that `σ` takes for ever, and after `M` it takes no other. -/
structure Tail (σ : Nat → S) (M : Nat) (C : List (S × S)) : Prop where
  stays : ∀ i, M ≤ i → pairAt σ i ∈ C
  recurs : ∀ c ∈ C, ∀ n, ∃ i, n ≤ i ∧ pairAt σ i = c

/-- A tail from M is a tail from any later position.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.mono {σ : Nat → S} {M M' : Nat} {C : List (S × S)} (t : Tail σ M C) (h : M ≤ M') :
    Tail σ M' C := ⟨fun i hi => t.stays i (by omega), t.recurs⟩

/-- After some position, a behavior takes no step of a finite list that it takes only finitely often.
Test: none of its own; a step of `check_holds_sound`. -/
theorem bound_exists (σ : Nat → S) (P : List (S × S)) :
    ∃ M, ∀ c ∈ P, (¬ ∀ n, ∃ i, n ≤ i ∧ pairAt σ i = c) → ∀ i, M ≤ i → pairAt σ i ≠ c := by
  induction P with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases hx : ∀ n, ∃ i, n ≤ i ∧ pairAt σ i = x
    · refine ⟨M, fun c hc hn i hi => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hx hn
      · exact hM c hc hn i hi
    · have hx' := hx
      simp only [Classical.not_forall, not_exists, not_and] at hx'
      obtain ⟨B, hB⟩ := hx'
      refine ⟨max M B, fun c hc hn i hi => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hB i (by omega)
      · exact hM c hc hn i (by omega)

/-- A behavior whose steps are in a finite list has a tail.
Test: none of its own; a step of `check_holds_sound`. -/
theorem tail_exists (σ : Nat → S) (P : List (S × S)) (hP : ∀ i, pairAt σ i ∈ P) :
    ∃ M C, Tail σ M C := by
  classical
  obtain ⟨M, hM⟩ := bound_exists σ P
  refine ⟨M, P.filter (fun c => decide (∀ n, ∃ i, n ≤ i ∧ pairAt σ i = c)), ?_, ?_⟩
  · intro i hi
    refine List.mem_filter.mpr ⟨hP i, decide_eq_true ?_⟩
    apply Classical.byContradiction
    intro hn
    exact hM _ (hP i) hn i hi rfl
  · intro c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2

/-- In its tail, a behavior goes from one position to a later one through the tail steps.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.reach_forward {σ : Nat → S} {M : Nat} {C : List (S × S)} (t : Tail σ M C) (i d : Nat)
    (hi : M ≤ i) : PairPath C (σ i) (σ (i + d)) := by
  induction d with
  | zero => exact PairPath.refl
  | succ d ih => exact PairPath.step ih (t.stays (i + d) (by omega))

/-- A state that the behavior visits for ever. -/
def Visits (σ : Nat → S) (x : S) : Prop := ∀ n, ∃ i, n ≤ i ∧ σ i = x

/-- A behavior visits the source of each tail step for ever.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.visits_src {σ : Nat → S} {M : Nat} {C : List (S × S)} (t : Tail σ M C)
    {p : S × S} (hp : p ∈ C) : Visits σ p.1 := by
  intro n
  obtain ⟨i, hi, he⟩ := t.recurs p hp n
  exact ⟨i, hi, by rw [← he]; rfl⟩

/-- A behavior visits the target of each tail step for ever.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.visits_dst {σ : Nat → S} {M : Nat} {C : List (S × S)} (t : Tail σ M C)
    {p : S × S} (hp : p ∈ C) : Visits σ p.2 := by
  intro n
  obtain ⟨i, hi, he⟩ := t.recurs p hp n
  exact ⟨i + 1, by omega, by rw [← he]; rfl⟩

/-- Two states that a behavior visits for ever are joined by tail steps.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.connected {σ : Nat → S} {M : Nat} {C : List (S × S)} (t : Tail σ M C) {x y : S}
    (hx : Visits σ x) (hy : Visits σ y) : PairPath C x y := by
  obtain ⟨i, hi, rfl⟩ := hx M
  obtain ⟨j, hj, rfl⟩ := hy i
  have := t.reach_forward i (j - i) hi
  have e : i + (j - i) = j := by omega
  rwa [e] at this

/-- The tail steps lie in one strongly connected set.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.sub_scc {σ : Nat → S} {M : Nat} {C K : List (S × S)} (t : Tail σ M C)
    (hsub : ∀ p ∈ C, p ∈ K) {r : S} (hr : Visits σ r) : ∀ p ∈ C, p ∈ scc K r := by
  intro p hp
  have mem : ∀ x, Visits σ x → x ∈ reach K [r] ∧ x ∈ reach (swapPairs K) [r] := by
    intro x hx
    refine ⟨mem_reach hsub (List.mem_singleton.mpr rfl) (t.connected hr hx), ?_⟩
    have hsw : PairPath (swapPairs C) r x := (t.connected hx hr).swap
    refine mem_reach ?_ (List.mem_singleton.mpr rfl) hsw
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨q', hsub _ hq', rfl⟩
  have h1 := mem _ (t.visits_src hp)
  have h2 := mem _ (t.visits_dst hp)
  simp only [scc, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hsub _ hp, ⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩

/-- A set of steps of a fair behavior meets each clause.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.weak_met {σ : Nat → S} {M : Nat} {C : List (S × S)} (t : Tail σ M C) {c : Clause S}
    (hc : c.Holds σ) (hs : c.strength = .weak) (hall : ∀ p ∈ C, c.enabled p.1 = true) :
    ∃ p ∈ C, c.taken p.1 p.2 = true := by
  unfold Clause.Holds at hc
  rw [hs] at hc
  have := hc ⟨M, fun i hi => hall _ (t.stays i hi)⟩
  obtain ⟨i, hi, ht⟩ := this M
  exact ⟨_, t.stays i hi, ht⟩

/-- A tail of a fair behavior with a step where a strong clause is enabled takes that clause.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.strong_met {σ : Nat → S} {M : Nat} {C : List (S × S)} (t : Tail σ M C) {c : Clause S}
    (hc : c.Holds σ) (hs : c.strength = .strong) {q : S × S} (hq : q ∈ C)
    (hen : c.enabled q.1 = true) : ∃ p ∈ C, c.taken p.1 p.2 = true := by
  unfold Clause.Holds at hc
  rw [hs] at hc
  have := hc (fun n => by
    obtain ⟨i, hi, he⟩ := t.recurs q hq n
    exact ⟨i, hi, by rw [← hen, ← he]; rfl⟩)
  obtain ⟨i, hi, ht⟩ := this M
  exact ⟨_, t.stays i hi, ht⟩

/-- If a fair behavior takes the steps `C` for ever, the search does not return `none`.
Test: none of its own; a step of `check_holds_sound`. -/
theorem search_complete (cs : List (Clause S)) (buchi : List (S → Bool)) {σ : Nat → S} {M : Nat}
    {C : List (S × S)} (t : Tail σ M C) (hfair : ∀ c ∈ cs, c.Holds σ)
    (hb : ∀ b ∈ buchi, ∃ p ∈ C, b p.1 = true) (fuel : Nat) :
    ∀ K, (∀ p ∈ C, p ∈ K) → (search cs buchi fuel K).isSome = true := by
  have hne : ∃ p, p ∈ C := ⟨_, t.stays M (Nat.le_refl M)⟩
  obtain ⟨p0, hp0⟩ := hne
  induction fuel with
  | zero =>
    intro K hsub
    have hK : K ≠ [] := fun h => by
      have := hsub p0 hp0
      rw [h] at this; cases this
    simp [search, hK]
  | succ n ih =>
    intro K hsub
    simp only [search]
    rw [List.findSome?_isSome_iff]
    refine ⟨p0.1, ?_, ?_⟩
    · exact (mem_dedup _ _).mpr (List.mem_map.mpr ⟨p0, hsub _ hp0, rfl⟩)
    · have hC := t.sub_scc hsub (t.visits_src hp0)
      generalize hD : scc K p0.1 = D at hC
      have hDne : D.isEmpty = false := by
        cases D with
        | nil => have := hC p0 hp0; cases this
        | cons _ _ => rfl
      have hbuchi : buchi.any (fun b => !D.any fun p => b p.1) = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨b, hbm, hbn⟩ := List.any_eq_true.mp h
        obtain ⟨p, hp, hpb⟩ := hb b hbm
        have : D.any (fun p => b p.1) = true := List.any_eq_true.mpr ⟨p, hC _ hp, hpb⟩
        rw [this] at hbn
        cases hbn
      have hweak : cs.any (weakFails D) = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨c, hcm, hcw⟩ := List.any_eq_true.mp h
        simp only [weakFails, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hcw
        obtain ⟨⟨hs, hall⟩, hnone⟩ := hcw
        obtain ⟨p, hp, hpt⟩ := t.weak_met (hfair c hcm) hs (fun p hp => hall p (hC _ hp))
        have : D.any (fun p => c.taken p.1 p.2) = true := List.any_eq_true.mpr ⟨p, hC _ hp, hpt⟩
        rw [this] at hnone
        cases hnone
      simp only [hDne, hbuchi, hweak, if_false, Bool.false_eq_true]
      cases hf : cs.find? (strongBinds D) with
      | none => simp
      | some c =>
        simp only
        apply ih
        have hsb := List.find?_some hf
        have hcm := List.mem_of_find?_eq_some hf
        simp only [strongBinds, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsb
        obtain ⟨⟨hs, _⟩, hnone⟩ := hsb
        have noen : ∀ q ∈ C, c.enabled q.1 = false := by
          intro q hq
          rw [Bool.eq_false_iff]
          intro hen
          obtain ⟨p, hp, hpt⟩ := t.strong_met (hfair c hcm) hs hq hen
          have : D.any (fun p => c.taken p.1 p.2) = true := List.any_eq_true.mpr ⟨p, hC _ hp, hpt⟩
          rw [this] at hnone
          cases hnone
        intro p hp
        have hdst : c.enabled p.2 = false := by
          obtain ⟨i, hi, he⟩ := t.recurs p hp M
          have := noen _ (t.stays (i + 1) (by omega))
          have e : (pairAt σ (i + 1)).1 = p.2 := by rw [← he]; rfl
          rwa [e] at this
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hC _ hp, noen _ hp, hdst⟩

/-! ## From a goal to the search -/

def Graph.nodes (g : Graph S L) : List S :=
  dedup (g.init ++ g.edges.map (·.src) ++ g.edges.map (·.dst))

/-- All steps of the graph: the edges, and a stutter at each state. -/
def Graph.pairs (g : Graph S L) : List (S × S) :=
  dedup (g.edges.map (fun e => (e.src, e.dst)) ++ g.nodes.map (fun s => (s, s)))

/-- Each state of a run is a node of the graph.
Test: none of its own; a step of `check_holds_sound`. -/
theorem run_node {g : Graph S L} {σ : Nat → S} (h : g.toSys.Run σ) (i : Nat) : σ i ∈ g.nodes := by
  simp only [Graph.nodes, mem_dedup, List.mem_append, List.mem_map]
  induction i with
  | zero => exact Or.inl (Or.inl h.1)
  | succ i ih =>
    rcases h.2 i with he | ⟨e, he, _, hd⟩
    · rw [he]; exact ih
    · exact Or.inr ⟨e, he, hd⟩

/-- Each step of a run is a pair of the graph.
Test: none of its own; a step of `check_holds_sound`. -/
theorem run_pair {g : Graph S L} {σ : Nat → S} (h : g.toSys.Run σ) (i : Nat) : pairAt σ i ∈ g.pairs := by
  simp only [Graph.pairs, mem_dedup, List.mem_append, List.mem_map]
  rcases h.2 i with he | ⟨e, he, hs, hd⟩
  · refine Or.inr ⟨σ i, run_node h i, ?_⟩
    simp [pairAt, he]
  · exact Or.inl ⟨e, he, by simp [pairAt, hs, hd]⟩

/-- What a violation of a goal needs. It starts a path in `starts`, its steps after that
satisfy `pathOk`, its cycle steps satisfy `cycOk`, and its cycle meets each `buchi` test. -/
structure Query (S : Type) where
  starts : List S
  pathOk : S → S → Bool
  cycOk : S → S → Bool
  buchi : List (S → Bool)

def queryOf (g : Graph S L) (goal : Goal S) : Query S :=
  match goal with
  | .always p =>
    ⟨(reach g.pairs g.init).filter (fun s => !p s), fun _ _ => true, fun _ _ => true, []⟩
  | .eventually p =>
    ⟨g.init.filter (fun s => !p s), fun u v => !p u && !p v, fun _ _ => true, []⟩
  | .recurs p => ⟨g.init, fun _ _ => true, fun u _ => !p u, []⟩
  | .implies p q =>
    ⟨g.init.filter p, fun _ _ => true, fun _ _ => true, [fun s => !q s]⟩
  | .clause c =>
    match c.strength with
    | .weak =>
      ⟨g.init, fun _ _ => true, fun u v => c.enabled u && c.enabled v && !c.taken u v, []⟩
    | .strong => ⟨g.init, fun _ _ => true, fun u v => !c.taken u v, [c.enabled]⟩

def Query.pathPairs (q : Query S) (g : Graph S L) : List (S × S) :=
  g.pairs.filter fun p => q.pathOk p.1 p.2

def Query.cyclePairs (q : Query S) (g : Graph S L) : List (S × S) :=
  let R := reach (q.pathPairs g) q.starts
  (q.pathPairs g).filter fun p => decide (p.1 ∈ R) && q.cycOk p.1 p.2

/-- A violation in terms of positions of the behavior. -/
structure Violates (g : Graph S L) (q : Query S) (σ : Nat → S) (M : Nat) : Prop where
  j : ∃ j, j ≤ M ∧ σ j ∈ q.starts ∧ ∀ i, j ≤ i → q.pathOk (σ i) (σ (i + 1)) = true
  cyc : ∀ i, M ≤ i → q.cycOk (σ i) (σ (i + 1)) = true
  buchi : ∀ b ∈ q.buchi, Inf (fun i => b (σ i) = true)

/-- The tail steps of a violating behavior are cycle pairs of the query.
Test: none of its own; a step of `check_holds_sound`. -/
theorem Tail.sub_cyclePairs {g : Graph S L} {q : Query S} {σ : Nat → S} {M : Nat} {C : List (S × S)}
    (t : Tail σ M C) (hr : g.toSys.Run σ) (hv : Violates g q σ M) : ∀ p ∈ C, p ∈ q.cyclePairs g := by
  intro p hp
  obtain ⟨j, hjM, hjs, hjp⟩ := hv.j
  obtain ⟨i, hi, he⟩ := t.recurs p hp M
  have hpair : ∀ k, j ≤ k → pairAt σ k ∈ q.pathPairs g := fun k hk =>
    List.mem_filter.mpr ⟨run_pair hr k, hjp k hk⟩
  have hreach : ∀ d, PairPath (q.pathPairs g) (σ j) (σ (j + d)) := by
    intro d
    induction d with
    | zero => exact PairPath.refl
    | succ d ih => exact PairPath.step ih (hpair (j + d) (by omega))
  have hi2 : σ i ∈ reach (q.pathPairs g) q.starts := by
    have := mem_reach (fun p h => h) hjs (hreach (i - j))
    have e : j + (i - j) = i := by omega
    rwa [e] at this
  subst he
  simp only [Query.cyclePairs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hpair i (by omega), hi2, hv.cyc i hi⟩

/-- A behavior that violates a goal gives a violation of the query, from some position.
Test: none of its own; a step of `check_holds_sound`. -/
theorem violates_of_not_holds {g : Graph S L} {σ : Nat → S} (hr : g.toSys.Run σ) (goal : Goal S)
    (hn : ¬ goal.Holds σ) : ∃ M0, Violates g (queryOf g goal) σ M0 := by
  have allPairs : ∀ k, pairAt σ k ∈ g.pairs := run_pair hr
  have allReach : ∀ d, σ d ∈ reach g.pairs g.init := by
    intro d
    have hreach : ∀ d, PairPath g.pairs (σ 0) (σ d) := by
      intro d
      induction d with
      | zero => exact PairPath.refl
      | succ d ih => exact PairPath.step ih (allPairs d)
    exact mem_reach (fun p h => h) hr.1 (hreach d)
  cases goal with
  | always p =>
    simp only [Goal.Holds, Classical.not_forall] at hn
    obtain ⟨j, hj⟩ := hn
    refine ⟨j, ⟨j, Nat.le_refl j, ?_, fun _ _ => rfl⟩, fun _ _ => rfl, by simp [queryOf]⟩
    simp only [queryOf, List.mem_filter]
    exact ⟨allReach j, by simpa using hj⟩
  | eventually p =>
    simp only [Goal.Holds, not_exists] at hn
    have hf : ∀ i, p (σ i) = false := fun i => by simpa using hn i
    refine ⟨0, ⟨0, Nat.le_refl 0, ?_, fun i _ => by simp [queryOf, hf]⟩, fun _ _ => rfl,
      by simp [queryOf]⟩
    simp only [queryOf, List.mem_filter]
    exact ⟨hr.1, by simp [hf]⟩
  | recurs p =>
    simp only [Goal.Holds, Inf, Classical.not_forall, not_exists, not_and] at hn
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, ⟨0, Nat.zero_le _, hr.1, fun _ _ => rfl⟩, fun i hi => ?_, by simp [queryOf]⟩
    simpa [queryOf] using hn i hi
  | implies p q =>
    simp only [Goal.Holds, Classical.not_imp] at hn
    obtain ⟨hp, hq⟩ := hn
    refine ⟨0, ⟨0, Nat.le_refl 0, ?_, fun _ _ => rfl⟩, fun _ _ => rfl, ?_⟩
    · simp only [queryOf, List.mem_filter]
      exact ⟨hr.1, hp⟩
    · intro b hb n
      simp only [queryOf, List.mem_singleton] at hb
      subst hb
      simp only [Ev, not_exists, Classical.not_forall] at hq
      obtain ⟨i, hi, hqi⟩ := hq n
      exact ⟨i, hi, by simpa using hqi⟩
  | clause c =>
    simp only [Goal.Holds, Clause.Holds, WF, SF] at hn
    cases hs : c.strength with
    | weak =>
      rw [hs] at hn
      simp only [Classical.not_imp] at hn
      obtain ⟨⟨n1, hen⟩, ht⟩ := hn
      simp only [Inf, Classical.not_forall, not_exists, not_and] at ht
      obtain ⟨n2, ht⟩ := ht
      refine ⟨max n1 n2, ⟨0, Nat.zero_le _, ?_, ?_⟩, ?_, ?_⟩
      · simp only [queryOf, hs]; exact hr.1
      · intro i _; simp only [queryOf, hs]
      · intro i hi
        simp only [queryOf, hs, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨hen i (by omega), hen (i + 1) (by omega)⟩, ?_⟩
        simpa using ht i (by omega)
      · simp [queryOf, hs]
    | strong =>
      rw [hs] at hn
      simp only [Classical.not_imp] at hn
      obtain ⟨hen, ht⟩ := hn
      simp only [Inf, Classical.not_forall, not_exists, not_and] at ht
      obtain ⟨n2, ht⟩ := ht
      refine ⟨n2, ⟨0, Nat.zero_le _, ?_, ?_⟩, ?_, ?_⟩
      · simp only [queryOf, hs]; exact hr.1
      · intro i _; simp only [queryOf, hs]
      · intro i hi
        simp only [queryOf, hs, Bool.not_eq_true']
        simpa using ht i hi
      · intro b hb
        simp only [queryOf, hs, List.mem_singleton] at hb
        subst hb
        exact hen

/-! ## The witness -/

/-- Breadth first: a path from one of `froms` to `target`, through `K`. -/
def pathIn (K : List (S × S)) (froms : List S) (target : S) : Option (List S) :=
  let rec
    /-- The search of `pathIn`, with a bound on its steps. -/
    go : Nat → List (List S) → List S → Option (List S)
    | 0, _, _ => none
    | _ + 1, [], _ => none
    | n + 1, path :: rest, seen =>
      match path with
      | [] => go n rest seen
      | s :: _ =>
        if s = target then some path.reverse
        else
          let next := (K.filter fun p => decide (p.1 = s) && decide (p.2 ∉ seen)).map Prod.snd
          let next := dedup next
          go n (rest ++ next.map (· :: path)) (seen ++ next)
  go (K.length * K.length + froms.length + 2) (froms.map ([·])) froms

/-- A closed walk from `r` over all pairs of `K`, without the last `r`. -/
def coverWalk (K : List (S × S)) (r : S) : Option (List S) :=
  let rec
    /-- The walk of `coverWalk` over the pairs that are left. -/
    visit : List (S × S) → S → List S → Option (S × List S)
    | [], cur, acc => some (cur, acc)
    | p :: ps, cur, acc =>
      match pathIn K [cur] p.1 with
      | none => none
      | some toSrc => visit ps p.2 (acc ++ toSrc)
  match visit K r [] with
  | none => none
  | some (cur, acc) => (pathIn K [cur] r).map fun back => (acc ++ back).dropLast

/-- Builds a lasso from an accepted set of steps. The prefix goes from an initial state to
a start of the query, and from there to the first state of the cycle. -/
def witness (g : Graph S L) (q : Query S) (K : List (S × S)) : Option (Lasso S) := do
  let r ← K.head?.map Prod.fst
  let toR ← pathIn (q.pathPairs g) q.starts r
  let start ← toR.head?
  let toStart ← pathIn g.pairs g.init start
  let cyc ← coverWalk K r
  pure ⟨(toStart ++ toR.drop 1).dropLast, cyc⟩

inductive Verdict (S : Type) where
  | holds
  | counterexample (l : Lasso S)
  /-- The witness builder failed. This is a fault of this file, not a verdict. -/
  | internal
  deriving Repr, DecidableEq

def lassoOk (g : Graph S L) (cs : List (Clause S)) (goal : Goal S) (l : Lasso S) : Bool :=
  !l.cyc.isEmpty && lassoRun g l && cs.all (fun c => lassoClause c l) && !lassoGoal goal l

/-- The verdict for `goal` on the runs of `g` that satisfy all clauses in `cs`. -/
def check (g : Graph S L) (cs : List (Clause S)) (goal : Goal S) : Verdict S :=
  let q := queryOf g goal
  match search cs q.buchi (cs.length + 1) (q.cyclePairs g) with
  | none => .holds
  | some K =>
    match witness g q K with
    | none => .internal
    | some l => if lassoOk g cs goal l then .counterexample l else .internal

/-! ## What the checker is proved to do -/

/-- `holds` is sound for all infinite behaviors, not only for lassos: the temporal job of
the core holds on the graph, with the clauses as its fairness.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem check_holds_sound (g : Graph S L) (cs : List (Clause S)) (goal : Goal S)
    (h : check g cs goal = .holds) :
    TemporalJob g.toSys (fun σ => ∀ c ∈ cs, c.Holds σ) goal.Holds := by
  intro σ hr hfair
  apply Classical.byContradiction
  intro hn
  obtain ⟨M0, hv⟩ := violates_of_not_holds hr goal hn
  obtain ⟨M1, C, t1⟩ := tail_exists σ g.pairs (run_pair hr)
  have t : Tail σ (max M0 M1) C := t1.mono (by omega)
  have hv' : Violates g (queryOf g goal) σ (max M0 M1) := by
    obtain ⟨j, hj, hs, hp⟩ := hv.j
    exact ⟨⟨j, by omega, hs, hp⟩, fun i hi => hv.cyc i (by omega), hv.buchi⟩
  have hb : ∀ b ∈ (queryOf g goal).buchi, ∃ p ∈ C, b p.1 = true := by
    intro b hbm
    obtain ⟨i, hi, hbi⟩ := hv.buchi b hbm (max M0 M1)
    exact ⟨_, t.stays i hi, hbi⟩
  have hs := search_complete cs (queryOf g goal).buchi t hfair hb (cs.length + 1)
    ((queryOf g goal).cyclePairs g) (t.sub_cyclePairs hr hv')
  unfold check at h
  simp only at h
  cases hsearch : search cs (queryOf g goal).buchi (cs.length + 1) ((queryOf g goal).cyclePairs g) with
  | none => rw [hsearch] at hs; cases hs
  | some K =>
    rw [hsearch] at h
    simp only at h
    cases hw : witness g (queryOf g goal) K with
    | none => rw [hw] at h; cases h
    | some l =>
      rw [hw] at h
      simp only at h
      split at h <;> cases h

/-- `counterexample l` gives a true fair run that violates the goal.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem check_counterexample_sound (g : Graph S L) (cs : List (Clause S)) (goal : Goal S) (l : Lasso S)
    (h : check g cs goal = .counterexample l) :
    l.cyc ≠ [] ∧ g.toSys.Run l.at ∧ (∀ c ∈ cs, c.Holds l.at) ∧ ¬ goal.Holds l.at := by
  have ok : lassoOk g cs goal l = true := by
    unfold check at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hk
          cases h
          exact hk
        · cases h
  simp only [lassoOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at ok
  obtain ⟨⟨⟨hc, hrun⟩, hcl⟩, hg⟩ := ok
  refine ⟨hc, (lasso_run_iff g l hc).mpr hrun, fun c hm => (lasso_clause_iff c l hc).mpr (hcl c hm), ?_⟩
  intro hh
  rw [(lasso_goal_iff goal l hc).mp hh] at hg
  cases hg

/-- The checker agrees with the definition on lassos, for the results `holds` and
`counterexample`. It does not cover the result `internal`.
Test: the table tests/fixtures/fair_matrix/lean_verdicts.txt, read by `the_lean_reference_gives_the_hand_verdict_on_the_listed_models` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem check_agrees_on_lassos (g : Graph S L) (cs : List (Clause S)) (goal : Goal S) :
    (check g cs goal = .holds →
      ∀ l : Lasso S, l.cyc ≠ [] → lassoRun g l = true → cs.all (fun c => lassoClause c l) = true →
        lassoGoal goal l = true) ∧
    (∀ l, check g cs goal = .counterexample l →
      lassoRun g l = true ∧ cs.all (fun c => lassoClause c l) = true ∧ lassoGoal goal l = false) := by
  constructor
  · intro h l hc hrun hcl
    have hcl' := List.all_eq_true.mp hcl
    exact (lasso_goal_iff goal l hc).mp
      (check_holds_sound g cs goal h l.at ((lasso_run_iff g l hc).mpr hrun)
        (fun c hm => (lasso_clause_iff c l hc).mpr (hcl' c hm)))
  · intro l h
    obtain ⟨hc, hrun, hcl, hg⟩ := check_counterexample_sound g cs goal l h
    refine ⟨(lasso_run_iff g l hc).mp hrun, ?_, ?_⟩
    · exact List.all_eq_true.mpr fun c hm => (lasso_clause_iff c l hc).mp (hcl c hm)
    · rw [Bool.eq_false_iff]
      intro hh
      exact hg ((lasso_goal_iff goal l hc).mpr hh)

end Search

/-! ## One result of the checker, checked by the kernel

The other cases run through the Lean interpreter, in `Cases.lean`. This one is reduced by the
kernel. The states are 0, 1, 2 and 3: bit 0 is `g`, and bit 1 is `v`. The edges are `flip`,
which flips `g`, and `t`, which sets `v` when `g` is true. This is `fault5-outer-guard-plain`. -/

def gatedGraph : Graph Nat String where
  init := [0]
  edges :=
    [⟨0, "flip", 1⟩, ⟨1, "flip", 0⟩, ⟨2, "flip", 3⟩, ⟨3, "flip", 2⟩, ⟨1, "t", 3⟩]

def gatedChanged (s t : Nat) : Bool := decide (s ≠ t)

def gatedClauses (strength : Strength) : List (Clause Nat) :=
  [clauseOf gatedGraph strength "t" gatedChanged, clauseOf gatedGraph .weak "flip" gatedChanged]

def reachedV : Goal Nat := .eventually fun s => decide (2 ≤ s)

/-- Strong fairness on `t`: each fair run sets `v`.
Test: fixture tests/fixtures/fair_matrix/outer_guard_plain, `engines_give_the_defined_result_on_each_known_fairness_fault` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem gated_strong_holds :
    TemporalJob gatedGraph.toSys (fun σ => ∀ c ∈ gatedClauses .strong, c.Holds σ)
      reachedV.Holds :=
  check_holds_sound gatedGraph (gatedClauses .strong) reachedV (by decide)

/-- Weak fairness on `t`: a fair run only flips `g`, and never sets `v`.
Test: fixture tests/fixtures/fair_matrix/outer_guard_plain, `engines_give_the_defined_result_on_each_known_fairness_fault` in tests/it/modules/fair_matrix/tool_tlc.rs. -/
theorem gated_weak_fails :
    ∃ σ, gatedGraph.toSys.Run σ ∧ (∀ c ∈ gatedClauses .weak, c.Holds σ) ∧ ¬ reachedV.Holds σ :=
  let h := check_counterexample_sound gatedGraph (gatedClauses .weak) reachedV
    ⟨[], [0, 1, 0, 1, 1, 0]⟩ (by decide)
  ⟨_, h.2.1, h.2.2.1, h.2.2.2⟩

end Talia.Fairness
