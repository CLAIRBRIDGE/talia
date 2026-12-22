import Talia.View.Soundness

/-!
# View safety: no condition can be dropped, except R6

For each of R1, R2 (two parts), R3, R4, R5, R7 and R8: a small model that meets every
other condition, breaks that one, and gives a different verdict with the view than
without it, on a complete search (`Graph.Search`) with one kept node per key. By
`not_safe_of_invariant` or `not_safe_of_temporal` the view is then NOT safe.

The models have two variables `x` and `y`. The view is `x` (except for R1), so `y` is
hidden. Each model is written in Talia.

R6: `Soundness.rule_safe_liveness` has no R6 hypothesis, so no such model exists for R6.
`r6_breaks_and_safe` is a model that breaks R6, meets the others, and is safe.

The models of this file have no action test and no step invariant. R7 for a step
invariant and for an action constraint that names an action: `StepChecks.lean`.
-/

set_option linter.unusedSectionVars false

namespace Talia.View.Examples

open Talia.View

inductive Var2 where
  | x
  | y
  deriving DecidableEq

def st (a b : Nat) : Var2 → Nat
  | .x => a
  | .y => b

def onlyX : Var2 → Prop := fun v => v = .x
def onlyY : Var2 → Prop := fun v => v = .y
def noVars : Var2 → Prop := fun _ => False
def vx {Val : Type} : (Var2 → Val) → Val := fun s => s .x

/-- Agreement on a shown part with x gives the same x.
Test: none of its own; a step of `the models of this file`. -/
theorem agreeX {Val : Type} {s t : Var2 → Val} {cv : Var2 → Prop} (h : Agree (Shown onlyX cv) s t) :
    s .x = t .x :=
  h .x (Or.inl rfl)

/-- Agreement on a shown part with y gives the same y.
Test: none of its own; a step of `the models of this file`. -/
theorem agreeY {s t : Var2 → Nat} (h : Agree (Shown onlyX onlyY) s t) : s .y = t .y :=
  h .y (Or.inr rfl)

/-- Two states with the same x agree on the shown part {x}.
Test: none of its own; a step of `the models of this file`. -/
theorem agree_of_x {Val : Type} {s t : Var2 → Val} (h : s .x = t .x) :
    Agree (Shown onlyX noVars) s t := by
  intro v hv
  rcases hv with rfl | h'
  · exact h
  · exact h'.elim

/-- With the shown part {x}, the hidden variable is y.
Test: none of its own; a step of `the models of this file`. -/
theorem hidden_y {v : Var2} (h : ¬ Shown onlyX noVars v) : v = .y := by
  cases v
  · exact absurd (Or.inl rfl) h
  · rfl

/-- The view `x` has the same value on `s` and `t` exactly when they agree on `x`.
Test: none of its own; a step of `the models of this file`. -/
theorem vx_r1 {Val : Type} : R1 (vx (Val := Val)) onlyX := by
  intro s t h v hv
  rw [hv]
  exact h

/-- R3 for a model with no action test and no step invariant.
Test: none of its own; a step of `the models of this file`. -/
theorem r3_of {Val L E O P F : Type} {M : Model Var2 Val L E O P F Empty Empty}
    {sh : Var2 → Prop} (hp : ∀ s t, Agree sh s t → M.prop s = M.prop t)
    (hs : ∀ s t l s' t' τ, Agree sh s t → Agree sh s' t' →
      M.stepProp s l s' τ = M.stepProp t l t' τ) : R3 M sh :=
  ⟨hp, hs, fun _ _ _ _ _ _ _ _ => funext fun j => j.elim, fun a => a.elim, fun a => a.elim⟩

/-- Two models give different verdicts for invariant `I`: the model reaches a node that
breaks it, and every kept node of the search meets it. Then the view is not safe.
Test: `view_rule_proves_no_unsafe_model_safe_and_witnesses_are_real` in tests/it/native/view_safety.rs. -/
theorem not_safe {Val L E O P F A S : Type} {M : Model Var2 Val L E O P F A S}
    {V : (Var2 → Val) → Nat} {K : List (Node Var2 Val)} (hK : M.graph.Search (key V) K)
    (I : SafeNodeObs O L E → Prop) (hbad : M.safetyGraph.Reachable (fun o => ¬ I o))
    (hkeep : (M.safetyGraph.keep (key V) K).Invariant I) : ¬ M.safetyGraph.SafeKey (key V) :=
  M.not_safe_of_invariant hK fun hiff =>
    let ⟨n, hn, hb⟩ := hbad
    hb ((hiff.mpr hkeep) n hn)

/-- Two nodes that are not stopped and have one view value have one key.
Test: none of its own; a step of `the models of this file`. -/
theorem key_eq {V : (Var2 → Nat) → Nat} {s t : Var2 → Nat} {b : Bool} (hb : b = false)
    (h : V s = V t) : key V (s, false) = key V (t, b) := by
  subst hb
  exact congrArg Sum.inl h

/-- An enabled step with no error gives an edge of the graph to its successor.
Test: none of its own; a step of `the models of this file`. -/
theorem edge_to {Val L E O P F A S : Type} {M : Model Var2 Val L E O P F A S} {s t : Var2 → Val} {l : L}
    {b : Bool} (hen : M.enabled s l) (herr : M.err s l = none) (ht : M.succ s l = t)
    (hb : M.stopAfter s l = b) : ∃ e, M.graph.step (s, false) e (t, b) := by
  subst ht
  subst hb
  exact ⟨_, M.edge_step hen herr⟩

/-! ## R1: the view computes a value

```
state x: Int = 0
action inc { require x < 2; x = x + 1 }
invariant x_not_2 { x != 2 }
view v = x % 2
```
The search keeps x = 0 and x = 1; x = 2 has the view value of x = 0 and is dropped. -/

def m1 : Model Var2 Nat Unit Unit Bool Unit Empty Empty Empty where
  init s := s = st 0 0
  enabled s _ := s .x < 2
  err _ _ := none
  write s _ v := match v with
    | .x => some (s .x + 1)
    | .y => none
  prop s := decide (s .x ≠ 2)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

def v1 : (Var2 → Nat) → Nat := fun s => s .x % 2

def k1 : List (Node Var2 Nat) := [(st 0 0, false), (st 1 0, false)]

/-- The kept nodes x = 0 and x = 1 are a complete search of m1 with the view x % 2.
Test: none of its own; a step of `r1_needed`. -/
theorem m1_search : m1.graph.Search (key v1) k1 where
  gen i h := match i, h with
    | 0, _ => .inl ⟨rfl, rfl⟩
    | 1, _ => .inr ⟨0, by decide, by decide,
        edge_to (l := ()) (by show (0 : Nat) < 2; decide) rfl (by funext v; cases v <;> rfl) rfl⟩
    | n + 2, h => by
      exfalso
      simp only [k1, List.length_cons, List.length_nil] at h <;> omega
  unique a ha b hb hk := by
    simp only [k1, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | cases hk
  init_closed := by
    intro ⟨s, b⟩ ⟨hs, hb⟩
    change s = st 0 0 at hs
    change b = false at hb
    subst hs
    subst hb
    exact ⟨_, by simp [k1], rfl⟩
  step_closed := by
    intro g hg e t he
    simp only [k1, List.mem_cons, List.mem_nil_iff, or_false] at hg
    have he : m1.Edge _ _ _ := he
    rcases hg with rfl | rfl <;> rcases he with ⟨_, rfl⟩ | ⟨l, _, _, _, rfl, _⟩
    · exact ⟨_, by simp [k1], rfl⟩
    · exact ⟨(st 1 0, false), by simp [k1], key_eq rfl (by simp [v1, Model.succ, m1, st])⟩
    · exact ⟨_, by simp [k1], rfl⟩
    · exact ⟨(st 0 0, false), by simp [k1], key_eq rfl (by simp [v1, Model.succ, m1, st])⟩

/-- m1 reaches x = 2.
Test: none of its own; a step of `r1_needed`. -/
theorem m1_bad : m1.safetyGraph.Reachable (fun o => ¬ o.prop = true) := by
  obtain ⟨_, h1⟩ := edge_to (M := m1) (s := st 0 0) (t := st 1 0) (l := ()) (b := false)
    (by show (0 : Nat) < 2; decide) rfl (by funext v; cases v <;> rfl) rfl
  obtain ⟨_, h2⟩ := edge_to (M := m1) (s := st 1 0) (t := st 2 0) (l := ()) (b := false)
    (by show (1 : Nat) < 2; decide) rfl (by funext v; cases v <;> rfl) rfl
  exact ⟨(st 2 0, false), Graph.reach_map.mpr (.step (.step (.init (n := (st 0 0, false)) ⟨rfl, rfl⟩) h1) h2),
    by show ¬ decide ((2 : Nat) ≠ 2) = true; decide⟩

/-- Each kept node of m1 meets x != 2.
Test: none of its own; a step of `r1_needed`. -/
theorem m1_keep : (m1.safetyGraph.keep (key v1) k1).Invariant (fun o => o.prop = true) := by
  intro n hn
  have h := Graph.keep_reach_mem hn
  simp only [k1, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl <;> rfl

/-- R1 is needed: `m1` meets R2 to R8 and breaks R1, and the view `x % 2` is not safe.
Test: `view_rule_proves_no_unsafe_model_safe_and_witnesses_are_real` in tests/it/native/view_safety.rs (tests/self/view/merge_count.tal, the view x % 2). -/
theorem r1_needed :
    R2 m1 noVars ∧ R3 m1 (Shown onlyX noVars) ∧ R4 m1 (Shown onlyX noVars) ∧
    R5 m1 (Shown onlyX noVars) ∧ R6 m1 (Shown onlyX noVars) ∧ R7 m1 (Shown onlyX noVars) ∧
    R8 m1 (Shown onlyX noVars) ∧ ¬ R1 v1 onlyX ∧
    m1.graph.Search (key v1) k1 ∧ m1.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (m1.safetyGraph.keep (key v1) k1).Invariant (fun o => o.prop = true) ∧
    ¬ m1.safetyGraph.SafeKey (key v1) := by
  refine ⟨⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩, r3_of ?_ fun _ _ _ _ _ _ _ _ => rfl,
    ?_, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, ?_, fun _ _ _ => trivial, ?_,
    m1_search, m1_bad, m1_keep, not_safe m1_search _ m1_bad m1_keep⟩
  · intro s t h
    show decide (s .x ≠ 2) = decide (t .x ≠ 2)
    rw [agreeX h]
  · intro s t l h
    have hx := agreeX h
    refine ⟨?_, fun _ => ⟨rfl, fun v => ?_⟩⟩
    · show s .x < 2 ↔ t .x < 2
      rw [hx]
    · cases v
      · show some (s .x + 1) = some (t .x + 1)
        rw [hx]
      · rfl
  · intro s l v hv _
    rw [hidden_y hv]
    rfl
  · intro h
    have := h (st 0 0) (st 2 0) (by decide) .x rfl
    exact absurd this (by decide)

/-! ## R7: an action writes a hidden variable, in a spec with a liveness check

```
state x: Int = 0
state y: Int = 0
action set { y = 1 }
temporal settles { eventually { always { [x' != x] } } }   // TLA+: <>[][x' # x]_<<x, y>>
view v = x
```
In the model, `set` changes the state once (y from 0 to 1) and then is a stutter. Under
the view, the search keeps (0, 0) only; its edge by `set` goes back to (0, 0) and carries
the observation of the step (0, 0) -> (0, 1), a change. So the loop on that edge changes
the state at every step, which breaks `settles`. -/

def m7 : Model Var2 Nat Unit Unit Unit Bool Empty Empty Empty where
  init s := s = st 0 0
  enabled _ _ := True
  err _ _ := none
  write _ _ v := match v with
    | .x => none
    | .y => some 1
  prop _ := ()
  stepProp s _ t _ := decide (t .x ≠ s .x)
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

def k7 : List (Node Var2 Nat) := [(st 0 0, false)]

/-- `<>[][x' # x]_vars`: from some step on, every step is a stutter or changes x. -/
def settles (tr : Nat → NodeObs Unit Unit Unit Empty × EdgeObs Var2 Unit Bool Empty Empty) : Prop :=
  ∃ N, ∀ n, N ≤ n → (tr n).2.stepProp = some true ∨ ¬ ∃ v, (tr n).2.changed v

/-- The kept node (0, 0) is a complete search of m7 with the view x.
Test: none of its own; a step of `r7_needed`. -/
theorem m7_search : m7.graph.Search (key vx) k7 where
  gen i h := match i, h with
    | 0, _ => .inl ⟨rfl, rfl⟩
    | n + 1, h => by
      exfalso
      simp only [k7, List.length_cons, List.length_nil] at h <;> omega
  unique a ha b hb _ := by
    simp only [k7, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rw [ha, hb]
  init_closed := by
    intro ⟨s, b⟩ ⟨hs, hb⟩
    change s = st 0 0 at hs
    change b = false at hb
    subst hs
    subst hb
    exact ⟨_, by simp [k7], rfl⟩
  step_closed := by
    intro g hg e t he
    simp only [k7, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg
    have he : m7.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, _, _, rfl, _⟩
    · exact ⟨_, by simp [k7], rfl⟩
    · exact ⟨(st 0 0, false), by simp [k7], key_eq rfl (by simp [vx, Model.succ, m7, st])⟩

/-- Every behavior of m7 meets `settles`.
Test: none of its own; a step of `r7_needed`. -/
theorem m7_model : m7.graph.Temporal settles := by
  intro p
  have step_cases : ∀ i, (p.label i = stutterObs ∧ p.node (i + 1) = p.node i) ∨
      ∃ l, p.node (i + 1) = (m7.succ (p.node i).1 l, m7.stopAfter (p.node i).1 l) ∧
        p.label i = m7.stepObs (p.node i).1 l := by
    intro i
    have h : m7.Edge _ _ _ := p.step i
    rcases h with h | ⟨l, _, _, _, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨l, h2, h3⟩
  have keep1 : ∀ i, (p.node i).1 .y = 1 → (p.node (i + 1)).1 .y = 1 := by
    intro i hi
    rcases step_cases i with ⟨_, h⟩ | ⟨l, h, _⟩
    · rw [h]
      exact hi
    · rw [h]
      rfl
  have nochange : ∀ i, (p.node i).1 .y = 1 → ¬ ∃ v, (p.label i).changed v := by
    intro i hi ⟨v, hv⟩
    rcases step_cases i with ⟨h, _⟩ | ⟨l, _, h⟩
    · rw [h] at hv
      exact hv
    · rw [h] at hv
      apply hv
      cases v
      · rfl
      · show (p.node i).1 .y = 1
        exact hi
  rcases Classical.em (∃ k, (p.node k).1 .y = 1) with ⟨k, hk⟩ | hno
  · have from_k : ∀ d, (p.node (k + d)).1 .y = 1 := by
      intro d
      induction d with
      | zero => exact hk
      | succ d ih => exact keep1 (k + d) ih
    refine ⟨k, fun n hn => .inr ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact nochange (k + d) (from_k d)
  · refine ⟨0, fun n _ => .inr ?_⟩
    intro ⟨v, hv⟩
    rcases step_cases n with ⟨h, _⟩ | ⟨l, h2, _⟩
    · have hv : (p.label n).changed v := hv
      rw [h] at hv
      exact hv
    · exact hno ⟨n + 1, by rw [h2]; rfl⟩

/-- The behavior of the search that loops on the edge of `set`. -/
def m7_loop : (m7.graph.keep (key vx) k7).Path where
  node _ := (st 0 0, false)
  label _ := m7.stepObs (st 0 0) ()
  start := ⟨by simp [k7], (st 0 0, false), ⟨rfl, rfl⟩, rfl⟩
  step _ := ⟨by simp [k7], _, m7.edge_step trivial rfl, by simp [k7], rfl⟩

/-- The search graph of m7 has a behavior that breaks `settles`.
Test: none of its own; a step of `r7_needed`. -/
theorem m7_keep : ¬ (m7.graph.keep (key vx) k7).Temporal settles := by
  intro h
  obtain ⟨N, hN⟩ := h m7_loop
  rcases hN N (Nat.le_refl N) with h | h
  · exact absurd h (by show ¬ (some false = some true); decide)
  · exact h ⟨.y, by show (0 : Nat) ≠ 1; decide⟩

/-- R7 is needed: `m7` meets R1 to R6 and R8 and breaks R7, and the temporal verdict
differs; so the view is not safe.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/instance_write_liveness.tal and fair_on_written.tal. -/
theorem r7_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R2 m7 noVars ∧ R3 m7 (Shown onlyX noVars) ∧ R4 m7 (Shown onlyX noVars) ∧
    R5 m7 (Shown onlyX noVars) ∧ R6 m7 (Shown onlyX noVars) ∧ R8 m7 (Shown onlyX noVars) ∧
    ¬ R7 m7 (Shown onlyX noVars) ∧ m7.graph.Search (key vx) k7 ∧
    m7.graph.Temporal settles ∧ ¬ (m7.graph.keep (key vx) k7).Temporal settles ∧
    ¬ m7.graph.SafeKey (key vx) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    r3_of (fun _ _ _ => rfl) ?_, fun _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ => trivial, ?_,
    m7_search, m7_model, m7_keep,
    m7.not_safe_of_temporal m7_search fun hiff => m7_keep (hiff.mp m7_model)⟩
  · intro s t _ s' t' _ h h'
    show decide (s' .x ≠ s .x) = decide (t' .x ≠ t .x)
    rw [agreeX h, agreeX h']
  · intro h
    have := h (st 0 0) () .y (by intro h; rcases h with h | h <;> cases h) trivial
    exact absurd this (by decide)

/-! ## Shared parts of the next models -/

/-- One kept node. -/
def k0 : List (Node Var2 Nat) := [(st 0 0, false)]

/-- Each kept node of k0 is an initial node.
Test: none of its own; a step of `the models with the kept node (0, 0)`. -/
theorem k0_gen {L E O P F A S : Type} {M : Model Var2 Nat L E O P F A S} (hi : M.init (st 0 0))
    (hc : M.cons (st 0 0) = true) : ∀ i (h : i < k0.length), M.graph.init k0[i] ∨
      ∃ j, ∃ hj : j < k0.length, j < i ∧ ∃ e, M.graph.step k0[j] e k0[i] := by
  intro i h
  match i, h with
  | 0, _ => exact .inl ⟨hi, by show false = !M.cons (st 0 0); rw [hc]; rfl⟩
  | n + 1, h =>
    exfalso
    simp only [k0, List.length_cons, List.length_nil] at h <;> omega

/-- k0 has one node per key.
Test: none of its own; a step of `the models with the kept node (0, 0)`. -/
theorem k0_unique {V : (Var2 → Nat) → Nat} :
    ∀ a ∈ k0, ∀ b ∈ k0, key V a = key V b → a = b := by
  intro a ha b hb _
  simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
  rw [ha, hb]

/-- (0, 0) and (0, 1) agree on the shown part {x}.
Test: none of its own; a step of `the models with the kept node (0, 0)`. -/
theorem agree00_01 : Agree (Shown onlyX noVars) (st 0 0) (st 0 1) := agree_of_x rfl

/-- Two initial states `(0, 0)` and `(0, 1)`, both with view value 0.
Test: none of its own; a step of `the models with the kept node (0, 0)`. -/
theorem k0_init_closed {L E O P F A S : Type} {M : Model Var2 Nat L E O P F A S}
    (hi : ∀ s, M.init s → s = st 0 0 ∨ s = st 0 1) (hc : ∀ s, M.cons s = true) :
    ∀ n, M.graph.init n → ∃ g ∈ k0, key vx g = key vx n := by
  intro ⟨s, b⟩ ⟨hs, hb⟩
  have hb : b = false := by
    have h' : b = !M.cons s := hb
    rw [h', hc]
    rfl
  subst hb
  rcases hi s hs with rfl | rfl
  · exact ⟨_, by simp [k0], rfl⟩
  · exact ⟨(st 0 0, false), by simp [k0], rfl⟩

/-! ## R2, first part: a hidden variable counted as constant is written

```
state x: Int = 0
state y: Int = 0
action set { y = 1 }
invariant y_not_1 { y != 1 }
view v = x
```
The rule would count y as shown, so `y_not_1` would read only shown state. But `set`
writes y, and (0, 1) has the view value of (0, 0). -/

def m2a : Model Var2 Nat Unit Unit Bool Unit Empty Empty Empty where
  init s := s = st 0 0
  enabled _ _ := True
  err _ _ := none
  write _ _ v := match v with
    | .x => none
    | .y => some 1
  prop s := decide (s .y ≠ 1)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- k0 is a complete search of m2a with the view x.
Test: none of its own; a step of `r2_write_needed`. -/
theorem m2a_search : m2a.graph.Search (key vx) k0 where
  gen := k0_gen rfl rfl
  unique := k0_unique
  init_closed := k0_init_closed (fun _ h => .inl h) fun _ => rfl
  step_closed := by
    intro g hg e t he
    simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg
    have he : m2a.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, _, _, rfl, _⟩
    · exact ⟨_, by simp [k0], rfl⟩
    · exact ⟨(st 0 0, false), by simp [k0], key_eq rfl (by simp [vx, Model.succ, m2a, st])⟩

/-- m2a reaches y = 1.
Test: none of its own; a step of `r2_write_needed`. -/
theorem m2a_bad : m2a.safetyGraph.Reachable (fun o => ¬ o.prop = true) := by
  obtain ⟨_, h1⟩ := edge_to (M := m2a) (s := st 0 0) (t := st 0 1) (l := ()) (b := false)
    trivial rfl (by funext v; cases v <;> rfl) rfl
  exact ⟨(st 0 1, false), Graph.reach_map.mpr (.step (.init (n := (st 0 0, false)) ⟨rfl, rfl⟩) h1),
    by show ¬ decide ((1 : Nat) ≠ 1) = true; decide⟩

/-- When (0, 0) meets the property, every kept node of k0 meets it.
Test: none of its own; a step of `the models with the kept node (0, 0)`. -/
theorem keep_k0 {L E F A S : Type} {M : Model Var2 Nat L E Bool Unit F A S}
    (hp : M.prop (st 0 0) = true) :
    (M.safetyGraph.keep (key vx) k0).Invariant (fun o => o.prop = true) := by
  intro n hn
  have h := Graph.keep_reach_mem hn
  simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at h
  subst h
  exact hp

/-- R2 (no write) is needed: `m2a` meets R1, R3 to R8 and the `init` part of R2, and `set`
writes the variable that R2 counts as constant.
Test: none: no fixture writes a variable that the rule counts as constant. -/
theorem r2_write_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R3 m2a (Shown onlyX onlyY) ∧ R4 m2a (Shown onlyX onlyY) ∧
    R5 m2a (Shown onlyX onlyY) ∧ R6 m2a (Shown onlyX onlyY) ∧ R7 m2a (Shown onlyX onlyY) ∧
    R8 m2a (Shown onlyX onlyY) ∧ (∀ i j, m2a.init i → m2a.init j → Agree onlyY i j) ∧
    ¬ R2 m2a onlyY ∧ m2a.graph.Search (key vx) k0 ∧
    m2a.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (m2a.safetyGraph.keep (key vx) k0).Invariant (fun o => o.prop = true) ∧
    ¬ m2a.safetyGraph.SafeKey (key vx) := by
  refine ⟨vx_r1, r3_of ?_ fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, ?_, fun _ _ _ => trivial, ?_, ?_,
    m2a_search, m2a_bad, keep_k0 rfl, not_safe m2a_search _ m2a_bad (keep_k0 rfl)⟩
  · intro s t h
    show decide (s .y ≠ 1) = decide (t .y ≠ 1)
    rw [agreeY h]
  · intro s l v hv _
    exfalso
    cases v
    · exact hv (.inl rfl)
    · exact hv (.inr rfl)
  · intro i j hi hj
    change i = st 0 0 at hi
    change j = st 0 0 at hj
    subst hi
    subst hj
    exact fun _ _ => rfl
  · intro h
    have := h.1 (st 0 0) () .y rfl trivial
    exact absurd this (by decide)

/-! ## R2, second part, and R3: `init` chooses the hidden variable

```
state x: Int = 0
state y: Int in {0, 1}      // init chooses y
invariant y_not_1 { y != 1 }
view v = x
```
With R2 claimed for y (`constVars = y`), R3 holds and R2 does not: the two initial
states differ in y. With y hidden (`constVars` empty), R2 holds and R3 does not. -/

def m2b : Model Var2 Nat Unit Unit Bool Unit Empty Empty Empty where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled _ _ := False
  err _ _ := none
  write _ _ _ := none
  prop s := decide (s .y ≠ 1)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- k0 is a complete search of m2b with the view x.
Test: none of its own; a step of `r2_init_needed`. -/
theorem m2b_search : m2b.graph.Search (key vx) k0 where
  gen := k0_gen (.inl rfl) rfl
  unique := k0_unique
  init_closed := k0_init_closed (fun _ h => h) fun _ => rfl
  step_closed := by
    intro g hg e t he
    simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg
    have he : m2b.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, hen, _, _, _⟩
    · exact ⟨_, by simp [k0], rfl⟩
    · exact (hen : False).elim

/-- m2b reaches y = 1.
Test: none of its own; a step of `r2_init_needed`. -/
theorem m2b_bad : m2b.safetyGraph.Reachable (fun o => ¬ o.prop = true) :=
  ⟨(st 0 1, false), Graph.reach_map.mpr (.init ⟨.inr rfl, rfl⟩),
    by show ¬ decide ((1 : Nat) ≠ 1) = true; decide⟩

/-- The view x of m2b is not safe.
Test: none of its own; a step of `r2_init_needed`. -/
theorem m2b_unsafe : ¬ m2b.safetyGraph.SafeKey (key vx) :=
  not_safe m2b_search _ m2b_bad (keep_k0 rfl)

/-- R2 (`init`) is needed.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/constant_read.tal. -/
theorem r2_init_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R3 m2b (Shown onlyX onlyY) ∧ R4 m2b (Shown onlyX onlyY) ∧
    R5 m2b (Shown onlyX onlyY) ∧ R6 m2b (Shown onlyX onlyY) ∧ R7 m2b (Shown onlyX onlyY) ∧
    R8 m2b (Shown onlyX onlyY) ∧ (∀ s l v, onlyY v → m2b.enabled s l → m2b.succ s l v = s v) ∧
    ¬ R2 m2b onlyY ∧ m2b.graph.Search (key vx) k0 ∧
    m2b.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (m2b.safetyGraph.keep (key vx) k0).Invariant (fun o => o.prop = true) ∧
    ¬ m2b.safetyGraph.SafeKey (key vx) := by
  refine ⟨vx_r1, r3_of ?_ fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ _ h => (h : False).elim,
    fun _ _ _ => trivial, fun _ _ _ _ h => (h : False).elim, ?_,
    m2b_search, m2b_bad, keep_k0 rfl, m2b_unsafe⟩
  · intro s t h
    show decide (s .y ≠ 1) = decide (t .y ≠ 1)
    rw [agreeY h]
  · intro h
    have := h.2 (st 0 0) (st 0 1) (.inl rfl) (.inr rfl) .y rfl
    exact absurd this (by decide)

/-- R3 is needed: the same model with y hidden.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/derived_property.tal. -/
theorem r3_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R2 m2b noVars ∧ R4 m2b (Shown onlyX noVars) ∧
    R5 m2b (Shown onlyX noVars) ∧ R6 m2b (Shown onlyX noVars) ∧ R7 m2b (Shown onlyX noVars) ∧
    R8 m2b (Shown onlyX noVars) ∧ ¬ R3 m2b (Shown onlyX noVars) ∧
    m2b.graph.Search (key vx) k0 ∧ m2b.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (m2b.safetyGraph.keep (key vx) k0).Invariant (fun o => o.prop = true) ∧
    ¬ m2b.safetyGraph.SafeKey (key vx) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    fun _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ _ h => (h : False).elim,
    fun _ _ _ => trivial, ?_, m2b_search, m2b_bad, keep_k0 rfl, m2b_unsafe⟩
  intro h
  have := h.1 (st 0 0) (st 0 1) agree00_01
  exact absurd this (by decide)

/-! ## R4: a guard reads a hidden variable

```
state x: Int = 0
state y: Int in {0, 1}
action go { require y == 1 && x == 0; x = 1 }
invariant x_not_1 { x != 1 }
view v = x
```
The search keeps (0, 0), where `go` is not enabled; (1, 1) is never reached. -/

def m4 : Model Var2 Nat Unit Unit Bool Unit Empty Empty Empty where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled s _ := s .y = 1 ∧ s .x = 0
  err _ _ := none
  write _ _ v := match v with
    | .x => some 1
    | .y => none
  prop s := decide (s .x ≠ 1)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- k0 is a complete search of m4 with the view x.
Test: none of its own; a step of `r4_needed`. -/
theorem m4_search : m4.graph.Search (key vx) k0 where
  gen := k0_gen (.inl rfl) rfl
  unique := k0_unique
  init_closed := k0_init_closed (fun _ h => h) fun _ => rfl
  step_closed := by
    intro g hg e t he
    simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg
    have he : m4.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, ⟨hy, _⟩, _, _, _⟩
    · exact ⟨_, by simp [k0], rfl⟩
    · exact absurd hy (by decide)

/-- m4 reaches x = 1.
Test: none of its own; a step of `r4_needed`. -/
theorem m4_bad : m4.safetyGraph.Reachable (fun o => ¬ o.prop = true) := by
  obtain ⟨_, h1⟩ := edge_to (M := m4) (s := st 0 1) (t := st 1 1) (l := ()) (b := false)
    ⟨rfl, rfl⟩ rfl (by funext v; cases v <;> rfl) rfl
  exact ⟨(st 1 1, false), Graph.reach_map.mpr (.step (.init (n := (st 0 1, false))
    ⟨.inr rfl, rfl⟩) h1), by show ¬ decide ((1 : Nat) ≠ 1) = true; decide⟩

/-- R4 is needed.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/derived_guard.tal. -/
theorem r4_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R2 m4 noVars ∧ R3 m4 (Shown onlyX noVars) ∧
    R5 m4 (Shown onlyX noVars) ∧ R6 m4 (Shown onlyX noVars) ∧ R7 m4 (Shown onlyX noVars) ∧
    R8 m4 (Shown onlyX noVars) ∧ ¬ R4 m4 (Shown onlyX noVars) ∧
    m4.graph.Search (key vx) k0 ∧ m4.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (m4.safetyGraph.keep (key vx) k0).Invariant (fun o => o.prop = true) ∧
    ¬ m4.safetyGraph.SafeKey (key vx) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    r3_of ?_ fun _ _ _ _ _ _ _ _ => rfl, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, ?_, fun _ _ _ => trivial, ?_,
    m4_search, m4_bad, keep_k0 rfl, not_safe m4_search _ m4_bad (keep_k0 rfl)⟩
  · intro s t h
    show decide (s .x ≠ 1) = decide (t .x ≠ 1)
    rw [agreeX h]
  · intro s l v hv _
    rw [hidden_y hv]
    rfl
  · intro h
    have := (h (st 0 0) (st 0 1) () agree00_01).1.mpr ⟨rfl, rfl⟩
    exact absurd this.1 (by decide)

/-! ## R5: a constraint reads a hidden variable

```
state x: Int = 0
state y: Int in {0, 1}
action inc { require x < 2; x = x + 1 }
constraint small { y != 1 || x < 1 }
invariant x_not_2 { x != 2 }
view v = x
```
The search may keep (0, 1) for view value 0. Its successor (1, 1) is stopped, so x = 2
is never reached. In the model, (0, 0) -> (1, 0) -> (2, 0). -/

def m5 : Model Var2 Nat Unit Unit Bool Unit Empty Empty Empty where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled s _ := s .x < 2
  err _ _ := none
  write s _ v := match v with
    | .x => some (s .x + 1)
    | .y => none
  prop s := decide (s .x ≠ 2)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons s := !(decide (s .y = 1) && decide (1 ≤ s .x))
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

def k5 : List (Node Var2 Nat) := [(st 0 1, false), (st 1 1, true)]

/-- The successor of (0, 1) in m5 is (1, 1).
Test: none of its own; a step of `r5_needed`. -/
theorem m5_succ01 (l : Unit) : m5.succ (st 0 1) l = st 1 1 := by
  funext v
  cases v <;> rfl

/-- (0, 1) and the stopped (1, 1) are a complete search of m5 with the view x.
Test: none of its own; a step of `r5_needed`. -/
theorem m5_search : m5.graph.Search (key vx) k5 where
  gen i h := match i, h with
    | 0, _ => .inl ⟨.inr rfl, rfl⟩
    | 1, _ => .inr ⟨0, by decide, by decide,
        edge_to (l := ()) (by show (0 : Nat) < 2; decide) rfl (m5_succ01 ()) rfl⟩
    | n + 2, h => by
      exfalso
      simp only [k5, List.length_cons, List.length_nil] at h <;> omega
  unique a ha b hb hk := by
    simp only [k5, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | cases hk
  init_closed := by
    intro ⟨s, b⟩ ⟨hs, hb⟩
    change s = st 0 0 ∨ s = st 0 1 at hs
    rcases hs with rfl | rfl
    · change b = false at hb
      subst hb
      exact ⟨(st 0 1, false), by simp [k5], rfl⟩
    · change b = false at hb
      subst hb
      exact ⟨(st 0 1, false), by simp [k5], rfl⟩
  step_closed := by
    intro g hg e t he
    simp only [k5, List.mem_cons, List.mem_nil_iff, or_false] at hg
    have he : m5.Edge _ _ _ := he
    rcases hg with rfl | rfl <;> rcases he with ⟨_, rfl⟩ | ⟨l, h2, _, _, rfl, _⟩
    · exact ⟨_, by simp [k5], rfl⟩
    · refine ⟨(st 1 1, true), by simp [k5], ?_⟩
      show key vx (st 1 1, true) = key vx (m5.succ (st 0 1) l, m5.stopAfter (st 0 1) l)
      rw [m5_succ01]
      rfl
    · exact ⟨_, by simp [k5], rfl⟩
    · exact absurd h2 (by decide)

/-- m5 reaches x = 2.
Test: none of its own; a step of `r5_needed`. -/
theorem m5_bad : m5.safetyGraph.Reachable (fun o => ¬ o.prop = true) := by
  obtain ⟨_, h1⟩ := edge_to (M := m5) (s := st 0 0) (t := st 1 0) (l := ()) (b := false)
    (by show (0 : Nat) < 2; decide) rfl (by funext v; cases v <;> rfl) rfl
  obtain ⟨_, h2⟩ := edge_to (M := m5) (s := st 1 0) (t := st 2 0) (l := ()) (b := false)
    (by show (1 : Nat) < 2; decide) rfl (by funext v; cases v <;> rfl) rfl
  exact ⟨(st 2 0, false), Graph.reach_map.mpr (.step (.step (.init (n := (st 0 0, false))
    ⟨.inl rfl, rfl⟩) h1) h2), by show ¬ decide ((2 : Nat) ≠ 2) = true; decide⟩

/-- Each kept node of m5 meets x != 2.
Test: none of its own; a step of `r5_needed`. -/
theorem m5_keep : (m5.safetyGraph.keep (key vx) k5).Invariant (fun o => o.prop = true) := by
  intro n hn
  have h := Graph.keep_reach_mem hn
  simp only [k5, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl <;> rfl

/-- R5 is needed.
Test: `view_rule_sees_each_hidden_read_and_write` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/derived_constraint.tal. -/
theorem r5_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R2 m5 noVars ∧ R3 m5 (Shown onlyX noVars) ∧
    R4 m5 (Shown onlyX noVars) ∧ R6 m5 (Shown onlyX noVars) ∧ R7 m5 (Shown onlyX noVars) ∧
    R8 m5 (Shown onlyX noVars) ∧ ¬ R5 m5 (Shown onlyX noVars) ∧
    m5.graph.Search (key vx) k5 ∧ m5.safetyGraph.Reachable (fun o => ¬ o.prop = true) ∧
    (m5.safetyGraph.keep (key vx) k5).Invariant (fun o => o.prop = true) ∧
    ¬ m5.safetyGraph.SafeKey (key vx) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    r3_of ?_ fun _ _ _ _ _ _ _ _ => rfl, ?_,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, ?_, fun _ _ _ => trivial, ?_,
    m5_search, m5_bad, m5_keep, not_safe m5_search _ m5_bad m5_keep⟩
  · intro s t h
    show decide (s .x ≠ 2) = decide (t .x ≠ 2)
    rw [agreeX h]
  · intro s t l h
    have hx := agreeX h
    refine ⟨?_, fun _ => ⟨rfl, fun v => ?_⟩⟩
    · show s .x < 2 ↔ t .x < 2
      rw [hx]
    · cases v
      · show some (s .x + 1) = some (t .x + 1)
        rw [hx]
      · rfl
  · intro s l v hv _
    rw [hidden_y hv]
    rfl
  · intro h
    have := h.1 (st 1 0) (st 1 1) (agree_of_x rfl)
    exact absurd this (by decide)

/-! ## R8: the type of a hidden variable can fail

```
state x: Int = 0
state y: 0..3            // init chooses y in {0, 5}: the type check of (0, 5) fails
view v = x
```
-/

def m8 : Model Var2 Nat Unit Unit Unit Unit Empty Empty Empty where
  init s := s = st 0 0 ∨ s = st 0 5
  enabled _ _ := False
  err _ _ := none
  write _ _ _ := none
  prop _ := ()
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty v n := match v with
    | .x => True
    | .y => n ≤ 3
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- k0 is a complete search of m8 with the view x.
Test: none of its own; a step of `r8_needed`. -/
theorem m8_search : m8.graph.Search (key vx) k0 where
  gen := k0_gen (.inl rfl) rfl
  unique := k0_unique
  init_closed := by
    intro ⟨s, b⟩ ⟨hs, hb⟩
    change b = false at hb
    subst hb
    change s = st 0 0 ∨ s = st 0 5 at hs
    rcases hs with rfl | rfl
    · exact ⟨_, by simp [k0], rfl⟩
    · exact ⟨(st 0 0, false), by simp [k0], rfl⟩
  step_closed := by
    intro g hg e t he
    simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hg
    have he : m8.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, hen, _, _, _⟩
    · exact ⟨_, by simp [k0], rfl⟩
    · exact (hen : False).elim

/-- m8 reaches a state whose type check fails.
Test: none of its own; a step of `r8_needed`. -/
theorem m8_bad : m8.safetyGraph.Reachable (fun o => ¬ o.typeOk) := by
  refine ⟨(st 0 5, false), Graph.reach_map.mpr (.init ⟨.inr rfl, rfl⟩), ?_⟩
  show ¬ ∀ v, m8.ty v (st 0 5 v)
  intro h
  exact absurd (h .y) (by show ¬ (5 : Nat) ≤ 3; decide)

/-- Each kept node of m8 passes the type check.
Test: none of its own; a step of `r8_needed`. -/
theorem m8_keep : (m8.safetyGraph.keep (key vx) k0).Invariant (fun o => o.typeOk) := by
  intro n hn
  have h := Graph.keep_reach_mem hn
  simp only [k0, List.mem_cons, List.mem_nil_iff, or_false] at h
  subst h
  show ∀ v, m8.ty v (st 0 0 v)
  intro v
  cases v
  · trivial
  · show (0 : Nat) ≤ 3
    decide

/-- R8 is needed.
Test: `view_rule_refuses_hidden_types_that_can_fail` in tests/it/native/view_safety/gaps.rs, fixture tests/fixtures/view-safety/gaps/type_range.tal (native checks the range at the write, so the verdicts there do not differ). -/
theorem r8_needed :
    R1 (vx (Val := Nat)) onlyX ∧ R2 m8 noVars ∧ R3 m8 (Shown onlyX noVars) ∧ R4 m8 (Shown onlyX noVars) ∧
    R5 m8 (Shown onlyX noVars) ∧ R6 m8 (Shown onlyX noVars) ∧ R7 m8 (Shown onlyX noVars) ∧
    ¬ R8 m8 (Shown onlyX noVars) ∧ m8.graph.Search (key vx) k0 ∧
    m8.safetyGraph.Reachable (fun o => ¬ o.typeOk) ∧
    (m8.safetyGraph.keep (key vx) k0).Invariant (fun o => o.typeOk) ∧
    ¬ m8.safetyGraph.SafeKey (key vx) := by
  refine ⟨vx_r1, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩,
    r3_of (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, fun _ _ _ _ h => (h : False).elim,
    ?_, m8_search, m8_bad, m8_keep, not_safe m8_search _ m8_bad m8_keep⟩
  intro h
  have := h .y (by intro h; rcases h with h | h <;> cases h) 5
  exact absurd this (by show ¬ (5 : Nat) ≤ 3; decide)

/-! ## R6 is not needed

```
state x: Int = 0
state y: Int in {0, 1}
action go { require x == 0; x = 1 }
fair go on (x, y)
view v = x
```
R6 refuses this view: the `on` list names y, which the view hides. The same spec with
`fair go` (no `on` list, which means all variables, so the same fairness) meets R6. R1 to
R5, R7 and R8 hold, so `rule_safe_liveness` proves the view safe. -/

def m6 : Model Var2 Nat Unit Unit Bool Unit Unit Empty Empty where
  init s := s = st 0 0 ∨ s = st 0 1
  enabled s _ := s .x = 0
  err _ _ := none
  write _ _ v := match v with
    | .x => some 1
    | .y => none
  prop s := decide (s .x ≠ 1)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst _ _ := True
  fairOn _ _ := True
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- R6 is not needed: m6 breaks R6, meets the other conditions, and its view is safe.
Test: none: no fixture breaks only R6. -/
theorem r6_breaks_and_safe :
    R1 (vx (Val := Nat)) onlyX ∧ R2 m6 noVars ∧ R3 m6 (Shown onlyX noVars) ∧ R4 m6 (Shown onlyX noVars) ∧
    R5 m6 (Shown onlyX noVars) ∧ R7 m6 (Shown onlyX noVars) ∧ R8 m6 (Shown onlyX noVars) ∧
    ¬ R6 m6 (Shown onlyX noVars) ∧ m6.graph.SafeKey (key vx) := by
  have h2 : R2 m6 noVars := ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
  have h3 : R3 m6 (Shown onlyX noVars) := by
    refine r3_of (fun s t h => ?_) fun _ _ _ _ _ _ _ _ => rfl
    show decide (s .x ≠ 1) = decide (t .x ≠ 1)
    rw [agreeX h]
  have h4 : R4 m6 (Shown onlyX noVars) := by
    intro s t l h
    refine ⟨?_, fun _ => ⟨rfl, fun v => by cases v <;> rfl⟩⟩
    show s .x = 0 ↔ t .x = 0
    rw [agreeX h]
  have h5 : R5 m6 (Shown onlyX noVars) := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have h7 : R7 m6 (Shown onlyX noVars) := by
    intro s l v hv _
    rw [hidden_y hv]
    rfl
  have h8 : R8 m6 (Shown onlyX noVars) := fun _ _ _ => trivial
  refine ⟨vx_r1, h2, h3, h4, h5, h7, h8, ?_, m6.rule_safe_liveness vx_r1 h2 h3 h4 h5 h7 h8⟩
  intro h
  have := h.1 () .y trivial
  rcases this with h | h <;> cases h

/-! ## The rule is not necessary: a safe view that breaks R1

```
state x: Int = 0
action flip { x = 2 - x }
invariant even { x % 2 == 0 }
view v = x % 2
```
x is 0 or 2. Both states have view value 0, both are even, and from each `flip` goes to
the other. The view computes a value (R1 does not hold), and it is safe. -/

def md : Model Var2 Nat Unit Unit Bool Unit Empty Empty Empty where
  init s := s = st 0 0
  enabled _ _ := True
  err _ _ := none
  write s _ v := match v with
    | .x => some (2 - s .x)
    | .y => none
  prop s := decide (s .x % 2 = 0)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- Each reachable node of md is not stopped, has y = 0 and x in {0, 2}.
Test: none of its own; a step of `safe_not_rule`. -/
theorem md_reach {n : Node Var2 Nat} (hn : md.graph.Reach n) :
    n.2 = false ∧ n.1 .y = 0 ∧ (n.1 .x = 0 ∨ n.1 .x = 2) := by
  refine Graph.Reach.induct
    (motive := fun n => n.2 = false ∧ n.1 .y = 0 ∧ (n.1 .x = 0 ∨ n.1 .x = 2)) ?_ ?_ n hn
  · intro n h
    show n.2 = false ∧ n.1 .y = 0 ∧ (n.1 .x = 0 ∨ n.1 .x = 2)
    obtain ⟨h1, h2⟩ := h
    change _ = st 0 0 at h1
    rw [h2, h1]
    exact ⟨rfl, rfl, .inl rfl⟩
  · intro _ _ _ _ ih he
    have he : md.Edge _ _ _ := he
    rcases he with ⟨_, rfl⟩ | ⟨l, _, _, _, rfl, _⟩
    · exact ih
    · obtain ⟨_, hy, hx⟩ := ih
      refine ⟨rfl, hy, ?_⟩
      show 2 - _ = 0 ∨ 2 - _ = 2
      omega

/-- Same flag (not stopped), same y, and x in {0, 2}. -/
def mdRel (a b : Node Var2 Nat) : Prop :=
  a.2 = false ∧ b.2 = false ∧ a.1 .y = b.1 .y ∧ (a.1 .x = 0 ∨ a.1 .x = 2) ∧
    (b.1 .x = 0 ∨ b.1 .x = 2)

/-- The steps of md from x = 0 and x = 2 have one observation.
Test: none of its own; a step of `safe_not_rule`. -/
theorem md_stepObs {sa sb : Var2 → Nat} (l : Unit) (ha : sa .x = 0 ∨ sa .x = 2)
    (hb : sb .x = 0 ∨ sb .x = 2) : md.stepObs sa l = md.stepObs sb l := by
  have hc : (fun v => sa v ≠ md.succ sa l v) = (fun v => sb v ≠ md.succ sb l v) := by
    funext v
    apply propext
    cases v
    · show sa .x ≠ 2 - sa .x ↔ sb .x ≠ 2 - sb .x
      constructor <;> intro _ <;> omega
    · show sa .y ≠ sa .y ↔ sb .y ≠ sb .y
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  have ht : (fun c => md.taken c sa (md.succ sa l)) = (fun c => md.taken c sb (md.succ sb l)) :=
    funext fun c => c.elim
  have hs : (md.stepObs sa l : EdgeObs Var2 Unit Unit Empty Empty).stepCheck =
      (md.stepObs sb l).stepCheck := funext fun j => j.elim
  show EdgeObs.mk (some l) (some ()) (md.stepObs sa l : EdgeObs Var2 Unit Unit Empty Empty).stepCheck
      (fun v => sa v ≠ md.succ sa l v) (fun c => md.taken c sa (md.succ sa l)) =
    EdgeObs.mk (some l) (some ()) (md.stepObs sb l : EdgeObs Var2 Unit Unit Empty Empty).stepCheck
      (fun v => sb v ≠ md.succ sb l v) (fun c => md.taken c sb (md.succ sb l))
  rw [hc, ht, hs]

/-- `mdRel` is a bisimulation of md.
Test: none of its own; a step of `safe_not_rule`. -/
theorem md_bisim : Graph.IsBisim md.graph md.graph mdRel := by
  have forth : ∀ a b, mdRel a b → ∀ e a', md.graph.step a e a' →
      ∃ b', md.graph.step b e b' ∧ mdRel a' b' := by
    intro ⟨sa, ba⟩ ⟨sb, bb⟩ ⟨ha, hb, hy, hxa, hxb⟩ e a' he
    change ba = false at ha
    change bb = false at hb
    subst ha
    subst hb
    change sa .x = 0 ∨ sa .x = 2 at hxa
    change sb .x = 0 ∨ sb .x = 2 at hxb
    have he : md.Edge _ _ _ := he
    rcases he with ⟨rfl, rfl⟩ | ⟨l, _, _, _, rfl, rfl⟩
    · exact ⟨(sb, false), md.edge_stutter _, rfl, rfl, hy, hxa, hxb⟩
    · refine ⟨(md.succ sb l, md.stopAfter sb l), ?_, rfl, rfl, hy, ?_, ?_⟩
      · rw [md_stepObs l hxa hxb]
        exact md.edge_step trivial rfl
      · show 2 - sa .x = 0 ∨ 2 - sa .x = 2
        omega
      · show 2 - sb .x = 0 ∨ 2 - sb .x = 2
        omega
  refine ⟨?_, forth, ?_⟩
  · intro ⟨sa, ba⟩ ⟨sb, bb⟩ ⟨ha, hb, _, hxa, hxb⟩
    change ba = false at ha
    change bb = false at hb
    subst ha
    subst hb
    have hp : md.prop sa = md.prop sb := by
      show decide (sa .x % 2 = 0) = decide (sb .x % 2 = 0)
      change sa .x = 0 ∨ sa .x = 2 at hxa
      change sb .x = 0 ∨ sb .x = 2 at hxb
      rcases hxa with h | h <;> rcases hxb with h' | h' <;> simp [h, h']
    show NodeObs.mk (md.prop sa) (∀ v, md.ty v (sa v)) false
        (false = false ∧ ∀ l, ¬ md.enabled sa l)
        (fun l e => false = false ∧ md.enabled sa l ∧ md.err sa l = some e)
        (fun c => false = false ∧ ∃ l, md.enabled sa l ∧ md.err sa l = none ∧
          md.taken c sa (md.succ sa l)) =
      NodeObs.mk (md.prop sb) (∀ v, md.ty v (sb v)) false
        (false = false ∧ ∀ l, ¬ md.enabled sb l)
        (fun l e => false = false ∧ md.enabled sb l ∧ md.err sb l = some e)
        (fun c => false = false ∧ ∃ l, md.enabled sb l ∧ md.err sb l = none ∧
          md.taken c sb (md.succ sb l))
    have ht : (∀ v, md.ty v (sa v)) = (∀ v, md.ty v (sb v)) :=
      propext ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    have hf : (fun c => false = false ∧ ∃ l, md.enabled sa l ∧ md.err sa l = none ∧
          md.taken c sa (md.succ sa l)) =
        (fun c => false = false ∧ ∃ l, md.enabled sb l ∧ md.err sb l = none ∧
          md.taken c sb (md.succ sb l)) := funext fun c => c.elim
    rw [hp, ht, hf]
    rfl
  · intro a b hab e b' he
    obtain ⟨hb1, hb2, hy, hxa, hxb⟩ := hab
    obtain ⟨a', ha', h1, h2, h3, h4, h5⟩ := forth b a ⟨hb2, hb1, hy.symm, hxb, hxa⟩ e b' he
    exact ⟨a', ha', h2, h1, h3.symm, h5, h4⟩

/-- Claim 3 is false: `md` breaks R1 only, and the view `x % 2` is safe (all
observations, fairness and change included).
Test: `witness_search_finds_nothing_under_a_safe_view_that_is_not_proved` in tests/it/native/view_safety/witness.rs (tests/fixtures/view-safety/safe-unknown/successor_values.tal: the same claim on another model). -/
theorem safe_not_rule :
    ¬ R1 v1 onlyX ∧ R2 md noVars ∧ R3 md (Shown onlyX noVars) ∧ R4 md (Shown onlyX noVars) ∧
    R5 md (Shown onlyX noVars) ∧ R6 md (Shown onlyX noVars) ∧ R7 md (Shown onlyX noVars) ∧
    R8 md (Shown onlyX noVars) ∧ md.graph.SafeKey (key v1) := by
  refine ⟨?_, ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩, r3_of ?_ fun _ _ _ _ _ _ _ _ => rfl,
    ?_, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩, ?_, fun _ _ _ => trivial, ?_⟩
  · intro h
    have := h (st 0 0) (st 2 0) (by decide) .x rfl
    exact absurd this (by decide)
  · intro s t h
    show decide (s .x % 2 = 0) = decide (t .x % 2 = 0)
    rw [agreeX h]
  · intro s t l h
    refine ⟨Iff.rfl, fun _ => ⟨rfl, fun v => ?_⟩⟩
    cases v
    · show some (2 - s .x) = some (2 - t .x)
      rw [agreeX h]
    · rfl
  · intro s l v hv _
    rw [hidden_y hv]
    rfl
  · intro a b ha hb _
    obtain ⟨ha1, hay, hax⟩ := md_reach ha
    obtain ⟨hb1, hby, hbx⟩ := md_reach hb
    exact ⟨mdRel, md_bisim, ha1, hb1, hay.trans hby.symm, hax, hbx⟩

/-! ## The example of the owner: a guard that names a hidden variable and does not
depend on it

```
state x: Int = 0
state y: Int            // any value
action go { require x == 0 && (y >= 0 || y < 0); x = 1 }
invariant small { x <= 1 }
view v = x
```
The code's test of R4 refuses it (the guard names y). Semantically the guard is a
function of x, so R4 of this file holds, and `rule_safe_liveness` proves it safe. -/

def mg : Model Var2 Int Unit Unit Bool Unit Empty Empty Empty where
  init s := s .x = 0
  enabled s _ := s .x = 0 ∧ (s .y ≥ 0 ∨ s .y < 0)
  err _ _ := none
  write _ _ v := match v with
    | .x => some 1
    | .y => none
  prop s := decide (s .x ≤ 1)
  stepProp _ _ _ _ := ()
  stepInv _ _ _ _ j := nomatch j
  ty _ _ := True
  cons _ := true
  acons _ _ _ _ := true
  fairInst c _ := nomatch c
  fairOn c _ := nomatch c
  testGuard a _ := nomatch a
  testWrite a _ _ := nomatch a

/-- A guard that names a hidden variable and does not depend on it meets R4 in its semantic form, and the view is safe.
Test: `witness_search_finds_nothing_under_a_safe_view_that_is_not_proved` in tests/it/native/view_safety/witness.rs, fixture tests/fixtures/view-safety/safe-unknown/tautology_guard.tal (the same model). -/
theorem owner_guard_safe :
    R1 (vx (Val := Int)) onlyX ∧ R2 mg noVars ∧ R3 mg (Shown onlyX noVars) ∧ R4 mg (Shown onlyX noVars) ∧
    R5 mg (Shown onlyX noVars) ∧ R6 mg (Shown onlyX noVars) ∧ R7 mg (Shown onlyX noVars) ∧
    R8 mg (Shown onlyX noVars) ∧ mg.graph.SafeKey (key vx) := by
  have h2 : R2 mg noVars := ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
  have h3 : R3 mg (Shown onlyX noVars) := by
    refine r3_of (fun s t h => ?_) fun _ _ _ _ _ _ _ _ => rfl
    show decide (s .x ≤ 1) = decide (t .x ≤ 1)
    rw [agreeX h]
  have h4 : R4 mg (Shown onlyX noVars) := by
    intro s t l h
    refine ⟨?_, fun _ => ⟨rfl, fun v => by cases v <;> rfl⟩⟩
    show (s .x = 0 ∧ (s .y ≥ 0 ∨ s .y < 0)) ↔ (t .x = 0 ∧ (t .y ≥ 0 ∨ t .y < 0))
    rw [agreeX h]
    constructor
    · intro ⟨h1, _⟩
      exact ⟨h1, by omega⟩
    · intro ⟨h1, _⟩
      exact ⟨h1, by omega⟩
  have h5 : R5 mg (Shown onlyX noVars) := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have h6 : R6 mg (Shown onlyX noVars) := ⟨fun c => c.elim, fun c => c.elim, fun c => c.elim⟩
  have h7 : R7 mg (Shown onlyX noVars) := by
    intro s l v hv _
    rw [hidden_y hv]
    rfl
  have h8 : R8 mg (Shown onlyX noVars) := fun _ _ _ => trivial
  exact ⟨vx_r1, h2, h3, h4, h5, h6, h7, h8, mg.rule_safe_liveness vx_r1 h2 h3 h4 h5 h7 h8⟩

end Talia.View.Examples
