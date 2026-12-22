import Talia.Core

/-!
# View safety: the model, on the core

This file reads no Talia code. It defines, on the core system of `Talia/Core.lean`:

1. A graph with observations (`Graph`): a labelled system `LSys` of the core and an
   observation of each node. What a check reads of it is a job of the core: `Invariant`
   is `StateJob`, `Reachable` is `ReachJob`, `StepCheck` is `LStepJob`, `Temporal` is
   `LTemporalJob`. Bisimulation for the observations.
2. The search with a view, for any search order and any choice of the kept states
   (`Graph.Search`, `Graph.keep`), and SAFE (`Graph.SafeKey`): two reachable nodes with
   the same key are bisimilar for the observations.
3. `keep_equivalent`: SAFE implies that the graph of the search is bisimilar to the
   model, so every check gives the same verdict.
4. The Talia model (`Model`): a state is a value for each variable; actions are labels
   with guards, errors and writes; properties, the type check, constraints, action
   constraints and fair instances are functions of the state and of the step.
   Two points follow the code: a step check reads the step
   invariants only on a step that changes some variable, the hidden ones included; and
   an action test (an action named in a step invariant, an action constraint or a
   temporal property) tests the exact step, so it reads the frame of the action: every
   variable that the action does not write must be unchanged, the hidden ones too.

A node is a state and a flag "stopped" (a `constraint` or an `action constraint`
stopped it). A stopped node is checked but not expanded, and the search keys it by its
full value, never by its view value. The flag belongs to
the search, not to the state: a step check skips a step that changes no VARIABLE, so the
skip is part of the observation of the step (`Model.stepObs`), and the job is the core's
`LStepJob` over all steps. Stuttering is a step of every node, with its own observation
(`stutterObs`): the core's `LSys.Path` has no implicit stutter.

Not modelled: refinement (`refines`, R0), symmetry (a compile error with a view), the
order of the search and the first error that it reports, traces and counts, and a
run-time error inside a tested action (the test is a fact, not a value with errors).
-/

set_option linter.unusedSectionVars false

namespace Talia.View

/-! ## 1. A graph with observations -/

/-- A labelled system of the core with an observation of each node. -/
structure Graph (N E O : Type) extends LSys N E where
  obs : N → O

namespace Graph

variable {N N₁ N₂ N₃ E E' O O' Kt : Type}

/-- A reachable node: the reachability of the core. -/
def Reach (G : Graph N E O) (n : N) : Prop := G.toLSys.Reach n

/-- An initial node is reachable.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Reach.init {G : Graph N E O} {n : N} (h : G.init n) : G.Reach n :=
  Sys.Reach.init (M := G.toLSys.toSys) h

/-- A step from a reachable node reaches a reachable node.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Reach.step {G : Graph N E O} {n n' : N} {e : E} (h : G.Reach n)
    (he : G.step n e n') : G.Reach n' :=
  Sys.Reach.step (M := G.toLSys.toSys) h ⟨e, he⟩

/-- Induction on a reachable node.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Reach.induct {G : Graph N E O} {motive : N → Prop}
    (h0 : ∀ n, G.init n → motive n)
    (hs : ∀ n e n', G.Reach n → motive n → G.step n e n' → motive n') :
    ∀ n, G.Reach n → motive n :=
  Sys.Reach.induct (M := G.toLSys.toSys) h0 fun x y hx ih ⟨e, he⟩ => hs x e y hx ih he

/-- An infinite behavior: a path of the core. Stuttering is a step of the graph when the
graph has it. -/
abbrev Path (G : Graph N E O) := G.toLSys.Path

/-- What a temporal check reads of a behavior: the observation of each node and of
each edge. -/
def Path.trace {G : Graph N E O} (p : G.Path) : Nat → O × E :=
  fun i => (G.obs (p.node i), p.label i)

/-- An invariant (and deadlock, and the type check, and the errors of a state): the
invariant job of the core on the observation. -/
def Invariant (G : Graph N E O) (P : O → Prop) : Prop :=
  StateJob G.toLSys.toSys fun n => P (G.obs n)

/-- A `reach` property: the reach job of the core on the observation. -/
def Reachable (G : Graph N E O) (Q : O → Prop) : Prop :=
  ReachJob G.toLSys.toSys fun n => Q (G.obs n)

/-- A check of each step (a step invariant, an `assert`): it reads the source and the
observation of the step. The labelled step job of the core. -/
def StepCheck (G : Graph N E O) (C : O → E → Prop) : Prop :=
  LStepJob G.toLSys fun n e _ => C (G.obs n) e

/-- A temporal property with its fairness, as any property of the observed behavior: the
labelled temporal job of the core. -/
def Temporal (G : Graph N E O) (Φ : (Nat → O × E) → Prop) : Prop :=
  LTemporalJob G.toLSys G.obs Φ

structure IsBisim (G₁ : Graph N₁ E O) (G₂ : Graph N₂ E O) (R : N₁ → N₂ → Prop) : Prop where
  obs : ∀ a b, R a b → G₁.obs a = G₂.obs b
  forth : ∀ a b, R a b → ∀ e a', G₁.step a e a' → ∃ b', G₂.step b e b' ∧ R a' b'
  back : ∀ a b, R a b → ∀ e b', G₂.step b e b' → ∃ a', G₁.step a e a' ∧ R a' b'

def Bisimilar (G : Graph N E O) (a b : N) : Prop :=
  ∃ R, IsBisim G G R ∧ R a b

/-- Two graphs give the same verdicts: a bisimulation that relates their initial nodes. -/
def Equivalent (G₁ : Graph N₁ E O) (G₂ : Graph N₂ E O) : Prop :=
  ∃ R, IsBisim G₁ G₂ R ∧ (∀ a, G₁.init a → ∃ b, G₂.init b ∧ R a b) ∧
    (∀ b, G₂.init b → ∃ a, G₁.init a ∧ R a b)

/-- The inverse of a bisimulation is a bisimulation.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem IsBisim.symm {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O} {R : N₁ → N₂ → Prop}
    (h : IsBisim G₁ G₂ R) : IsBisim G₂ G₁ (fun b a => R a b) where
  obs a b hab := (h.obs b a hab).symm
  forth a b hab e a' he := h.back b a hab e a' he
  back a b hab e b' he := h.forth b a hab e b' he

/-- Two bisimulations compose.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem IsBisim.comp {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O} {G₃ : Graph N₃ E O}
    {R : N₁ → N₂ → Prop} {S : N₂ → N₃ → Prop} (hR : IsBisim G₁ G₂ R) (hS : IsBisim G₂ G₃ S) :
    IsBisim G₁ G₃ (fun a c => ∃ b, R a b ∧ S b c) where
  obs a c := fun ⟨b, hab, hbc⟩ => (hR.obs a b hab).trans (hS.obs b c hbc)
  forth a c := fun ⟨b, hab, hbc⟩ e a' he => by
    obtain ⟨b', hb, hab'⟩ := hR.forth a b hab e a' he
    obtain ⟨c', hc, hbc'⟩ := hS.forth b c hbc e b' hb
    exact ⟨c', hc, b', hab', hbc'⟩
  back a c := fun ⟨b, hab, hbc⟩ e c' he => by
    obtain ⟨b', hb, hbc'⟩ := hS.back b c hbc e c' he
    obtain ⟨a', ha, hab'⟩ := hR.back a b hab e b' hb
    exact ⟨a', ha, b', hab', hbc'⟩

/-- Equality is a bisimulation.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem isBisim_eq (G : Graph N E O) : IsBisim G G (fun a b => a = b) where
  obs a b h := by rw [h]
  forth a b h e a' he := ⟨a', h ▸ he, rfl⟩
  back a b h e b' he := ⟨b', h ▸ he, rfl⟩

/-- Each node is bisimilar to itself.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Bisimilar.refl (G : Graph N E O) (a : N) : G.Bisimilar a a :=
  ⟨_, isBisim_eq G, rfl⟩

/-- Bisimilarity is symmetric.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Bisimilar.symm {G : Graph N E O} {a b : N} (h : G.Bisimilar a b) : G.Bisimilar b a :=
  let ⟨_, hR, hab⟩ := h
  ⟨_, hR.symm, hab⟩

/-- Bisimilarity is transitive.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Bisimilar.trans {G : Graph N E O} {a b c : N} (h₁ : G.Bisimilar a b)
    (h₂ : G.Bisimilar b c) : G.Bisimilar a c :=
  let ⟨_, hR, hab⟩ := h₁
  let ⟨_, hS, hbc⟩ := h₂
  ⟨_, hR.comp hS, b, hab, hbc⟩

/-- Bisimilar nodes have the same observation.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Bisimilar.obs {G : Graph N E O} {a b : N} (h : G.Bisimilar a b) : G.obs a = G.obs b :=
  let ⟨_, hR, hab⟩ := h
  hR.obs a b hab

/-- Equivalence of two graphs is symmetric.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Equivalent.symm {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O} (h : Equivalent G₁ G₂) :
    Equivalent G₂ G₁ :=
  let ⟨_, hR, hf, hb⟩ := h
  ⟨_, hR.symm, hb, hf⟩

/-! ### Each verdict is equal on equivalent graphs -/

section Verdicts

variable {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O}

/-- Under a bisimulation that relates the initial nodes, each reachable node of the first graph has a related reachable node of the second.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Equivalent.reach {R : N₁ → N₂ → Prop} (hR : IsBisim G₁ G₂ R)
    (hi : ∀ a, G₁.init a → ∃ b, G₂.init b ∧ R a b) {a : N₁} (ha : G₁.Reach a) :
    ∃ b, G₂.Reach b ∧ R a b := by
  refine Reach.induct (motive := fun a => ∃ b, G₂.Reach b ∧ R a b) ?_ ?_ a ha
  · intro a h
    obtain ⟨b, hb, hab⟩ := hi _ h
    exact ⟨b, .init hb, hab⟩
  · intro a e a' _ ih he
    obtain ⟨b, hb, hab⟩ := ih
    obtain ⟨b', he', hab'⟩ := hR.forth _ _ hab _ _ he
    exact ⟨b', .step hb he', hab'⟩

/-- The behavior of `G₂` that follows a behavior of `G₁`, node by node. -/
noncomputable def mirror {R : N₁ → N₂ → Prop} (hR : IsBisim G₁ G₂ R)
    (hi : ∀ a, G₁.init a → ∃ b, G₂.init b ∧ R a b) (p : G₁.Path) :
    (i : Nat) → {b : N₂ // R (p.node i) b}
  | 0 => ⟨Classical.choose (hi _ p.start), (Classical.choose_spec (hi _ p.start)).2⟩
  | i + 1 =>
    let b := mirror hR hi p i
    ⟨Classical.choose (hR.forth _ _ b.2 _ _ (p.step i)),
      (Classical.choose_spec (hR.forth _ _ b.2 _ _ (p.step i))).2⟩

/-- Under a bisimulation that relates the initial nodes, each behavior of the first graph has a behavior of the second with the same trace.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Equivalent.path {R : N₁ → N₂ → Prop} (hR : IsBisim G₁ G₂ R)
    (hi : ∀ a, G₁.init a → ∃ b, G₂.init b ∧ R a b) (p : G₁.Path) :
    ∃ q : G₂.Path, q.trace = p.trace := by
  let q : G₂.Path :=
    { node := fun i => (mirror hR hi p i).1
      label := p.label
      start := (Classical.choose_spec (hi _ p.start)).1
      step := fun i =>
        (Classical.choose_spec (hR.forth _ _ (mirror hR hi p i).2 _ _ (p.step i))).1 }
  refine ⟨q, ?_⟩
  funext i
  simp only [Path.trace]
  rw [← hR.obs _ _ (mirror hR hi p i).2]

/-- Equivalent graphs give the same verdict for every invariant.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs. -/
theorem Equivalent.invariant (h : Equivalent G₁ G₂) (P : O → Prop) :
    G₁.Invariant P ↔ G₂.Invariant P := by
  have one : ∀ {N₁ N₂ : Type} {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O},
      Equivalent G₁ G₂ → G₂.Invariant P → G₁.Invariant P := by
    intro _ _ G₁ G₂ ⟨R, hR, hf, _⟩ h₂ a ha
    obtain ⟨b, hb, hab⟩ := Equivalent.reach hR hf ha
    show P (G₁.obs a)
    rw [hR.obs a b hab]
    exact h₂ b hb
  exact ⟨one h.symm, one h⟩

/-- Equivalent graphs give the same verdict for every `reach` property.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs. -/
theorem Equivalent.reachable (h : Equivalent G₁ G₂) (Q : O → Prop) :
    G₁.Reachable Q ↔ G₂.Reachable Q := by
  have one : ∀ {N₁ N₂ : Type} {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O},
      Equivalent G₁ G₂ → G₁.Reachable Q → G₂.Reachable Q := by
    intro _ _ G₁ G₂ ⟨R, hR, hf, _⟩ ⟨a, ha, hq⟩
    obtain ⟨b, hb, hab⟩ := Equivalent.reach hR hf ha
    refine ⟨b, hb, ?_⟩
    show Q (G₂.obs b)
    rw [← hR.obs a b hab]
    exact hq
  exact ⟨one h, one h.symm⟩

/-- Equivalent graphs give the same verdict for every step check.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs. -/
theorem Equivalent.stepCheck (h : Equivalent G₁ G₂) (C : O → E → Prop) :
    G₁.StepCheck C ↔ G₂.StepCheck C := by
  have one : ∀ {N₁ N₂ : Type} {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O},
      Equivalent G₁ G₂ → G₂.StepCheck C → G₁.StepCheck C := by
    intro _ _ G₁ G₂ ⟨R, hR, hf, _⟩ h₂ a e a' ha he
    obtain ⟨b, hb, hab⟩ := Equivalent.reach hR hf ha
    obtain ⟨b', he', _⟩ := hR.forth a b hab e a' he
    show C (G₁.obs a) e
    rw [hR.obs a b hab]
    exact h₂ b e b' hb he'
  exact ⟨one h.symm, one h⟩

/-- Equivalent graphs give the same verdict for every temporal property with fairness.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs
(tests/fixtures/view-safety/hidden_seed.tal has a liveness check). -/
theorem Equivalent.temporal (h : Equivalent G₁ G₂) (Φ : (Nat → O × E) → Prop) :
    G₁.Temporal Φ ↔ G₂.Temporal Φ := by
  have one : ∀ {N₁ N₂ : Type} {G₁ : Graph N₁ E O} {G₂ : Graph N₂ E O},
      Equivalent G₁ G₂ → G₂.Temporal Φ → G₁.Temporal Φ := by
    intro _ _ G₁ G₂ ⟨R, hR, hf, _⟩ h₂ p
    obtain ⟨q, hq⟩ := Equivalent.path hR hf p
    show Φ (Path.trace p)
    rw [← hq]
    exact h₂ q
  exact ⟨one h.symm, one h⟩

end Verdicts

/-! ### A projection of the observations -/

/-- The same graph, with less observed. -/
def map (G : Graph N E O) (fe : E → E') (fo : O → O') : Graph N E' O' where
  init := G.init
  step a e' b := ∃ e, G.step a e b ∧ fe e = e'
  obs n := fo (G.obs n)

/-- A projection of the observations keeps the reachable nodes.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem reach_map {G : Graph N E O} {fe : E → E'} {fo : O → O'} {n : N} :
    (G.map fe fo).Reach n ↔ G.Reach n := by
  constructor
  · intro h
    refine Reach.induct (G := G.map fe fo) (motive := fun n => G.Reach n) ?_ ?_ n h
    · intro n h
      exact .init h
    · intro _ _ _ _ ih he
      obtain ⟨_, he, _⟩ := he
      exact .step ih he
  · intro h
    refine Reach.induct (G := G) (motive := fun n => (G.map fe fo).Reach n) ?_ ?_ n h
    · intro n h
      exact .init h
    · intro _ _ _ _ ih he
      exact .step ih ⟨_, he, rfl⟩

/-! ## 2. The search with a view, and SAFE -/

/-- The graph that the search builds: the kept nodes `K`; an edge from a kept node `g`
for each step `g → t` of the model, to the kept node with the key of `t`, with the
observation of the step `g → t` itself. -/
def keep (G : Graph N E O) (key : N → Kt) (K : List N) : Graph N E O where
  init g := g ∈ K ∧ ∃ n, G.init n ∧ key g = key n
  step g e g' := g ∈ K ∧ ∃ t, G.step g e t ∧ g' ∈ K ∧ key g' = key t
  obs := G.obs

/-- A complete search with one kept node per key, in some order: each kept node is an
initial node or a successor of a kept node found before it; the keys of all initial nodes
and of all successors of kept nodes have a kept node. Any search order and any number of
workers give such a list. -/
structure Search (G : Graph N E O) (key : N → Kt) (K : List N) : Prop where
  gen : ∀ i (h : i < K.length), G.init K[i] ∨
    ∃ j, ∃ hj : j < K.length, j < i ∧ ∃ e, G.step K[j] e K[i]
  unique : ∀ a ∈ K, ∀ b ∈ K, key a = key b → a = b
  init_closed : ∀ n, G.init n → ∃ g ∈ K, key g = key n
  step_closed : ∀ g ∈ K, ∀ e t, G.step g e t → ∃ g' ∈ K, key g' = key t

/-- SAFE: two reachable nodes with the same key
are bisimilar for the observations. -/
def SafeKey (G : Graph N E O) (key : N → Kt) : Prop :=
  ∀ a b, G.Reach a → G.Reach b → key a = key b → G.Bisimilar a b

/-- Each kept node of a complete search is reachable.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Search.kept_reach {G : Graph N E O} {key : N → Kt} {K : List N}
    (hK : G.Search key K) : ∀ g ∈ K, G.Reach g := by
  have : ∀ i (h : i < K.length), G.Reach K[i] := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro h
      rcases hK.gen i h with hi | ⟨j, hj, hji, e, he⟩
      · exact .init hi
      · exact .step (ih j hji hj) he
  intro g hg
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hg
  exact this i h

/-- A reachable node of the search graph is a kept node.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem keep_reach_mem {G : Graph N E O} {key : N → Kt} {K : List N} {n : N}
    (h : (G.keep key K).Reach n) : n ∈ K := by
  refine Reach.induct (G := G.keep key K) (motive := fun n => n ∈ K) ?_ ?_ n h
  · intro _ h
    exact h.1
  · intro _ _ _ _ _ he
    obtain ⟨_, _, _, hn, _⟩ := he
    exact hn

/-- B4: under SAFE, the graph of any complete search is equivalent to the model.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs. -/
theorem keep_equivalent {G : Graph N E O} {key : N → Kt} {K : List N}
    (hS : G.SafeKey key) (hK : G.Search key K) : Equivalent G (G.keep key K) := by
  have reachK := hK.kept_reach
  refine ⟨fun a g => G.Reach a ∧ g ∈ K ∧ G.Bisimilar a g, ?_, ?_, ?_⟩
  · refine ⟨fun a g h => h.2.2.obs, ?_, ?_⟩
    · intro a g ⟨ha, hg, hag⟩ e a' he
      obtain ⟨R, hR, hR'⟩ := hag
      obtain ⟨t, ht, hat⟩ := hR.forth a g hR' e a' he
      obtain ⟨g', hg', hkey⟩ := hK.step_closed g hg e t ht
      have hreach_t : G.Reach t := .step (reachK g hg) ht
      have htg : G.Bisimilar t g' := (hS g' t (reachK g' hg') hreach_t hkey).symm
      exact ⟨g', ⟨hg, t, ht, hg', hkey⟩, .step ha he, hg', Bisimilar.trans ⟨R, hR, hat⟩ htg⟩
    · intro a g ⟨ha, _, hag⟩ e g' ⟨hg, t, ht, hg', hkey⟩
      obtain ⟨R, hR, hR'⟩ := hag
      obtain ⟨a', ha', hat⟩ := hR.back a g hR' e t ht
      have hreach_t : G.Reach t := .step (reachK g hg) ht
      have htg : G.Bisimilar t g' := (hS g' t (reachK g' hg') hreach_t hkey).symm
      exact ⟨a', ha', .step ha ha', hg', Bisimilar.trans ⟨R, hR, hat⟩ htg⟩
  · intro a ha
    obtain ⟨g, hg, hkey⟩ := hK.init_closed a ha
    exact ⟨g, ⟨hg, a, ha, hkey⟩, .init ha, hg,
      (hS g a (reachK g hg) (.init ha) hkey).symm⟩
  · intro g ⟨hg, n, hn, hkey⟩
    exact ⟨n, hn, .init hn, hg, (hS g n (reachK g hg) (.init hn) hkey).symm⟩

/-- A complete search stays complete under a projection of the observations.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem Search.map {G : Graph N E O} {key : N → Kt} {K : List N} (fe : E → E') (fo : O → O')
    (hK : G.Search key K) : (G.map fe fo).Search key K where
  gen i h := by
    rcases hK.gen i h with hi | ⟨j, hj, hji, e, he⟩
    · exact .inl hi
    · exact .inr ⟨j, hj, hji, fe e, e, he, rfl⟩
  unique := hK.unique
  init_closed := hK.init_closed
  step_closed g hg e' t := fun ⟨e, he, _⟩ => hK.step_closed g hg e t he

end Graph

/-! ## 3. The Talia model -/

/-- A model with variables `Var` of values `Val`. A label `L` is one step instance: the
action, its arguments and its `choose` values. `O` is the value of all state atoms of
all checked properties (invariants, `reach`, temporal state atoms, with their errors);
`P` the value of all temporal step atoms; `F` the fair instances. `A` are the action
tests: an action, with its arguments, that a step invariant, an action constraint or a
temporal property names as a test of the step. `S` are the facts of the step invariants
(for example "step invariant `i` is false" or "has error `e`"); a model with no step
invariant has no fact (`S` empty). -/
structure Model (Var Val L E O P F A S : Type) where
  init : (Var → Val) → Prop
  /-- the guards, `choose` sets and arguments accept the label -/
  enabled : (Var → Val) → L → Prop
  /-- the run-time error of the step, if it has one -/
  err : (Var → Val) → L → Option E
  /-- the value that the step writes to a variable; `none`: the variable keeps its value -/
  write : (Var → Val) → L → Var → Option Val
  prop : (Var → Val) → O
  /-- the temporal step atoms on the source, the label, the target and the value of each
  action test on the step; a temporal property reads them on every step -/
  stepProp : (Var → Val) → L → (Var → Val) → (A → Prop) → P
  /-- the facts of the step invariants on the source, the label, the target and the value
  of each action test; a step check reads them only on a step that changes some
  variable (`stepObs`) -/
  stepInv : (Var → Val) → L → (Var → Val) → (A → Prop) → S → Prop
  /-- the declared type and range of each variable -/
  ty : Var → Val → Prop
  /-- the `constraint` clauses; `false` stops the state -/
  cons : (Var → Val) → Bool
  /-- the `action constraint` clauses on the source, the label, the target and the value
  of each action test; `false` stops the target of the step on arrival -/
  acons : (Var → Val) → L → (Var → Val) → (A → Prop) → Bool
  /-- the step instances of each fair instance (its action and arguments) -/
  fairInst : F → L → Prop
  /-- the `on` variables of each fair instance (all variables when it has none) -/
  fairOn : F → Var → Prop
  /-- the guard of a tested action on the source -/
  testGuard : A → (Var → Val) → Prop
  /-- the value that a tested action writes to a variable; `none`: the variable is in
  the frame of the action, and the test asks that it is unchanged -/
  testWrite : A → (Var → Val) → Var → Option Val

/-- A node: a state and the flag "stopped". -/
abbrev Node (Var Val : Type) := (Var → Val) × Bool

/-- What a check reads of a node. -/
structure NodeObs (O L E F : Type) where
  prop : O
  typeOk : Prop
  stopped : Bool
  deadlock : Prop
  errs : L → E → Prop
  fairEnabled : F → Prop

/-- What a check reads of a step. -/
structure EdgeObs (Var L P F S : Type) where
  /-- `none` for stuttering -/
  label : Option L
  /-- the temporal step atoms; `none` for stuttering -/
  stepProp : Option P
  /-- the facts of the step invariants that the step check reads: none on a step that
  changes no variable (native: `encoded != frontier state`; TLC:
  `[][UNCHANGED vars \/ P]_vars`) -/
  stepCheck : S → Prop
  /-- the variables that the step changes (fairness, step atoms) -/
  changed : Var → Prop
  /-- the fair instances that the step counts for -/
  taken : F → Prop

/-- The observations of the safety checks only: no fairness and no change. -/
structure SafeNodeObs (O L E : Type) where
  prop : O
  typeOk : Prop
  stopped : Bool
  deadlock : Prop
  errs : L → E → Prop

structure SafeEdgeObs (L S : Type) where
  label : Option L
  stepCheck : S → Prop

def NodeObs.safe {O L E F : Type} (o : NodeObs O L E F) : SafeNodeObs O L E :=
  ⟨o.prop, o.typeOk, o.stopped, o.deadlock, o.errs⟩

def EdgeObs.safe {Var L P F S : Type} (e : EdgeObs Var L P F S) : SafeEdgeObs L S :=
  ⟨e.label, e.stepCheck⟩

def stutterObs {Var L P F S : Type} : EdgeObs Var L P F S :=
  ⟨none, none, fun _ => False, fun _ => False, fun _ => False⟩

/-- The key of a node in the search with view `V`: the view value of a node that is not
stopped, the full node of a stopped node. -/
def key {Var Val W : Type} (V : (Var → Val) → W) (n : Node Var Val) : W ⊕ Node Var Val :=
  match n.2 with
  | true => .inr n
  | false => .inl (V n.1)

namespace Model

variable {Var Val L E O P F A S W : Type} (M : Model Var Val L E O P F A S)

def succ (s : Var → Val) (l : L) : Var → Val :=
  fun v => (M.write s l v).getD (s v)

/-- The value of each action test on the step from `s` to `t`: the guard holds on `s`,
each written variable has the written value, and each variable of the frame (not
written) is unchanged, the hidden ones too. -/
def test (s t : Var → Val) (a : A) : Prop :=
  M.testGuard a s ∧ ∀ v, t v = (M.testWrite a s v).getD (s v)

def stopAfter (s : Var → Val) (l : L) : Bool :=
  !M.cons (M.succ s l) || !M.acons s l (M.succ s l) (M.test s (M.succ s l))

/-- Native's fairness (`liveness/components.rs`, `fairness.rs`): the step `s → t`
counts for instance `c` when it changes an `on` variable and a step of the instance
goes from `s` to exactly `t`. -/
def taken (c : F) (s t : Var → Val) : Prop :=
  (∃ v, M.fairOn c v ∧ s v ≠ t v) ∧
    ∃ l, M.fairInst c l ∧ M.enabled s l ∧ M.err s l = none ∧ M.succ s l = t

def stepObs (s : Var → Val) (l : L) : EdgeObs Var L P F S where
  label := some l
  stepProp := some (M.stepProp s l (M.succ s l) (M.test s (M.succ s l)))
  stepCheck j := (∃ v, s v ≠ M.succ s l v) ∧
    M.stepInv s l (M.succ s l) (M.test s (M.succ s l)) j
  changed v := s v ≠ M.succ s l v
  taken c := M.taken c s (M.succ s l)

def nodeObs (n : Node Var Val) : NodeObs O L E F where
  prop := M.prop n.1
  typeOk := ∀ v, M.ty v (n.1 v)
  stopped := n.2
  deadlock := n.2 = false ∧ ∀ l, ¬ M.enabled n.1 l
  errs l e := n.2 = false ∧ M.enabled n.1 l ∧ M.err n.1 l = some e
  fairEnabled c := n.2 = false ∧
    ∃ l, M.enabled n.1 l ∧ M.err n.1 l = none ∧ M.taken c n.1 (M.succ n.1 l)

/-- A step of a node that is not stopped, or stuttering. A step with an error has no
successor: its error is an observation of the source (`errs`). -/
def Edge (n : Node Var Val) (e : EdgeObs Var L P F S) (n' : Node Var Val) : Prop :=
  (e = stutterObs ∧ n' = n) ∨
    ∃ l, n.2 = false ∧ M.enabled n.1 l ∧ M.err n.1 l = none ∧
      n' = (M.succ n.1 l, M.stopAfter n.1 l) ∧ e = M.stepObs n.1 l

/-- The model without the view. -/
def graph : Graph (Node Var Val) (EdgeObs Var L P F S) (NodeObs O L E F) where
  init n := M.init n.1 ∧ n.2 = !M.cons n.1
  step := M.Edge
  obs := M.nodeObs

/-- The model as the safety checks see it. -/
def safetyGraph : Graph (Node Var Val) (SafeEdgeObs L S) (SafeNodeObs O L E) :=
  M.graph.map EdgeObs.safe NodeObs.safe

/-- An enabled step with no error is a step of the graph of the model.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem edge_step {s : Var → Val} {l : L} (hen : M.enabled s l) (herr : M.err s l = none) :
    M.graph.step (s, false) (M.stepObs s l) (M.succ s l, M.stopAfter s l) :=
  .inr ⟨l, rfl, hen, herr, rfl, rfl⟩

/-- Stuttering is a step of every node.
Test: `proved_safe_views_keep_the_verdicts_of_the_model` in tests/it/native/view_safety.rs (tests/fixtures/view-safety/hidden_write.tal, hidden_seed.tal). -/
theorem edge_stutter (n : Node Var Val) : M.graph.step n stutterObs n :=
  .inl ⟨rfl, rfl⟩

end Model

end Talia.View
