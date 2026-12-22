/-!
# The liveness cycle search without the product in RAM: the graph, folding, trimming, the stacks

The product has cycle
search code (`src/explore/liveness/cycle_search.rs`), including an implicit-product path.
These files prove the algorithm, not its correspondence to that Rust code.
This file holds the graph and
its facts, paths and components, statement F1 (folding), T1 and T2 (trimming) and S1 (the
stacks). `LiveToday.lean` holds today's check, the one-vertex pass and the set-level method;
`LiveRoot.lean` the Couvreur search with the root stack; `LiveLasso.lean` the lasso.

The model:

- A product vertex is a `Nat`. The number `((s * I) + i) * T + q` is not modelled: no statement
  reads it. A bound `n` (= `S * I * T`) is a parameter where a loop needs a finite set
  (`Below n X`).
- An edge (`Edge`) is `(src, dst, facts)`; the facts of an edge (`EF`) are the bits `rc r`,
  `an n`, `tk c`, as functions from the index to `Bool`. The graph (`Gr`) is the finite LIST
  `E` of edges (two edges may join the same pair with other facts), the numbers `R U N C`, the
  vertex facts `fu j v`, `en c v`, `tr n v`, and the strength `strong c` of each fair
  condition; the order of the strong conditions is the order of their numbers.
- Sets of the definitions are predicates `Nat → Prop`; sets of the algorithms are bit sets
  `Nat → Bool`.
- `E'` (`Gr.E'`) is `E` without its self-loops. `sl`, `fold p` give the folded vertex facts of
  `FOLD`: `frc r = fold (rc r)`, `fan n = fold (an n)`, `ftk c = fold (tk c)`.
- `Path E A u w`: a path from `u` to `w` over edges of `E` with every vertex in `A` (length 0
  allowed). `SCC E A v` is the strongly connected component of `v` in the graph restricted
  to `A`; `SC E K` says that `K` is strongly connected (and not empty).

Statements in this file:
- F1 (a) `f1a_scc`, (b) `f1b_cyclic` (with the condition that `K` is strongly connected; the
  original is false: `f1b_original_false`), (c) `f1c_fact`.
- T1: `t1_trimBits` (TRIM_BITS = the largest closed subset), `t1_trimCount` (TRIM_COUNT =
  TRIM_BITS for every `cap ≥ 1`), with `core_closed`, `core_sub`, `core_largest`.
- T2: `t2_cycle` and `t2_singleton` (on the largest closed subset), `t2_trimBits_cycle` and
  `t2_trimBits_singleton` (on TRIM_BITS).
- S1: `s1_lifo`.
-/

set_option linter.unusedSimpArgs false

namespace Talia.LiveSearch

/-! ## 1. The graph and its facts -/

/-- The facts of a product edge: `rc r` (recurring predicate `r`), `an n` (`q_n` of leads-to
clause `n`), `tk c` (fair condition `c` taken). -/
structure EF where
  rc : Nat → Bool
  an : Nat → Bool
  tk : Nat → Bool

/-- A product edge `x = (src(x), dst(x), facts(x))`. -/
structure Edge where
  src : Nat
  dst : Nat
  f : EF

/-- The product graph of one disjunct with its facts. -/
structure Gr where
  E : List Edge
  R : Nat
  U : Nat
  N : Nat
  C : Nat
  /-- `fu j v`: "until `j` is not in old(q), or its right side is". -/
  fu : Nat → Nat → Bool
  /-- `en c v`: ENABLED of fair condition `c` at the state of `v`. -/
  en : Nat → Nat → Bool
  /-- `tr n v`: `p_n` of leads-to clause `n` holds at `v`. -/
  tr : Nat → Nat → Bool
  /-- `strong c`: the strength of fair condition `c` (`false` is weak). -/
  strong : Nat → Bool

/-- `E'` of `FOLD(G)`: the edges of `E` that are not self-loops. -/
def Gr.E' (g : Gr) : List Edge := g.E.filter (fun x => x.src != x.dst)

/-- `sl(v)`: G has a self-loop at `v`. -/
def Gr.sl (g : Gr) (v : Nat) : Bool := g.E.any (fun x => x.src == v && x.dst == v)

/-- The folded fact of a self-loop: some self-loop `x` at `v` with `p(facts(x))`. -/
def Gr.fold (g : Gr) (p : EF → Bool) (v : Nat) : Bool :=
  g.E.any (fun x => x.src == v && x.dst == v && p x.f)

/-- Every vertex of `X` is below `n`. -/
def Below (n : Nat) (X : Nat → Prop) : Prop := ∀ v, X v → v < n

theorem mem_E' {g : Gr} {x : Edge} : x ∈ g.E' ↔ x ∈ g.E ∧ x.src ≠ x.dst := by
  unfold Gr.E'
  rw [List.mem_filter]
  simp [bne_iff_ne]

theorem sl_iff {g : Gr} {v : Nat} : g.sl v = true ↔ ∃ x ∈ g.E, x.src = v ∧ x.dst = v := by
  unfold Gr.sl
  rw [List.any_eq_true]
  simp [Bool.and_eq_true, beq_iff_eq]

theorem fold_iff {g : Gr} {p : EF → Bool} {v : Nat} :
    g.fold p v = true ↔ ∃ x ∈ g.E, x.src = v ∧ x.dst = v ∧ p x.f = true := by
  unfold Gr.fold
  rw [List.any_eq_true]
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-! ## 2. Paths and components -/

/-- One edge of `E` from `u` to `w` with both ends in `A`. -/
def Step (E : List Edge) (A : Nat → Prop) (u w : Nat) : Prop :=
  A u ∧ A w ∧ ∃ x ∈ E, x.src = u ∧ x.dst = w

/-- A path inside `A` over the edges of `E` (length 0 allowed). -/
inductive Path (E : List Edge) (A : Nat → Prop) : Nat → Nat → Prop
  | refl {u : Nat} : A u → Path E A u u
  | step {u v w : Nat} : Step E A u v → Path E A v w → Path E A u w

theorem Path.left {E : List Edge} {A : Nat → Prop} {u w : Nat} (h : Path E A u w) : A u := by
  cases h with
  | refl hu => exact hu
  | step s _ => exact s.1

theorem Path.right {E : List Edge} {A : Nat → Prop} {u w : Nat} (h : Path E A u w) : A w := by
  induction h with
  | refl hu => exact hu
  | step _ _ ih => exact ih

theorem Path.trans {E : List Edge} {A : Nat → Prop} {u v w : Nat} (h1 : Path E A u v)
    (h2 : Path E A v w) : Path E A u w := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact Path.step s (ih h2)

theorem Path.single {E : List Edge} {A : Nat → Prop} {u w : Nat} (s : Step E A u w) :
    Path E A u w :=
  Path.step s (Path.refl s.2.1)

theorem Path.snoc {E : List Edge} {A : Nat → Prop} {u v w : Nat} (h : Path E A u v)
    (s : Step E A v w) : Path E A u w :=
  h.trans (Path.single s)

theorem Step.mono {E F : List Edge} {A B : Nat → Prop} {u w : Nat}
    (hE : ∀ x ∈ E, x ∈ F) (hA : ∀ v, A v → B v) (s : Step E A u w) : Step F B u w := by
  obtain ⟨hu, hw, x, hx, h1, h2⟩ := s
  exact ⟨hA _ hu, hA _ hw, x, hE x hx, h1, h2⟩

theorem Path.mono {E F : List Edge} {A B : Nat → Prop} {u w : Nat}
    (hE : ∀ x ∈ E, x ∈ F) (hA : ∀ v, A v → B v) (h : Path E A u w) : Path F B u w := by
  induction h with
  | refl hu => exact Path.refl (hA _ hu)
  | step s _ ih => exact Path.step (s.mono hE hA) ih

/-- The last edge of a path. -/
theorem Path.last {E : List Edge} {A : Nat → Prop} {u w : Nat} (h : Path E A u w) :
    u = w ∨ ∃ z, Path E A u z ∧ Step E A z w := by
  induction h with
  | refl _ => exact Or.inl rfl
  | step s p ih =>
    rcases ih with h | ⟨z, hz, sz⟩
    · subst h
      exact Or.inr ⟨_, Path.refl s.1, s⟩
    · exact Or.inr ⟨z, Path.step s hz, sz⟩

/-- The first edge of a path. -/
theorem Path.first {E : List Edge} {A : Nat → Prop} {u w : Nat} (h : Path E A u w) :
    u = w ∨ ∃ z, Step E A u z ∧ Path E A z w := by
  cases h with
  | refl _ => exact Or.inl rfl
  | step s p => exact Or.inr ⟨_, s, p⟩

/-- The strongly connected component of `v` in the graph restricted to `A`, as a set. -/
def SCC (E : List Edge) (A : Nat → Prop) (v : Nat) : Nat → Prop :=
  fun w => Path E A v w ∧ Path E A w v

/-- `K` is strongly connected (and not empty). -/
def SC (E : List Edge) (K : Nat → Prop) : Prop :=
  (∃ v, K v) ∧ ∀ u w, K u → K w → Path E K u w

theorem SCC.sub {E : List Edge} {A : Nat → Prop} {v w : Nat} (h : SCC E A v w) : A w :=
  h.1.right

theorem SCC.self {E : List Edge} {A : Nat → Prop} {v : Nat} (hv : A v) : SCC E A v v :=
  ⟨Path.refl hv, Path.refl hv⟩

/-- A path between two members of a component stays in the component. -/
theorem path_in_scc {E : List Edge} {A : Nat → Prop} {v u w : Nat} (h : Path E A u w)
    (hu : SCC E A v u) (hw : SCC E A v w) : Path E (SCC E A v) u w := by
  induction h with
  | refl _ => exact Path.refl hu
  | @step a b c s p ih =>
    have hb : SCC E A v b := ⟨hu.1.snoc s, p.trans hw.2⟩
    exact Path.step ⟨hu, hb, s.2.2⟩ (ih hb hw)

/-- The component of a vertex of `A` is strongly connected. -/
theorem scc_sc {E : List Edge} {A : Nat → Prop} {v : Nat} (hv : A v) : SC E (SCC E A v) :=
  ⟨⟨v, SCC.self hv⟩, fun _ _ hu hw => path_in_scc (hu.2.trans hw.1) hu hw⟩

/-- A path inside `A` whose vertices all lie in `B` (because each lies in the component of its
end) is a path inside `B`. -/
theorem path_restrict {E : List Edge} {A B : Nat → Prop} {u w : Nat} (h : Path E A u w)
    (hback : Path E A w u) (hB : ∀ z, SCC E A u z → B z) : Path E B u w := by
  have hsub : ∀ z, SCC E A u z → SCC E A u z := fun _ hz => hz
  have hw : SCC E A u w := ⟨h, hback⟩
  have hp := path_in_scc h (SCC.self h.left) hw
  exact hp.mono (fun _ hx => hx) (fun z hz => hB z (hsub z hz))

/-! ## 3. Counting the members of a set below a bound -/

open Classical in
/-- The number of members of `P` below `k`. -/
noncomputable def cnt (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt P k + (if P k then 1 else 0)

theorem cnt_mono {P Q : Nat → Prop} (h : ∀ v, P v → Q v) : ∀ k, cnt P k ≤ cnt Q k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    unfold cnt
    by_cases hp : P k
    · rw [if_pos hp, if_pos (h k hp)]
      omega
    · rw [if_neg hp]
      by_cases hq : Q k
      · rw [if_pos hq]; omega
      · rw [if_neg hq]; omega

theorem cnt_lt {P Q : Nat → Prop} (h : ∀ v, P v → Q v) :
    ∀ k, (∃ v, v < k ∧ Q v ∧ ¬ P v) → cnt P k < cnt Q k := by
  intro k
  induction k with
  | zero => intro ⟨_, hv, _⟩; exact absurd hv (Nat.not_lt_zero _)
  | succ k ih =>
    intro ⟨v, hv, hq, hp⟩
    unfold cnt
    by_cases hvk : v = k
    · subst hvk
      rw [if_neg hp, if_pos hq]
      have := cnt_mono h v
      omega
    · have hlt := ih ⟨v, by omega, hq, hp⟩
      by_cases hpk : P k
      · rw [if_pos hpk, if_pos (h k hpk)]
        omega
      · rw [if_neg hpk]
        by_cases hqk : Q k
        · rw [if_pos hqk]; omega
        · rw [if_neg hqk]; omega

/-- A strictly smaller subset of a set below `n` has fewer members below `n`. -/
theorem cnt_lt_of_sub {n : Nat} {P Q : Nat → Prop} (hQ : Below n Q) (h : ∀ v, P v → Q v)
    {v : Nat} (hq : Q v) (hp : ¬ P v) : cnt P n < cnt Q n :=
  cnt_lt h n ⟨v, hQ v hq, hq, hp⟩

/-! ## 4. F1: folding loses no cycle -/

/-- A step over `E` is a step over `E'` or stays at its vertex. -/
theorem step_fold {g : Gr} {A : Nat → Prop} {u w : Nat} (s : Step g.E A u w) :
    u = w ∨ Step g.E' A u w := by
  obtain ⟨hu, hw, x, hx, h1, h2⟩ := s
  by_cases hne : x.src = x.dst
  · exact Or.inl (h1 ▸ h2 ▸ hne)
  · exact Or.inr ⟨hu, hw, x, mem_E'.mpr ⟨hx, hne⟩, h1, h2⟩

theorem E'_sub {g : Gr} : ∀ x ∈ g.E', x ∈ g.E := fun _ hx => (mem_E'.mp hx).1

/-- Paths of G and of G' inside `A` are the same relation. -/
theorem path_fold {g : Gr} {A : Nat → Prop} {u w : Nat} :
    Path g.E A u w ↔ Path g.E' A u w := by
  constructor
  · intro h
    induction h with
    | refl hu => exact Path.refl hu
    | step s _ ih =>
      rcases step_fold s with he | s'
      · exact he ▸ ih
      · exact Path.step s' ih
  · exact Path.mono E'_sub (fun _ h => h)

/-- F1 (a). "For every vertex set K: (a) the SCCs of G restricted to K and of G' restricted to K
are the same sets." -/
theorem f1a_scc (g : Gr) (K : Nat → Prop) (v w : Nat) : SCC g.E K v w ↔ SCC g.E' K v w := by
  unfold SCC
  rw [path_fold, path_fold]

theorem sc_fold {g : Gr} {K : Nat → Prop} : SC g.E K ↔ SC g.E' K := by
  unfold SC
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun u w hu hw => path_fold.mp (h2 u w hu hw)⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun u w hu hw => path_fold.mpr (h2 u w hu hw)⟩

/-- `|K| >= 2`. -/
def Two (K : Nat → Prop) : Prop := ∃ u w, K u ∧ K w ∧ u ≠ w

/-- `cyclic(K) := |K| >= 2, or internal(K) has a self-loop`. -/
def cyclic (g : Gr) (K : Nat → Prop) : Prop :=
  Two K ∨ ∃ x ∈ g.E, x.src = x.dst ∧ K x.src

/-- F1 (b), CORRECTED. The original "for every vertex set K: cyclic(K) in G iff (|K| >= 2 and K is
strongly connected in G') or (K = {v} and sl(v))" is false (`f1b_original_false`); it holds when
K is strongly connected in G (an SCC, the only sets on which TODAY and `decide` read it). -/
theorem f1b_cyclic (g : Gr) (K : Nat → Prop) (hK : SC g.E K) :
    cyclic g K ↔ (Two K ∧ SC g.E' K) ∨ (∃ v, (∀ w, K w ↔ w = v) ∧ g.sl v = true) := by
  constructor
  · intro h
    by_cases h2 : Two K
    · exact Or.inl ⟨h2, sc_fold.mp hK⟩
    · rcases h with h | ⟨x, hx, hl, hk⟩
      · exact absurd h h2
      · refine Or.inr ⟨x.src, fun w => ⟨fun hw => ?_, fun hw => hw ▸ hk⟩,
          sl_iff.mpr ⟨x, hx, rfl, hl.symm⟩⟩
        exact Classical.byContradiction (fun hne => h2 ⟨w, x.src, hw, hk, hne⟩)
  · intro h
    rcases h with ⟨h2, _⟩ | ⟨v, hv, hs⟩
    · exact Or.inl h2
    · obtain ⟨x, hx, h1, h2⟩ := sl_iff.mp hs
      exact Or.inr ⟨x, hx, h1.trans h2.symm, (hv _).mpr h1⟩

/-- The original F1 (b) is false for an arbitrary set: on `K = {0, 1}` with no edge, `cyclic(K)`
holds (`|K| >= 2`), but K is not strongly connected in G' and is not a singleton. -/
theorem f1b_original_false :
    ¬ ∀ (g : Gr) (K : Nat → Prop), cyclic g K ↔
      (Two K ∧ SC g.E' K) ∨ (∃ v, (∀ w, K w ↔ w = v) ∧ g.sl v = true) := by
  intro h
  let g : Gr := ⟨[], 0, 0, 0, 0, fun _ _ => false, fun _ _ => false, fun _ _ => false,
    fun _ => false⟩
  let K : Nat → Prop := fun w => w = 0 ∨ w = 1
  have hc : cyclic g K := Or.inl ⟨0, 1, Or.inl rfl, Or.inr rfl, by decide⟩
  rcases (h g K).mp hc with ⟨_, _, hsc⟩ | ⟨v, hv, _⟩
  · have hp := hsc 0 1 (Or.inl rfl) (Or.inr rfl)
    rcases hp.first with h01 | ⟨_, ⟨_, _, x, hx, _⟩, _⟩
    · exact absurd h01 (by decide)
    · have : g.E' = [] := rfl
      rw [this] at hx
      exact absurd hx (List.not_mem_nil)
  · have h0 := (hv 0).mp (Or.inl rfl)
    have h1 := (hv 1).mp (Or.inr rfl)
    omega

/-- `some x in internal_G(K) with p(facts(x))` for the edges of `E`. -/
def HasE (E : List Edge) (K : Nat → Prop) (p : EF → Bool) : Prop :=
  ∃ x ∈ E, K x.src ∧ K x.dst ∧ p x.f = true

/-- F1 (c). "For each fact f of an edge, 'some x in internal_G(K) with f(x)' iff 'some x in
internal_G'(K) with f(x), or some v in K with the folded f(v)'." Proved for every predicate `p` on
the facts of an edge (each `rc r`, `an n`, `tk c` is one), for every set `K`. -/
theorem f1c_fact (g : Gr) (K : Nat → Prop) (p : EF → Bool) :
    HasE g.E K p ↔ HasE g.E' K p ∨ ∃ v, K v ∧ g.fold p v = true := by
  constructor
  · intro ⟨x, hx, h1, h2, hp⟩
    by_cases hne : x.src = x.dst
    · exact Or.inr ⟨x.src, h1, fold_iff.mpr ⟨x, hx, rfl, hne.symm, hp⟩⟩
    · exact Or.inl ⟨x, mem_E'.mpr ⟨hx, hne⟩, h1, h2, hp⟩
  · intro h
    rcases h with ⟨x, hx, h1, h2, hp⟩ | ⟨v, hv, hf⟩
    · exact ⟨x, E'_sub x hx, h1, h2, hp⟩
    · obtain ⟨x, hx, e1, e2, hp⟩ := fold_iff.mp hf
      exact ⟨x, hx, e1 ▸ hv, e2 ▸ hv, hp⟩

/-! ## 5. Trimming: the largest closed subset (T1, T2) -/

/-- Every vertex of `Y` has a predecessor and a successor in `Y` over `E'`. -/
def Closed (E : List Edge) (Y : Nat → Prop) : Prop :=
  ∀ v, Y v → (∃ x ∈ E, x.dst = v ∧ Y x.src) ∧ (∃ x ∈ E, x.src = v ∧ Y x.dst)

/-- The largest closed subset of `X`: the union of all closed subsets. -/
def Core (E : List Edge) (X : Nat → Prop) : Nat → Prop :=
  fun v => ∃ Y : Nat → Prop, (∀ u, Y u → X u) ∧ Closed E Y ∧ Y v

theorem core_sub {E : List Edge} {X : Nat → Prop} : ∀ v, Core E X v → X v :=
  fun v ⟨_, hY, _, hv⟩ => hY v hv

theorem core_closed {E : List Edge} {X : Nat → Prop} : Closed E (Core E X) := by
  intro v ⟨Y, hY, hc, hv⟩
  obtain ⟨⟨x, hx, hd, hs⟩, ⟨y, hy, hs', hd'⟩⟩ := hc v hv
  exact ⟨⟨x, hx, hd, Y, hY, hc, hs⟩, ⟨y, hy, hs', Y, hY, hc, hd'⟩⟩

theorem core_largest {E : List Edge} {X Y : Nat → Prop} (hY : ∀ u, Y u → X u)
    (hc : Closed E Y) : ∀ v, Y v → Core E X v :=
  fun _ hv => ⟨Y, hY, hc, hv⟩

/-- A set between the core of `X` and `X` has the same core. -/
theorem core_between {E : List Edge} {X Y : Nat → Prop} (h1 : ∀ v, Core E X v → Y v)
    (h2 : ∀ v, Y v → X v) (v : Nat) : Core E Y v ↔ Core E X v := by
  constructor
  · intro ⟨Z, hZ, hc, hv⟩
    exact ⟨Z, fun u hu => h2 u (hZ u hu), hc, hv⟩
  · intro hv
    exact core_largest h1 core_closed v hv

/-- `v` lies on a cycle of G' inside `X`: an edge of `E'` from `v` and a path back. -/
def OnCycle (g : Gr) (X : Nat → Prop) (v : Nat) : Prop :=
  ∃ w, Step g.E' X v w ∧ Path g.E' X w v

/-- T2 (on the largest closed subset). "Every vertex of X that lies on a cycle of G' inside X (a
cycle of length >= 2 of G) is in TRIM_BITS(X)." -/
theorem t2_cycle (g : Gr) (X : Nat → Prop) (v : Nat) (h : OnCycle g X v) :
    Core g.E' X v := by
  refine core_largest (Y := OnCycle g X) (fun u ⟨_, s, _⟩ => s.1) ?_ v h
  intro u ⟨w, s0, p⟩
  obtain ⟨hu, hw, x, hx, h1, h2⟩ := s0
  have s : Step g.E' X u w := ⟨hu, hw, x, hx, h1, h2⟩
  constructor
  · rcases p.last with he | ⟨z, pz, sz⟩
    · refine ⟨x, hx, h2.trans he, ?_⟩
      rw [h1]
      exact ⟨w, s, p⟩
    · obtain ⟨hz, _, y, hy, y1, y2⟩ := sz
      refine ⟨y, hy, y2, ?_⟩
      rw [y1]
      exact ⟨u, ⟨hz, hu, y, hy, y1, y2⟩, Path.step s pz⟩
  · refine ⟨x, hx, h1, ?_⟩
    rw [h2]
    rcases p.first with he | ⟨z, sz, pz⟩
    · subst he
      exact ⟨w, s, Path.refl hw⟩
    · exact ⟨z, sz, pz.trans (Path.single s)⟩

/-- T2, second form (on the largest closed subset). "A vertex of X \ TRIM_BITS(X) is a singleton
SCC of G restricted to X." -/
theorem t2_singleton (g : Gr) (X : Nat → Prop) (v : Nat) (hn : ¬ Core g.E' X v) :
    ∀ w, SCC g.E X v w → w = v := by
  intro w ⟨h1, h2⟩
  apply Classical.byContradiction
  intro hne
  have p1 := path_fold.mp h1
  have p2 := path_fold.mp h2
  rcases p1.first with he | ⟨z, sz, pz⟩
  · exact hne he.symm
  · exact hn (t2_cycle g X v ⟨z, sz, pz.trans p2⟩)

/-- A vertex of the core: its whole component in `X` is in the core. -/
theorem core_scc {g : Gr} {X : Nat → Prop} {v : Nat} (hv : Core g.E' X v) :
    ∀ w, SCC g.E X v w → Core g.E' X w := by
  intro w hw
  by_cases he : w = v
  · exact he ▸ hv
  · have p1 := path_fold.mp hw.1
    have p2 := path_fold.mp hw.2
    rcases p2.first with h | ⟨z, sz, pz⟩
    · exact absurd h he
    · exact t2_cycle g X w ⟨z, sz, pz.trans p1⟩

/-- A vertex of the core: its component in `X` and in the core are the same set. -/
theorem scc_core {g : Gr} {X : Nat → Prop} {v : Nat} (hv : Core g.E' X v) (w : Nat) :
    SCC g.E (Core g.E' X) v w ↔ SCC g.E X v w := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1.mono (fun _ h => h) core_sub, h2.mono (fun _ h => h) core_sub⟩
  · intro hw
    have hB : ∀ z, SCC g.E X v z → Core g.E' X z := core_scc hv
    refine ⟨path_restrict hw.1 hw.2 hB, path_restrict hw.2 hw.1 ?_⟩
    intro z hz
    exact hB z ⟨hw.1.trans hz.1, hz.2.trans hw.2⟩

/-! ### TRIM_BITS -/

/-- One pass of TRIM_BITS: `X' := { v in X : some x in E' with dst(x) = v and src(x) in X }
intersect { v in X : some x in E' with src(x) = v and dst(x) in X }`. -/
def trimStep (E : List Edge) (X : Nat → Bool) : Nat → Bool := fun v =>
  X v && E.any (fun x => x.dst == v && X x.src) && E.any (fun x => x.src == v && X x.dst)

/-- TRIM_BITS with fuel: `repeat X' := ...; if X' = X: return X; X := X'`. `X' = X` is tested on
the vertices below `n` (the sets are bit sets over `S * I * T` bits). -/
def trimBitsF (E : List Edge) (n : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, X => X
  | k + 1, X =>
    if (List.range n).all (fun v => trimStep E X v == X v) then X
    else trimBitsF E n k (trimStep E X)

/-- TRIM_BITS(X) on bit sets over the vertices below `n`: `n + 1` passes are enough
(`t1_trimBits`). -/
def trimBits (E : List Edge) (n : Nat) (X : Nat → Bool) : Nat → Bool := trimBitsF E n (n + 1) X

theorem trimStep_iff {E : List Edge} {X : Nat → Bool} {v : Nat} :
    trimStep E X v = true ↔ X v = true ∧ (∃ x ∈ E, x.dst = v ∧ X x.src = true) ∧
      (∃ x ∈ E, x.src = v ∧ X x.dst = true) := by
  unfold trimStep
  simp [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, and_assoc]

theorem core_trimStep {E : List Edge} {X : Nat → Bool} (v : Nat) :
    Core E (fun u => trimStep E X u = true) v ↔ Core E (fun u => X u = true) v := by
  apply core_between
  · intro u hu
    have hX := core_sub u hu
    obtain ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩ := core_closed u hu
    exact trimStep_iff.mpr ⟨hX, ⟨x, hx, h1, core_sub _ h2⟩, ⟨y, hy, h3, core_sub _ h4⟩⟩
  · exact fun u hu => (trimStep_iff.mp hu).1

theorem trimBitsF_spec {E : List Edge} {n : Nat} :
    ∀ k (X : Nat → Bool), Below n (fun v => X v = true) → cnt (fun v => X v = true) n < k →
      ∀ v, trimBitsF E n k X v = true ↔ Core E (fun u => X u = true) v := by
  intro k
  induction k with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro X hB hc v
    unfold trimBitsF
    by_cases hfix : (List.range n).all (fun v => trimStep E X v == X v) = true
    · rw [if_pos hfix]
      have heq : ∀ u, trimStep E X u = X u := by
        intro u
        by_cases hu : u < n
        · have := (List.all_eq_true.mp hfix) u (List.mem_range.mpr hu)
          exact beq_iff_eq.mp this
        · have hX : X u = false := by
            cases hx : X u
            · rfl
            · exact absurd (hB u hx) hu
          rw [hX]
          unfold trimStep
          rw [hX]
          rfl
      constructor
      · intro hv
        refine core_largest (Y := fun u => X u = true) (fun _ h => h) ?_ v hv
        intro u hu
        rw [← heq u] at hu
        obtain ⟨_, h1, h2⟩ := trimStep_iff.mp hu
        exact ⟨h1, h2⟩
      · exact core_sub v
    · rw [if_neg hfix]
      have hsub : ∀ u, trimStep E X u = true → X u = true :=
        fun u hu => (trimStep_iff.mp hu).1
      obtain ⟨u, hu, hne⟩ : ∃ u, u < n ∧ trimStep E X u ≠ X u := by
        apply Classical.byContradiction
        intro hno
        apply hfix
        apply List.all_eq_true.mpr
        intro u hu
        apply beq_iff_eq.mpr
        apply Classical.byContradiction
        intro hne
        exact hno ⟨u, List.mem_range.mp hu, hne⟩
      have hXu : X u = true := by
        cases hx : X u
        · rw [hx] at hne
          have : trimStep E X u = true := by
            cases h : trimStep E X u
            · exact absurd h hne
            · rfl
          exact absurd (hsub u this) (by rw [hx]; decide)
        · rfl
      have hTu : ¬ trimStep E X u = true := by
        intro h
        rw [h, hXu] at hne
        exact hne rfl
      have hlt := cnt_lt_of_sub hB hsub hXu hTu
      rw [ih (trimStep E X) (fun w hw => hB w (hsub w hw)) (by omega) v]
      exact core_trimStep v

/-- T1, first half. "TRIM_BITS(X) ... equals the largest subset Y of X in which every vertex has a
predecessor and a successor in Y over E'." For every bit set `X` below `n`. -/
theorem t1_trimBits (g : Gr) (n : Nat) (X : Nat → Bool) (hB : Below n (fun v => X v = true))
    (v : Nat) : trimBits g.E' n X v = true ↔ Core g.E' (fun u => X u = true) v := by
  unfold trimBits
  have : cnt (fun v => X v = true) n ≤ n := by
    have h := cnt_mono (P := fun v => X v = true) (Q := fun v => v < n) (fun u hu => hB u hu) n
    have h2 : ∀ k, cnt (fun v => v < n) k ≤ k := by
      intro k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        unfold cnt
        split <;> omega
    exact Nat.le_trans h (h2 n)
  exact trimBitsF_spec (n + 1) X hB (by omega) v

/-- T2 on TRIM_BITS: "Every vertex of X that lies on a cycle of G' inside X (a cycle of length
>= 2 of G) is in TRIM_BITS(X)." -/
theorem t2_trimBits_cycle (g : Gr) (n : Nat) (X : Nat → Bool)
    (hB : Below n (fun v => X v = true)) (v : Nat) (h : OnCycle g (fun u => X u = true) v) :
    trimBits g.E' n X v = true :=
  (t1_trimBits g n X hB v).mpr (t2_cycle g _ v h)

/-- T2 on TRIM_BITS, second form: "a vertex of X \ TRIM_BITS(X) is a singleton SCC of G restricted
to X." -/
theorem t2_trimBits_singleton (g : Gr) (n : Nat) (X : Nat → Bool)
    (hB : Below n (fun v => X v = true)) (v : Nat) (hn : trimBits g.E' n X v = false) :
    ∀ w, SCC g.E (fun u => X u = true) v w → w = v := by
  apply t2_singleton
  intro hc
  rw [(t1_trimBits g n X hB v).mpr hc] at hn
  exact Bool.noConfusion hn

/-! ### TRIM_COUNT -/

/-- The in-degree of `v` from `X` over `E` (counted with repeated edges). -/
def indeg (E : List Edge) (X : Nat → Bool) (v : Nat) : Nat :=
  (E.filter (fun x => x.dst == v && X x.src)).length

/-- One decrement of a round: `for x in E' with src(x) in Z and dst(x) in X: if cnt(dst(x)) < cap:
cnt(dst(x)) -= 1`, with `X` the set after the removal of `Z`. -/
def decr (cap : Nat) (Z X : Nat → Bool) (c : Nat → Nat) (x : Edge) : Nat → Nat :=
  if Z x.src && X x.dst && decide (c x.dst < cap) then
    fun v => if v = x.dst then c v - 1 else c v
  else c

/-- The rounds of TRIM_COUNT with fuel: `Z := { v in X : cnt(v) = 0 }; if Z = {}: break;
X := X \ Z; for x in E' ...`. `Z = {}` is tested on the vertices below `n`. -/
def rounds (E : List Edge) (n cap : Nat) : Nat → (Nat → Bool) → (Nat → Nat) → (Nat → Bool)
  | 0, X, _ => X
  | k + 1, X, c =>
    if (List.range n).all (fun v => !(X v && c v == 0)) then X
    else
      rounds E n cap k (fun v => X v && !(X v && c v == 0))
        (E.foldl (decr cap (fun v => X v && c v == 0) (fun v => X v && !(X v && c v == 0))) c)

/-- TRIM_COUNT(X, cap): `cnt(v) := min(cap, |{ x in E' : dst(x) = v, src(x) in X }|)`, the rounds,
then `return TRIM_BITS(X)`. -/
def trimCount (E : List Edge) (n cap : Nat) (X : Nat → Bool) : Nat → Bool :=
  trimBits E n (rounds E n cap (n + 1) X (fun v => min cap (indeg E X v)))

/-- The filter length splits over two disjoint conditions. -/
theorem length_filter_or {l : List Edge} {p q : Edge → Bool}
    (h : ∀ x, ¬ (p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]
    · omega
    · omega
    · exact absurd ⟨hp, hq⟩ (h a)

/-- The fold of the decrements at one vertex `v` of the new set. -/
theorem fold_decr_at (cap : Nat) (Z X : Nat → Bool) (v : Nat) (hv : X v = true) :
    ∀ (l : List Edge) (c : Nat → Nat),
      (c v = cap → (l.foldl (decr cap Z X) c) v = cap) ∧
      (c v < cap → (l.filter (fun x => x.dst == v && Z x.src)).length ≤ c v →
        (l.foldl (decr cap Z X) c) v = c v - (l.filter (fun x => x.dst == v && Z x.src)).length) := by
  intro l
  induction l with
  | nil => intro c; exact ⟨id, fun _ _ => by simp⟩
  | cons x l ih =>
    intro c
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hd : x.dst = v
    · subst hd
      by_cases hz : Z x.src = true
      · constructor
        · intro hc
          have hdc : decr cap Z X c x = c := by
            unfold decr
            have : decide (c x.dst < cap) = false := by simp [hc]
            simp [this]
          rw [hdc]
          exact (ih c).1 hc
        · intro hc hle
          have hdc : decr cap Z X c x = fun u => if u = x.dst then c u - 1 else c u := by
            unfold decr
            simp [hz, hv, hc]
          have hcond : (x.dst == x.dst && Z x.src) = true := by simp [hz]
          rw [if_pos hcond] at hle ⊢
          simp only [List.length_cons] at hle ⊢
          rw [hdc]
          have e1 : (if x.dst = x.dst then c x.dst - 1 else c x.dst) = c x.dst - 1 := if_pos rfl
          have := (ih (fun u => if u = x.dst then c u - 1 else c u)).2
            (by show (if x.dst = x.dst then c x.dst - 1 else c x.dst) < cap; rw [e1]; omega)
            (by show _ ≤ (if x.dst = x.dst then c x.dst - 1 else c x.dst); rw [e1]; omega)
          rw [this]
          show (if x.dst = x.dst then c x.dst - 1 else c x.dst) - _ = _
          rw [e1]
          omega
      · have hdc : decr cap Z X c x = c := by
          unfold decr
          have : Z x.src = false := by cases h : Z x.src <;> simp_all
          simp [this]
        have hcond : ¬ (x.dst == x.dst && Z x.src) = true := by simp [hz]
        rw [hdc, if_neg hcond]
        exact ih c
    · have hcond : ¬ (x.dst == v && Z x.src) = true := by simp [hd]
      rw [if_neg hcond]
      have hval : (decr cap Z X c x) v = c v := by
        unfold decr
        split
        · simp [Ne.symm hd]
        · rfl
      constructor
      · intro hc
        have := (ih (decr cap Z X c x)).1 (by rw [hval]; exact hc)
        exact this
      · intro hc hle
        have := (ih (decr cap Z X c x)).2 (by rw [hval]; exact hc) (by rw [hval]; exact hle)
        rw [this, hval]

/-- The invariant of the rounds: the core of the original set is kept, the set only shrinks,
and each counter of a member is `cap` or its exact in-degree. -/
def RInv (E : List Edge) (n cap : Nat) (X0 X : Nat → Bool) (c : Nat → Nat) : Prop :=
  Below n (fun v => X v = true) ∧ (∀ v, X v = true → X0 v = true) ∧
  (∀ v, Core E (fun u => X0 u = true) v → X v = true) ∧
  (∀ v, X v = true → c v = cap ∨ (c v < cap ∧ c v = indeg E X v))

theorem bool_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- One round keeps the invariant. -/
theorem rinv_step {E : List Edge} {n cap : Nat} {X0 X : Nat → Bool} {c : Nat → Nat}
    (hcap : 1 ≤ cap) (hI : RInv E n cap X0 X c) (Z X' : Nat → Bool)
    (hX' : ∀ v, X' v = true ↔ X v = true ∧ ¬ c v = 0)
    (hZ : ∀ v, Z v = true ↔ X v = true ∧ c v = 0) :
    RInv E n cap X0 X' (E.foldl (decr cap Z X') c) := by
  obtain ⟨hB, hsub, hcore, hcnt⟩ := hI
  have hxz : ∀ u, X u = (X' u || Z u) := by
    intro u
    apply bool_iff
    rw [Bool.or_eq_true, hX', hZ]
    constructor
    · intro h
      by_cases h0 : c u = 0
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, h0⟩
    · intro h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  refine ⟨fun v hv => hB v ((hX' v).mp hv).1, fun v hv => hsub v ((hX' v).mp hv).1, ?_, ?_⟩
  · intro v hv
    refine (hX' v).mpr ⟨hcore v hv, ?_⟩
    intro h0
    have hXv := hcore v hv
    rcases hcnt v hXv with hc | ⟨_, hc⟩
    · omega
    · obtain ⟨⟨x, hx, hd, hs⟩, _⟩ := core_closed v hv
      have : 0 < indeg E X v := by
        unfold indeg
        apply List.length_pos_of_mem (a := x)
        rw [List.mem_filter]
        exact ⟨hx, by simp [hd, hcore _ hs]⟩
      omega
  · intro v hv
    have hXv := ((hX' v).mp hv).1
    have fd := fold_decr_at cap Z X' v hv E c
    rcases hcnt v hXv with hc | ⟨hlt, hc⟩
    · exact Or.inl (fd.1 hc)
    · have hsplit : indeg E X v = indeg E X' v +
          (E.filter (fun x => x.dst == v && Z x.src)).length := by
        unfold indeg
        rw [← length_filter_or]
        · congr 1
          apply List.filter_congr
          intro x _
          rw [hxz x.src]
          cases (x.dst == v) <;> cases X' x.src <;> cases Z x.src <;> rfl
        · intro x ⟨h1, h2⟩
          simp only [Bool.and_eq_true] at h1 h2
          have := (hX' x.src).mp h1.2
          have := (hZ x.src).mp h2.2
          omega
      have hle : (E.filter (fun x => x.dst == v && Z x.src)).length ≤ c v := by
        rw [hc, hsplit]; omega
      have e := fd.2 hlt hle
      refine Or.inr ⟨?_, ?_⟩
      · rw [e]; omega
      · rw [e, hc, hsplit]; omega

theorem rounds_spec (E : List Edge) (n cap : Nat) (hcap : 1 ≤ cap) (X0 : Nat → Bool) :
    ∀ k X c, RInv E n cap X0 X c →
      Below n (fun v => rounds E n cap k X c v = true) ∧
      (∀ v, rounds E n cap k X c v = true → X0 v = true) ∧
      (∀ v, Core E (fun u => X0 u = true) v → rounds E n cap k X c v = true) := by
  intro k
  induction k with
  | zero => intro X c ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
  | succ k ih =>
    intro X c hI
    unfold rounds
    split
    · exact ⟨hI.1, hI.2.1, hI.2.2.1⟩
    · apply ih
      apply rinv_step hcap hI
      · intro v
        cases X v <;> cases hc : (c v == 0) <;> simp_all
      · intro v
        cases X v <;> simp

/-- T1, second half. "TRIM_BITS(X) = TRIM_COUNT(X, cap) for every X and every cap >= 1." For
every bit set `X` below `n`; the rounds keep every vertex of the core and remove only vertices of
`X`, so TRIM_BITS after them gives the same set. With `cap = 0` the statement is false: every
counter is 0 and the first round removes all of `X`. -/
theorem t1_trimCount (g : Gr) (n cap : Nat) (hcap : 1 ≤ cap) (X : Nat → Bool)
    (hB : Below n (fun v => X v = true)) (v : Nat) :
    trimCount g.E' n cap X v = trimBits g.E' n X v := by
  have hI : RInv g.E' n cap X X (fun v => min cap (indeg g.E' X v)) := by
    refine ⟨hB, fun _ h => h, fun v hv => core_sub v hv, fun v _ => ?_⟩
    by_cases h : cap ≤ indeg g.E' X v
    · left; exact Nat.min_eq_left h
    · right
      show min cap (indeg g.E' X v) < cap ∧ min cap (indeg g.E' X v) = indeg g.E' X v
      rw [Nat.min_eq_right (by omega)]; exact ⟨by omega, rfl⟩
  obtain ⟨r1, r2, r3⟩ := rounds_spec g.E' n cap hcap X (n + 1) X _ hI
  unfold trimCount
  have e1 := t1_trimBits g n _ r1 v
  have e2 := t1_trimBits g n X hB v
  have e3 := core_between (E := g.E') r3 r2 v
  cases h1 : trimBits g.E' n (rounds g.E' n cap (n + 1) X fun v => min cap (indeg g.E' X v)) v <;>
    cases h2 : trimBits g.E' n X v
  · rfl
  · rw [h1] at e1; rw [h2] at e2
    exact absurd (e1.mpr (e3.mpr (e2.mp rfl))) (by decide)
  · rw [h1] at e1; rw [h2] at e2
    exact absurd (e2.mpr (e3.mp (e1.mp rfl))) (by decide)
  · rfl

/-! ## 6. S1: a stack with its top in RAM and its older entries in a second sequence -/

/-- A stack of `VS`, `RS` or `CS`: `ram` holds the newest entries (the head is the top), `disk`
the older ones (the head is the newest of them). -/
structure Spill (α : Type) where
  ram : List α
  disk : List α

/-- The entries in stack order, the top first. -/
def Spill.items {α : Type} (s : Spill α) : List α := s.ram ++ s.disk

/-- push: the entry goes on top of the RAM part; when the RAM part passes `B` entries, its oldest
`k` entries (at least one, at most all) move, in order, to the second sequence. -/
def Spill.push {α : Type} (B k : Nat) (s : Spill α) (x : α) : Spill α :=
  if B < s.ram.length + 1 then
    ⟨(x :: s.ram).take (s.ram.length + 1 - max 1 (min k (s.ram.length + 1))),
      (x :: s.ram).drop (s.ram.length + 1 - max 1 (min k (s.ram.length + 1))) ++ s.disk⟩
  else ⟨x :: s.ram, s.disk⟩

/-- pop: when the RAM part is empty, the newest `k` entries of the second sequence (at least one)
move back in order; then the top of the RAM part is returned. -/
def Spill.pop {α : Type} (k : Nat) (s : Spill α) : Option α × Spill α :=
  let s' : Spill α := match s.ram with
    | [] => ⟨s.disk.take (max 1 k), s.disk.drop (max 1 k)⟩
    | _ :: _ => s
  match s'.ram with
  | [] => (none, s')
  | x :: r => (some x, ⟨r, s'.disk⟩)

/-- An operation: a push of an entry or a pop, each with its amount of entries to move. -/
inductive Op (α : Type)
  | push (x : α) (k : Nat)
  | pop (k : Nat)

/-- The results of the pops of a sequence of operations on a spilled stack. -/
def runSpill {α : Type} (B : Nat) : Spill α → List (Op α) → List (Option α)
  | _, [] => []
  | s, .push x k :: ops => runSpill B (s.push B k x) ops
  | s, .pop k :: ops => (s.pop k).1 :: runSpill B (s.pop k).2 ops

/-- The results of the pops of the same sequence on a plain list stack. -/
def runStack {α : Type} : List α → List (Op α) → List (Option α)
  | _, [] => []
  | s, .push x _ :: ops => runStack (x :: s) ops
  | s, .pop _ :: ops => s.head? :: runStack s.tail ops

theorem push_items {α : Type} (B k : Nat) (s : Spill α) (x : α) :
    (s.push B k x).items = x :: s.items := by
  unfold Spill.push Spill.items
  split
  · show List.take _ (x :: s.ram) ++ (List.drop _ (x :: s.ram) ++ s.disk) = x :: (s.ram ++ s.disk)
    rw [← List.append_assoc, List.take_append_drop]
    rfl
  · rfl

theorem pop_items {α : Type} (k : Nat) (s : Spill α) :
    (s.pop k).1 = s.items.head? ∧ (s.pop k).2.items = s.items.tail := by
  obtain ⟨ram, disk⟩ := s
  unfold Spill.pop Spill.items
  cases ram with
  | nil =>
    cases disk with
    | nil => simp
    | cons y ys =>
      have : max 1 k = (max 1 k - 1) + 1 := by omega
      simp only
      rw [this]
      simp [List.take_succ_cons, List.drop_succ_cons, List.take_append_drop]
  | cons y ys => simp

/-- S1. "LIFO with any budget: for a stack whose top B >= 1 entries are in RAM and whose older
entries are in a second sequence (moved in order when the RAM part passes B, and moved back in
order when it is empty), every pop returns the last pushed entry that was not popped, for every
sequence of pushes and pops." For every `B` (also 0) and every choice of the amounts moved: the
results of the pops are those of a plain stack. -/
theorem s1_lifo {α : Type} (B : Nat) :
    ∀ (ops : List (Op α)) (s : Spill α), runSpill B s ops = runStack s.items ops := by
  intro ops
  induction ops with
  | nil => intro s; rfl
  | cons op ops ih =>
    intro s
    cases op with
    | push x k =>
      simp only [runSpill, runStack]
      rw [ih, push_items]
    | pop k =>
      simp only [runSpill, runStack]
      rw [ih, (pop_items k s).1, (pop_items k s).2]

end Talia.LiveSearch
