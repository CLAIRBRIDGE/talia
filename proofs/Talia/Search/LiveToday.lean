import Talia.Search.LiveSearch

/-!
# The liveness cycle search: today's check, the one-vertex pass, `decide`, the set-level method

This file holds today's check (the reference), the one-vertex pass, `decide` of the Couvreur search,
and the statements O1, O2, C3 and M. The graph model is that of `LiveSearch.lean`.

The model of TODAY:
- `turn g K` is one turn of the loop body of TODAY on a component `K`, with its conditions in
  the order of the check: not cyclic, a recurring bit missing, an until bit missing (reject); an
  unanswered clause with a trigger in `K` (refine to `{ v in K : no n in unans(K) with tr[n](v) }`);
  a weak condition not taken and enabled everywhere (reject); the first strong condition (in
  number order) not taken and enabled somewhere (refine to `{ v in K : not en[c](v) }`);
  then ACC when `unans(K)` is empty, else DEF.
- The queue of TODAY is modelled per vertex: `Today g A v o` (an inductive relation) gives the
  outcome `o` (`none`, `acc`, `dfr`) of the turn that settles the component of `v`: `v` not in
  `A` gives `none`; else the turn of `SCC(A, v)` gives the outcome, or a refinement to `K'` and
  then `Today g K' v o`. A vertex `v` is in a component of ACC_ref exactly when
  `Today g A v .acc`, and DEF_ref is not empty exactly when some vertex has `Today g A v .dfr`.
  The order of the queue and the list form of ACC and DEF are not modelled: each turn reads only
  its own component, so the order does not change the sets. `today_det` proves that the outcome
  is unique and `today_total` that it exists (the refinements end) for every `A` below `n`.

Statements in this file:
- O1: `o1_one`. O2: `o2_acc1` (ACC1 is a subset of the union of REF.ACC) and `o2_pass` (the same
  for a vertex of DEF1: its component in REF is in ACC or in DEF).
- C3: `c3_decide` (decide makes the same choice as one turn of TODAY on a component with exact
  bits; the bits of `cyc` by F1 (b), the edge facts by F1 (c)).
- `mset_acc`, `mset_some`, `mset_noleads`: M (1), (2), (3) for the SET-LEVEL method, in which the
  Couvreur search is replaced by `Today` on the left set `L` (the largest closed subset). These
  are NOT the M of the search: M for the algorithm is in `LiveRoot.lean` and uses them.
- `m_original_false`: M with REF on the vertices reached over G (the restricted product) and the
  new method on the vertices reached over the unrestricted product is false.
-/

set_option linter.unusedSimpArgs false

namespace Talia.LiveSearch

open Classical

/-! ## 1. One turn of TODAY -/

/-- `some v in K with p(v)`. -/
def HasV (K : Nat → Prop) (p : Nat → Bool) : Prop := ∃ v, K v ∧ p v = true

/-- `n in unans(K)`: no edge of `internal(K)` with `an[n]`. -/
def Unans (g : Gr) (K : Nat → Prop) (k : Nat) : Prop := ¬ HasE g.E K (fun f => f.an k)

/-- `some r with no x in internal(K) with rc[r](x)`. -/
def RecFail (g : Gr) (K : Nat → Prop) : Prop := ∃ r, r < g.R ∧ ¬ HasE g.E K (fun f => f.rc r)

/-- `some j with no v in K with fu[j](v)`. -/
def UntilFail (g : Gr) (K : Nat → Prop) : Prop := ∃ j, j < g.U ∧ ¬ HasV K (g.fu j)

/-- `some n in unans(K) has some v in K with tr[n](v)`. -/
def Trig (g : Gr) (K : Nat → Prop) : Prop := ∃ k, k < g.N ∧ Unans g K k ∧ HasV K (g.tr k)

/-- `{ v in K : no n in unans(K) with tr[n](v) }`. -/
def trigKeep (g : Gr) (K : Nat → Prop) : Nat → Prop :=
  fun v => K v ∧ ¬ ∃ k, k < g.N ∧ Unans g K k ∧ g.tr k v = true

/-- `some weak c with no x in internal(K) with tk[c](x) and every v in K has en[c](v)`. -/
def WeakFail (g : Gr) (K : Nat → Prop) : Prop :=
  ∃ c, c < g.C ∧ g.strong c = false ∧ ¬ HasE g.E K (fun f => f.tk c) ∧ ∀ v, K v → g.en c v = true

/-- A strong `c` with no `x in internal(K)` with `tk[c](x)` and some `v in K` with `en[c](v)`. -/
def StrongBad (g : Gr) (K : Nat → Prop) (c : Nat) : Prop :=
  g.strong c = true ∧ ¬ HasE g.E K (fun f => f.tk c) ∧ HasV K (g.en c)

open Classical in
/-- `the first strong c (spec order) with ...`: the least such number below `C`. -/
noncomputable def firstStrong (g : Gr) (K : Nat → Prop) : Option Nat :=
  (List.range g.C).find? (fun c => decide (StrongBad g K c))

/-- `unans(K) = {}`. -/
def AllAns (g : Gr) (K : Nat → Prop) : Prop := ∀ k, k < g.N → ¬ Unans g K k

/-- The choice of one turn of TODAY on a component. -/
inductive Turn
  | reject
  | refine (keep : Nat → Prop)
  | acc
  | dfr

open Classical in
/-- One turn of the loop of TODAY on the component `K`, in the order of the check. -/
noncomputable def turn (g : Gr) (K : Nat → Prop) : Turn :=
  if ¬ cyclic g K then .reject
  else if RecFail g K then .reject
  else if UntilFail g K then .reject
  else if Trig g K then .refine (trigKeep g K)
  else if WeakFail g K then .reject
  else match firstStrong g K with
    | some c => .refine (fun v => K v ∧ g.en c v = false)
    | none => if AllAns g K then .acc else .dfr

theorem firstStrong_some {g : Gr} {K : Nat → Prop} {c : Nat} (h : firstStrong g K = some c) :
    c < g.C ∧ StrongBad g K c := by
  unfold firstStrong at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨List.mem_range.mp h1, of_decide_eq_true h2⟩

theorem firstStrong_none {g : Gr} {K : Nat → Prop} (h : firstStrong g K = none) :
    ∀ c, c < g.C → ¬ StrongBad g K c := by
  unfold firstStrong at h
  intro c hc hb
  have := List.find?_eq_none.mp h c (List.mem_range.mpr hc)
  exact this (decide_eq_true hb)

/-- A refinement keeps a strict subset of its component. -/
theorem turn_refine {g : Gr} {K K' : Nat → Prop} (h : turn g K = .refine K') :
    (∀ v, K' v → K v) ∧ ∃ v, K v ∧ ¬ K' v := by
  unfold turn at h
  by_cases h1 : ¬ cyclic g K
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : RecFail g K
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : UntilFail g K
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : Trig g K
  · rw [if_pos h4] at h
    cases h
    obtain ⟨k, hk, hu, v, hv, ht⟩ := h4
    exact ⟨fun _ hw => hw.1, v, hv, fun hk' => hk'.2 ⟨k, hk, hu, ht⟩⟩
  rw [if_neg h4] at h
  by_cases h5 : WeakFail g K
  · rw [if_pos h5] at h; cases h
  rw [if_neg h5] at h
  cases hf : firstStrong g K with
  | none =>
    rw [hf] at h
    simp only at h
    split at h <;> cases h
  | some c =>
    rw [hf] at h
    cases h
    obtain ⟨_, _, v, hv, he⟩ := (firstStrong_some hf).2
    refine ⟨fun _ hw => hw.1, v, hv, fun hk => ?_⟩
    have hk' : g.en c v = false := hk.2
    rw [he] at hk'
    cases hk'

/-- A turn that gives DEF has an unanswered clause. -/
theorem turn_dfr {g : Gr} {K : Nat → Prop} (h : turn g K = .dfr) : ¬ AllAns g K := by
  unfold turn at h
  by_cases h1 : ¬ cyclic g K
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : RecFail g K
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : UntilFail g K
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : Trig g K
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h5 : WeakFail g K
  · rw [if_pos h5] at h; cases h
  rw [if_neg h5] at h
  cases hf : firstStrong g K with
  | none =>
    rw [hf] at h
    simp only at h
    by_cases h6 : AllAns g K
    · rw [if_pos h6] at h; cases h
    · exact h6
  | some c => rw [hf] at h; cases h

/-! ## 2. TODAY, per vertex -/

/-- The outcome of a vertex in TODAY: in no accepted or deferred component, in a component of
ACC, in a component of DEF. -/
inductive Out
  | none
  | acc
  | dfr
  deriving DecidableEq

/-- `Today g A v o`: TODAY on the vertex set `A` settles the component of `v` with outcome `o`.
`REF := TODAY(A)`: ACC_ref is the set of components of the vertices with `acc`, DEF_ref those
with `dfr`. -/
inductive Today (g : Gr) : (Nat → Prop) → Nat → Out → Prop
  | out {A : Nat → Prop} {v : Nat} : ¬ A v → Today g A v .none
  | reject {A : Nat → Prop} {v : Nat} : A v → turn g (SCC g.E A v) = .reject → Today g A v .none
  | acc {A : Nat → Prop} {v : Nat} : A v → turn g (SCC g.E A v) = .acc → Today g A v .acc
  | dfr {A : Nat → Prop} {v : Nat} : A v → turn g (SCC g.E A v) = .dfr → Today g A v .dfr
  | refine {A K' : Nat → Prop} {v : Nat} {o : Out} : A v → turn g (SCC g.E A v) = .refine K' →
      Today g K' v o → Today g A v o

/-- The outcome of TODAY is unique. -/
theorem today_det {g : Gr} {A : Nat → Prop} {v : Nat} {o1 o2 : Out} (h1 : Today g A v o1)
    (h2 : Today g A v o2) : o1 = o2 := by
  induction h1 generalizing o2 with
  | out hA =>
    cases h2 with
    | out _ => rfl
    | reject h _ => exact absurd h hA
    | acc h _ => exact absurd h hA
    | dfr h _ => exact absurd h hA
    | refine h _ _ => exact absurd h hA
  | reject hA ht =>
    cases h2 with
    | out h => exact absurd hA h
    | reject _ _ => rfl
    | acc _ ht' => rw [ht] at ht'; cases ht'
    | dfr _ ht' => rw [ht] at ht'; cases ht'
    | refine _ ht' _ => rw [ht] at ht'; cases ht'
  | acc hA ht =>
    cases h2 with
    | out h => exact absurd hA h
    | reject _ ht' => rw [ht] at ht'; cases ht'
    | acc _ _ => rfl
    | dfr _ ht' => rw [ht] at ht'; cases ht'
    | refine _ ht' _ => rw [ht] at ht'; cases ht'
  | dfr hA ht =>
    cases h2 with
    | out h => exact absurd hA h
    | reject _ ht' => rw [ht] at ht'; cases ht'
    | acc _ ht' => rw [ht] at ht'; cases ht'
    | dfr _ _ => rfl
    | refine _ ht' _ => rw [ht] at ht'; cases ht'
  | refine hA ht _ ih =>
    cases h2 with
    | out h => exact absurd hA h
    | reject _ ht' => rw [ht] at ht'; cases ht'
    | acc _ ht' => rw [ht] at ht'; cases ht'
    | dfr _ ht' => rw [ht] at ht'; cases ht'
    | refine _ ht' h' =>
      rw [ht] at ht'
      cases ht'
      exact ih h'

/-- A vertex with an outcome other than `none` is in the set. -/
theorem today_mem {g : Gr} {A : Nat → Prop} {v : Nat} {o : Out} (h : Today g A v o)
    (ho : o ≠ .none) : A v := by
  cases h with
  | out _ => exact absurd rfl ho
  | reject hA _ => exact hA
  | acc hA _ => exact hA
  | dfr hA _ => exact hA
  | refine hA _ _ => exact hA

/-- The refinements of TODAY end: every vertex has an outcome, for every set below `n`. -/
theorem today_total (g : Gr) (n : Nat) : ∀ (A : Nat → Prop), Below n A → ∀ v, ∃ o, Today g A v o := by
  suffices h : ∀ m (A : Nat → Prop), cnt A n < m → Below n A → ∀ v, ∃ o, Today g A v o from
    fun A hB v => h (cnt A n + 1) A (Nat.lt_succ_self _) hB v
  intro m
  induction m with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro A hc hB v
    by_cases hv : A v
    · cases ht : turn g (SCC g.E A v) with
      | reject => exact ⟨_, Today.reject hv ht⟩
      | acc => exact ⟨_, Today.acc hv ht⟩
      | dfr => exact ⟨_, Today.dfr hv ht⟩
      | refine K' =>
        obtain ⟨hsub, w, hw, hnw⟩ := turn_refine ht
        have hsub' : ∀ u, K' u → A u := fun u hu => (hsub u hu).sub
        have hlt : cnt K' n < cnt A n := cnt_lt_of_sub hB hsub' hw.sub hnw
        obtain ⟨o, ho⟩ := ih K' (by omega) (fun u hu => hB u (hsub' u hu)) v
        exact ⟨o, Today.refine hv ht ho⟩
    · exact ⟨_, Today.out hv⟩

/-- Two sets in which `v` has the same membership and the same component give `v` the same
outcome. -/
theorem today_congr {g : Gr} {A B : Nat → Prop} {v : Nat} (hm : A v ↔ B v)
    (hs : SCC g.E A v = SCC g.E B v) (o : Out) : Today g A v o ↔ Today g B v o := by
  constructor
  · intro h
    cases h with
    | out h => exact Today.out (fun hb => h (hm.mpr hb))
    | reject h ht => exact Today.reject (hm.mp h) (hs ▸ ht)
    | acc h ht => exact Today.acc (hm.mp h) (hs ▸ ht)
    | dfr h ht => exact Today.dfr (hm.mp h) (hs ▸ ht)
    | refine h ht h' => exact Today.refine (hm.mp h) (hs ▸ ht) h'
  · intro h
    cases h with
    | out h => exact Today.out (fun ha => h (hm.mp ha))
    | reject h ht => exact Today.reject (hm.mpr h) (hs ▸ ht)
    | acc h ht => exact Today.acc (hm.mpr h) (hs ▸ ht)
    | dfr h ht => exact Today.dfr (hm.mpr h) (hs ▸ ht)
    | refine h ht h' => exact Today.refine (hm.mpr h) (hs ▸ ht) h'

/-- A vertex whose component is itself alone: its outcome is that of the turn of `{v}`
(a refinement of `{v}` removes `v`). -/
theorem today_single {g : Gr} {A : Nat → Prop} {v : Nat} (hv : A v)
    (hs : SCC g.E A v = (· = v)) :
    (Today g A v .acc ↔ turn g (· = v) = .acc) ∧ (Today g A v .dfr ↔ turn g (· = v) = .dfr) := by
  have back : ∀ o, o ≠ .none → Today g A v o → turn g (· = v) = .acc ∨ turn g (· = v) = .dfr := by
    intro o ho h
    cases h with
    | out h => exact absurd hv h
    | reject _ _ => exact absurd rfl ho
    | acc _ ht => exact Or.inl (hs ▸ ht)
    | dfr _ ht => exact Or.inr (hs ▸ ht)
    | refine _ ht h' =>
      rw [hs] at ht
      obtain ⟨_, w, hw, hnw⟩ := turn_refine ht
      have : w = v := hw
      subst this
      exact absurd (today_mem h' ho) hnw
  constructor
  · constructor
    · intro h
      rcases back .acc (by decide) h with h1 | h1
      · exact h1
      · exact absurd (today_det h (Today.dfr hv (hs ▸ h1))) (by decide)
    · intro h; exact Today.acc hv (hs ▸ h)
  · constructor
    · intro h
      rcases back .dfr (by decide) h with h1 | h1
      · exact absurd (today_det h (Today.acc hv (hs ▸ h1))) (by decide)
      · exact h1
    · intro h; exact Today.dfr hv (hs ▸ h)

/-- With no leads-to clause no turn gives DEF. -/
theorem today_no_dfr {g : Gr} (hN : g.N = 0) {A : Nat → Prop} {v : Nat} :
    ¬ Today g A v .dfr := by
  intro h
  generalize ho : Out.dfr = o at h
  induction h with
  | out _ => cases ho
  | reject _ _ => cases ho
  | acc _ _ => cases ho
  | dfr _ ht => exact turn_dfr ht (fun k hk => absurd hk (by omega))
  | refine _ _ _ ih => exact ih ho

/-! ## 3. Step 3: the one-vertex pass -/

/-- The test `ok` of ONE(v): every until, every recurring predicate on a self-loop, each weak and
each strong `c` not enabled or taken by a self-loop, each clause answered by a self-loop or with no
trigger at `v`. -/
def okOne (g : Gr) (v : Nat) : Bool :=
  (List.range g.U).all (fun j => g.fu j v) &&
  (List.range g.R).all (fun r => g.fold (fun f => f.rc r) v) &&
  (List.range g.C).all (fun c => g.strong c || !g.en c v || g.fold (fun f => f.tk c) v) &&
  (List.range g.C).all (fun c => !g.strong c || !g.en c v || g.fold (fun f => f.tk c) v) &&
  (List.range g.N).all (fun k => g.fold (fun f => f.an k) v || !g.tr k v)

/-- `every n: fan[n](v)`. -/
def allFan (g : Gr) (v : Nat) : Bool := (List.range g.N).all (fun k => g.fold (fun f => f.an k) v)

/-- `v in ACC1`: `v` in Reach with `sl(v)`, `ok`, and every clause answered by a self-loop. -/
def acc1 (g : Gr) (A : Nat → Bool) (v : Nat) : Bool := A v && g.sl v && okOne g v && allFan g v

/-- `{v} in DEF1`: `v` in Reach with `sl(v)`, `ok`, and some clause not answered by a self-loop. -/
def def1 (g : Gr) (A : Nat → Bool) (v : Nat) : Bool := A v && g.sl v && okOne g v && !allFan g v

theorem okOne_iff {g : Gr} {v : Nat} : okOne g v = true ↔
    (∀ j, j < g.U → g.fu j v = true) ∧
    (∀ r, r < g.R → g.fold (fun f => f.rc r) v = true) ∧
    (∀ c, c < g.C → g.strong c = false → g.en c v = false ∨ g.fold (fun f => f.tk c) v = true) ∧
    (∀ c, c < g.C → g.strong c = true → g.en c v = false ∨ g.fold (fun f => f.tk c) v = true) ∧
    (∀ k, k < g.N → g.fold (fun f => f.an k) v = true ∨ g.tr k v = false) := by
  unfold okOne
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, fun c hc hs => ?_, fun c hc hs => ?_, h5⟩
    · rcases h3 c hc with (h | h) | h
      · rw [hs] at h; cases h
      · exact Or.inl h
      · exact Or.inr h
    · rcases h4 c hc with (h | h) | h
      · rw [hs] at h; cases h
      · exact Or.inl h
      · exact Or.inr h
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, fun c hc => ?_⟩, fun c hc => ?_⟩, h5⟩
    · cases hs : g.strong c
      · rcases h3 c hc hs with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · exact Or.inl (Or.inl rfl)
    · cases hs : g.strong c
      · exact Or.inl (Or.inl rfl)
      · rcases h4 c hc hs with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem allFan_iff {g : Gr} {v : Nat} :
    allFan g v = true ↔ ∀ k, k < g.N → g.fold (fun f => f.an k) v = true := by
  unfold allFan
  simp [List.all_eq_true, List.mem_range]

theorem hasE_single {g : Gr} {v : Nat} {p : EF → Bool} :
    HasE g.E (· = v) p ↔ g.fold p v = true := by
  rw [fold_iff]
  constructor
  · intro ⟨x, hx, h1, h2, hp⟩; exact ⟨x, hx, h1, h2, hp⟩
  · intro ⟨x, hx, h1, h2, hp⟩; exact ⟨x, hx, h1, h2, hp⟩

theorem hasV_single {v : Nat} {p : Nat → Bool} : HasV (· = v) p ↔ p v = true :=
  ⟨fun ⟨_, hw, hp⟩ => hw ▸ hp, fun h => ⟨v, rfl, h⟩⟩

/-- The turn of `{v}` for a vertex with a self-loop: ACC or DEF exactly when `ok`, ACC exactly when
also every clause is answered by a self-loop. -/
theorem turn_single {g : Gr} {v : Nat} (hs : g.sl v = true) :
    (turn g (· = v) = .acc ↔ okOne g v = true ∧ allFan g v = true) ∧
    (turn g (· = v) = .dfr ↔ okOne g v = true ∧ allFan g v = false) := by
  have hcyc : cyclic g (· = v) := by
    obtain ⟨x, hx, h1, h2⟩ := sl_iff.mp hs
    exact Or.inr ⟨x, hx, h1.trans h2.symm, h1⟩
  have hok := (okOne_iff (g := g) (v := v))
  have hfan := (allFan_iff (g := g) (v := v))
  have hun : ∀ k, Unans g (· = v) k ↔ g.fold (fun f => f.an k) v = false := by
    intro k
    unfold Unans
    rw [hasE_single]
    cases g.fold (fun f => f.an k) v <;> simp
  have hall : AllAns g (· = v) ↔ allFan g v = true := by
    rw [hfan]
    unfold AllAns
    constructor
    · intro h k hk
      have := h k hk
      rw [hun] at this
      cases hf : g.fold (fun f => f.an k) v
      · exact absurd hf this
      · rfl
    · intro h k hk hu
      rw [hun, h k hk] at hu
      cases hu
  -- the turn reads `ok` exactly
  have key : (¬ RecFail g (· = v) ∧ ¬ UntilFail g (· = v) ∧ ¬ Trig g (· = v) ∧
      ¬ WeakFail g (· = v) ∧ firstStrong g (· = v) = none) ↔ okOne g v = true := by
    rw [hok]
    constructor
    · intro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨fun j hj => ?_, fun r hr => ?_, fun c hc hw => ?_, fun c hc hst => ?_,
        fun k hk => ?_⟩
      · exact Classical.byContradiction (fun hn => h2 ⟨j, hj, fun h => hn (hasV_single.mp h)⟩)
      · exact Classical.byContradiction (fun hn => h1 ⟨r, hr, fun h => hn (hasE_single.mp h)⟩)
      · cases he : g.en c v
        · exact Or.inl rfl
        · right
          apply Classical.byContradiction
          intro hn
          apply h4
          refine ⟨c, hc, hw, fun h => hn (hasE_single.mp h), fun w hw' => ?_⟩
          rw [hw']
          exact he
      · cases he : g.en c v
        · exact Or.inl rfl
        · right
          apply Classical.byContradiction
          intro hn
          exact firstStrong_none h5 c hc ⟨hst, fun h => hn (hasE_single.mp h), v, rfl, he⟩
      · cases ht : g.tr k v
        · exact Or.inr rfl
        · left
          apply Classical.byContradiction
          intro hn
          have : g.fold (fun f => f.an k) v = false := by
            cases hf : g.fold (fun f => f.an k) v
            · rfl
            · exact absurd hf hn
          exact h3 ⟨k, hk, (hun k).mpr this, v, rfl, ht⟩
    · intro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨fun ⟨r, hr, hn⟩ => hn (hasE_single.mpr (h2 r hr)),
        fun ⟨j, hj, hn⟩ => hn (hasV_single.mpr (h1 j hj)), ?_, ?_, ?_⟩
      · intro ⟨k, hk, hu, w, hw, ht⟩
        rw [hw] at ht
        rw [hun] at hu
        rcases h5 k hk with h | h
        · rw [hu] at h; cases h
        · rw [ht] at h; cases h
      · intro ⟨c, hc, hw, hn, hen⟩
        rcases h3 c hc hw with h | h
        · rw [hen v rfl] at h; cases h
        · exact hn (hasE_single.mpr h)
      · cases hf : firstStrong g (· = v) with
        | none => rfl
        | some c =>
          obtain ⟨hc, hst, hn, w, hw, hen⟩ := firstStrong_some hf
          rw [hw] at hen
          rcases h4 c hc hst with h | h
          · rw [hen] at h; cases h
          · exact absurd (hasE_single.mpr h) hn
  have unfoldT : (¬ RecFail g (· = v) ∧ ¬ UntilFail g (· = v) ∧ ¬ Trig g (· = v) ∧
      ¬ WeakFail g (· = v) ∧ firstStrong g (· = v) = none) →
      turn g (· = v) = if AllAns g (· = v) then Turn.acc else Turn.dfr := by
    intro ⟨h1, h2, h3, h4, h5⟩
    unfold turn
    rw [if_neg ((fun h => h hcyc)), if_neg h1, if_neg h2, if_neg h3, if_neg h4, h5]
  have notpass : ¬ (¬ RecFail g (· = v) ∧ ¬ UntilFail g (· = v) ∧ ¬ Trig g (· = v) ∧
      ¬ WeakFail g (· = v) ∧ firstStrong g (· = v) = none) →
      turn g (· = v) ≠ .acc ∧ turn g (· = v) ≠ .dfr := by
    intro hn
    constructor
    · intro ht
      apply hn
      unfold turn at ht
      rw [if_neg ((fun h => h hcyc))] at ht
      by_cases h1 : RecFail g (· = v)
      · rw [if_pos h1] at ht; cases ht
      rw [if_neg h1] at ht
      by_cases h2 : UntilFail g (· = v)
      · rw [if_pos h2] at ht; cases ht
      rw [if_neg h2] at ht
      by_cases h3 : Trig g (· = v)
      · rw [if_pos h3] at ht; cases ht
      rw [if_neg h3] at ht
      by_cases h4 : WeakFail g (· = v)
      · rw [if_pos h4] at ht; cases ht
      rw [if_neg h4] at ht
      cases hf : firstStrong g (· = v) with
      | none => exact ⟨h1, h2, h3, h4, rfl⟩
      | some c => rw [hf] at ht; cases ht
    · intro ht
      apply hn
      unfold turn at ht
      rw [if_neg ((fun h => h hcyc))] at ht
      by_cases h1 : RecFail g (· = v)
      · rw [if_pos h1] at ht; cases ht
      rw [if_neg h1] at ht
      by_cases h2 : UntilFail g (· = v)
      · rw [if_pos h2] at ht; cases ht
      rw [if_neg h2] at ht
      by_cases h3 : Trig g (· = v)
      · rw [if_pos h3] at ht; cases ht
      rw [if_neg h3] at ht
      by_cases h4 : WeakFail g (· = v)
      · rw [if_pos h4] at ht; cases ht
      rw [if_neg h4] at ht
      cases hf : firstStrong g (· = v) with
      | none => exact ⟨h1, h2, h3, h4, rfl⟩
      | some c => rw [hf] at ht; cases ht
  by_cases hp : (¬ RecFail g (· = v) ∧ ¬ UntilFail g (· = v) ∧ ¬ Trig g (· = v) ∧
      ¬ WeakFail g (· = v) ∧ firstStrong g (· = v) = none)
  · have hko := key.mp hp
    rw [unfoldT hp]
    by_cases ha : AllAns g (· = v)
    · rw [if_pos ha]
      have := hall.mp ha
      simp [hko, this]
    · rw [if_neg ha]
      have : allFan g v = false := by
        cases hf : allFan g v
        · rfl
        · exact absurd (hall.mpr hf) ha
      simp [hko, this]
  · obtain ⟨n1, n2⟩ := notpass hp
    have hko : okOne g v = false := by
      cases h : okOne g v
      · rfl
      · exact absurd (key.mpr h) hp
    simp [n1, n2, hko]

/-- O1. "THE ONE-VERTEX PASS FINDS EXACTLY THE CYCLES OF LENGTH ONE. For v in Reach with sl(v): v is
in ACC1 iff the cycle made of the self-loops of v, taken as the component {v}, passes every test of
TODAY with unans({v}) = {}; {v} is in DEF1 iff it passes every test with unans({v}) not empty and
no trigger at v." Passing every test is the turn of TODAY on `{v}` ending in ACC, resp. DEF. -/
theorem o1_one (g : Gr) (A : Nat → Bool) (v : Nat) (hA : A v = true) (hs : g.sl v = true) :
    (acc1 g A v = true ↔ turn g (· = v) = .acc) ∧ (def1 g A v = true ↔ turn g (· = v) = .dfr) := by
  obtain ⟨t1, t2⟩ := turn_single (g := g) hs
  rw [t1, t2]
  unfold acc1 def1
  rw [hA, hs]
  cases okOne g v <;> cases allFan g v <;> simp

/-- The core of O2: a vertex that passes alone (`sl`, `ok`) is in a component of ACC_ref or
DEF_ref, and in one of ACC_ref when every clause is answered by its self-loops; for every set `A`
below `n` that holds it. -/
theorem o2_gen (g : Gr) (n : Nat) (v : Nat) (hs : g.sl v = true) (hok : okOne g v = true) :
    ∀ (A : Nat → Prop), Below n A → A v →
      (Today g A v .acc ∨ Today g A v .dfr) ∧ (allFan g v = true → Today g A v .acc) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := okOne_iff.mp hok
  obtain ⟨xs, hxs, xs1, xs2⟩ := sl_iff.mp hs
  suffices h : ∀ m (A : Nat → Prop), cnt A n < m → Below n A → A v →
      (Today g A v .acc ∨ Today g A v .dfr) ∧ (allFan g v = true → Today g A v .acc) from
    fun A hB hv => h (cnt A n + 1) A (Nat.lt_succ_self _) hB hv
  intro m
  induction m with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro A hc hB hv
    let K := SCC g.E A v
    have hKv : K v := SCC.self hv
    have loopE : ∀ p : EF → Bool, g.fold p v = true → HasE g.E K p := by
      intro p hp
      obtain ⟨x, hx, h1, h2, hpx⟩ := fold_iff.mp hp
      exact ⟨x, hx, h1 ▸ hKv, h2 ▸ hKv, hpx⟩
    have hcyc : cyclic g K := Or.inr ⟨xs, hxs, xs1.trans xs2.symm, xs1 ▸ hKv⟩
    have hrec : ¬ RecFail g K := fun ⟨r, hr, hn⟩ => hn (loopE _ (o2 r hr))
    have hunt : ¬ UntilFail g K := fun ⟨j, hj, hn⟩ => hn ⟨v, hKv, o1 j hj⟩
    have hunfan : ∀ k, Unans g K k → g.fold (fun f => f.an k) v = false := by
      intro k hu
      cases hf : g.fold (fun f => f.an k) v
      · rfl
      · exact absurd (loopE _ hf) hu
    -- a refinement that keeps `v` continues on a smaller set
    have step : ∀ K', turn g K = .refine K' → K' v →
        (Today g A v .acc ∨ Today g A v .dfr) ∧ (allFan g v = true → Today g A v .acc) := by
      intro K' ht hK'
      obtain ⟨hsub, w, hw, hnw⟩ := turn_refine ht
      have hsub' : ∀ u, K' u → A u := fun u hu => (hsub u hu).sub
      have hlt : cnt K' n < cnt A n := cnt_lt_of_sub hB hsub' hw.sub hnw
      obtain ⟨r1, r2⟩ := ih K' (by omega) (fun u hu => hB u (hsub' u hu)) hK'
      refine ⟨?_, fun hf => Today.refine hv ht (r2 hf)⟩
      rcases r1 with r | r
      · exact Or.inl (Today.refine hv ht r)
      · exact Or.inr (Today.refine hv ht r)
    by_cases htr : Trig g K
    · have ht : turn g K = .refine (trigKeep g K) := by
        unfold turn
        rw [if_neg ((fun h => h hcyc)), if_neg hrec, if_neg hunt, if_pos htr]
      apply step _ ht
      refine ⟨hKv, fun ⟨k, hk, hu, htk⟩ => ?_⟩
      rcases o5 k hk with h | h
      · rw [hunfan k hu] at h; cases h
      · rw [htk] at h; cases h
    · have hweak : ¬ WeakFail g K := by
        intro ⟨c, hc, hw, hn, hen⟩
        rcases o3 c hc hw with h | h
        · rw [hen v hKv] at h; cases h
        · exact hn (loopE _ h)
      have ht0 : turn g K = match firstStrong g K with
          | some c => .refine (fun v => K v ∧ g.en c v = false)
          | none => if AllAns g K then .acc else .dfr := by
        unfold turn
        rw [if_neg ((fun h => h hcyc)), if_neg hrec, if_neg hunt, if_neg htr, if_neg hweak]
      cases hf : firstStrong g K with
      | some c =>
        rw [hf] at ht0
        obtain ⟨hc, hst, hn, _⟩ := firstStrong_some hf
        apply step _ ht0
        refine ⟨hKv, ?_⟩
        rcases o4 c hc hst with h | h
        · exact h
        · exact absurd (loopE _ h) hn
      | none =>
        rw [hf] at ht0
        simp only at ht0
        by_cases ha : AllAns g K
        · rw [if_pos ha] at ht0
          exact ⟨Or.inl (Today.acc hv ht0), fun _ => Today.acc hv ht0⟩
        · rw [if_neg ha] at ht0
          refine ⟨Or.inr (Today.dfr hv ht0), fun hfan => absurd ?_ ha⟩
          intro k hk hu
          have h1 := hunfan k hu
          have h2 := (allFan_iff.mp hfan) k hk
          rw [h1] at h2
          cases h2

/-- O2. "ACC1 is a subset of the union of REF.ACC. (If {v} passes alone, the component of REF that
contains v passes: its bits contain those of {v}, and no refinement removes v.)" REF is TODAY on
the same set `A` (the reached vertices), below `n`. -/
theorem o2_acc1 (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun u => A u = true))
    (v : Nat) (h : acc1 g A v = true) : Today g (fun u => A u = true) v .acc := by
  unfold acc1 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hA, hs⟩, hok⟩, hf⟩ := h
  exact (o2_gen g n v hs hok _ hB hA).2 hf

/-- O2 for DEF1: the component of REF that contains a vertex of DEF1 is in ACC_ref or in DEF_ref. -/
theorem o2_pass (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun u => A u = true))
    (v : Nat) (h : def1 g A v = true) :
    Today g (fun u => A u = true) v .acc ∨ Today g (fun u => A u = true) v .dfr := by
  unfold def1 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hA, hs⟩, hok⟩, _⟩ := h
  exact (o2_gen g n v hs hok _ hB hA).1

/-! ## 4. M for the set-level method -/

/-- The left set `L` at the level of sets: the largest closed subset of `A` (= TRIM_BITS(A) by
T1). -/
def Lset (g : Gr) (A : Nat → Bool) : Nat → Prop := Core g.E' (fun u => A u = true)

/-- A vertex of `L`: its outcome on `A` and on `L` are the same. -/
theorem today_L {g : Gr} {A : Nat → Bool} {v : Nat} (hv : Lset g A v) (o : Out) :
    Today g (fun u => A u = true) v o ↔ Today g (Lset g A) v o := by
  apply today_congr
  · exact ⟨fun _ => hv, fun h => core_sub v h⟩
  · funext w
    exact propext (scc_core hv w).symm

/-- A vertex of `A` outside `L`: its component in `A` is itself alone. -/
theorem scc_notL {g : Gr} {A : Nat → Bool} {v : Nat} (hA : A v = true) (hv : ¬ Lset g A v) :
    SCC g.E (fun u => A u = true) v = (· = v) := by
  funext w
  apply propext
  constructor
  · exact t2_singleton g _ v hv w
  · intro h; subst h; exact SCC.self hA

/-- A vertex of `A` with no self-loop is not settled ACC or DEF as a singleton. -/
theorem turn_single_nosl {g : Gr} {v : Nat} (hs : g.sl v = false) :
    turn g (· = v) = .reject := by
  have : ¬ cyclic g (· = v) := by
    intro h
    rcases h with ⟨a, b, ha, hb, hne⟩ | ⟨x, hx, h1, h2⟩
    · exact hne (ha.trans hb.symm)
    · have := sl_iff.mpr ⟨x, hx, h2, h1.symm.trans h2⟩
      rw [hs] at this
      cases this
  unfold turn
  rw [if_pos this]

/-- M (1) for the SET-LEVEL method (the Couvreur search replaced by TODAY on `L`): `ACC1 union
{ v : Today L v acc }` is the union of the components of ACC_ref. -/
theorem mset_acc (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun u => A u = true))
    (v : Nat) :
    (acc1 g A v = true ∨ Today g (Lset g A) v .acc) ↔ Today g (fun u => A u = true) v .acc := by
  constructor
  · intro h
    rcases h with h | h
    · exact o2_acc1 g n A hB v h
    · exact (today_L (today_mem h (by decide)) .acc).mpr h
  · intro h
    have hA : A v = true := today_mem h (by decide)
    by_cases hL : Lset g A v
    · exact Or.inr ((today_L hL .acc).mp h)
    · left
      have hacc := ((today_single hA (scc_notL hA hL)).1).mp h
      cases hs : g.sl v
      · rw [turn_single_nosl hs] at hacc; cases hacc
      · exact (o1_one g A v hA hs).1.mpr hacc

/-- M (2) for the SET-LEVEL method: ACC or DEF of the new method is not empty iff ACC_ref or
DEF_ref is not empty. -/
theorem mset_some (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun u => A u = true)) :
    (∃ v, acc1 g A v = true ∨ Today g (Lset g A) v .acc ∨ def1 g A v = true ∨
      Today g (Lset g A) v .dfr) ↔
    (∃ v, Today g (fun u => A u = true) v .acc ∨ Today g (fun u => A u = true) v .dfr) := by
  constructor
  · intro ⟨v, h⟩
    refine ⟨v, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl ((mset_acc g n A hB v).mp (Or.inl h))
    · exact Or.inl ((mset_acc g n A hB v).mp (Or.inr h))
    · exact o2_pass g n A hB v h
    · exact Or.inr ((today_L (today_mem h (by decide)) .dfr).mpr h)
  · intro ⟨v, h⟩
    refine ⟨v, ?_⟩
    rcases h with h | h
    · rcases (mset_acc g n A hB v).mpr h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · have hA : A v = true := today_mem h (by decide)
      by_cases hL : Lset g A v
      · exact Or.inr (Or.inr (Or.inr ((today_L hL .dfr).mp h)))
      · have hd := ((today_single hA (scc_notL hA hL)).2).mp h
        cases hs : g.sl v
        · rw [turn_single_nosl hs] at hd; cases hd
        · exact Or.inr (Or.inr (Or.inl ((o1_one g A v hA hs).2.mpr hd)))

/-- M (3) for the SET-LEVEL method: with no leads-to clause, DEF and DEF_ref are empty, and the new
method has an accepted vertex iff ACC_ref is not empty. -/
theorem mset_noleads (g : Gr) (n : Nat) (A : Nat → Bool) (hB : Below n (fun u => A u = true))
    (hN : g.N = 0) :
    (∀ v, def1 g A v = false ∧ ¬ Today g (Lset g A) v .dfr ∧
      ¬ Today g (fun u => A u = true) v .dfr) ∧
    ((∃ v, acc1 g A v = true ∨ Today g (Lset g A) v .acc) ↔
      ∃ v, Today g (fun u => A u = true) v .acc) := by
  refine ⟨fun v => ⟨?_, today_no_dfr hN, today_no_dfr hN⟩, ?_⟩
  · have : allFan g v = true := allFan_iff.mpr (fun k hk => absurd hk (by omega))
    unfold def1
    rw [this]
    simp
  · exact ⟨fun ⟨v, h⟩ => ⟨v, (mset_acc g n A hB v).mp h⟩,
      fun ⟨v, h⟩ => ⟨v, (mset_acc g n A hB v).mpr h⟩⟩

/-! ## 5. The bits of the root stack and `decide` (C3) -/

/-- The facts carried by the root stack (a bit vector of `1 + R + U + 2N + 3C` bits in the code;
here one field per kind, each a function from the index). -/
structure Bits where
  cyc : Bool
  rc : Nat → Bool
  fu : Nat → Bool
  an : Nat → Bool
  tr : Nat → Bool
  tk : Nat → Bool
  ena : Nat → Bool
  dis : Nat → Bool

/-- One position of the bit vector. -/
inductive Sel
  | cyc
  | rc (i : Nat)
  | fu (i : Nat)
  | an (i : Nat)
  | tr (i : Nat)
  | tk (i : Nat)
  | ena (i : Nat)
  | dis (i : Nat)

/-- The bit at one position. -/
def Sel.get : Sel → Bits → Bool
  | .cyc, a => a.cyc
  | .rc i, a => a.rc i
  | .fu i, a => a.fu i
  | .an i, a => a.an i
  | .tr i, a => a.tr i
  | .tk i, a => a.tk i
  | .ena i, a => a.ena i
  | .dis i, a => a.dis i

/-- The OR of two bit vectors. -/
def Bits.or (a b : Bits) : Bits :=
  ⟨a.cyc || b.cyc, fun i => a.rc i || b.rc i, fun i => a.fu i || b.fu i,
    fun i => a.an i || b.an i, fun i => a.tr i || b.tr i, fun i => a.tk i || b.tk i,
    fun i => a.ena i || b.ena i, fun i => a.dis i || b.dis i⟩

/-- The zero bit vector. -/
def Bits.zero : Bits :=
  ⟨false, fun _ => false, fun _ => false, fun _ => false, fun _ => false, fun _ => false,
    fun _ => false, fun _ => false⟩

theorem get_or (s : Sel) (a b : Bits) : s.get (a.or b) = (s.get a || s.get b) := by
  cases s <;> rfl

theorem get_zero (s : Sel) : s.get Bits.zero = false := by
  cases s <;> rfl

/-- `vfacts(v) := cyc: sl(v) | rc[r]: frc[r](v) | fu[j](v) | an[n]: fan[n](v) | tr[n](v) | tk[c]:
ftk[c](v) | ena[c]: en[c](v) | dis[c]: not en[c](v)`. -/
def vfacts (g : Gr) (v : Nat) : Bits :=
  ⟨g.sl v, fun r => g.fold (fun f => f.rc r) v, fun j => g.fu j v,
    fun k => g.fold (fun f => f.an k) v, fun k => g.tr k v,
    fun c => g.fold (fun f => f.tk c) v, fun c => g.en c v, fun c => !g.en c v⟩

/-- `efacts(x) := cyc: 1 | rc[r](x) | an[n](x) | tk[c](x)` (zero in the other positions). -/
def efacts (x : Edge) : Bits :=
  ⟨true, x.f.rc, fun _ => false, x.f.an, fun _ => false, x.f.tk, fun _ => false, fun _ => false⟩

/-- The bits `a` are exact for `M`: each bit is the OR of `vfacts` over `M` and `efacts` over the
edges of `internal_G'(M)`. -/
def Exact (g : Gr) (a : Bits) (M : Nat → Prop) : Prop :=
  ∀ s : Sel, s.get a = true ↔
    (∃ v, M v ∧ s.get (vfacts g v) = true) ∨ (∃ x ∈ g.E', M x.src ∧ M x.dst ∧ s.get (efacts x) = true)

/-- The choice of `decide`; `refine rm` removes the members in `rm`. -/
inductive Dec
  | reject
  | refine (rm : Nat → Bool)
  | acc
  | dfr

/-- `decide(a, M, fresh)` without its marks: the choice it makes from the bits `a`, in the order of
the check. `refine rm`: `Rm = { v in M : rm(v) }`. -/
def dec (g : Gr) (a : Bits) : Dec :=
  if !a.cyc || (List.range g.R).any (fun r => !a.rc r) || (List.range g.U).any (fun j => !a.fu j)
  then .reject
  else if (List.range g.N).any (fun k => !a.an k && a.tr k) then
    .refine (fun v => (List.range g.N).any (fun k => !a.an k && g.tr k v))
  else if (List.range g.C).any (fun c => !g.strong c && !a.tk c && !a.dis c) then .reject
  else match (List.range g.C).find? (fun c => g.strong c && !a.tk c && a.ena c) with
    | some c => .refine (fun v => g.en c v)
    | none => if (List.range g.N).all (fun k => a.an k) then .acc else .dfr

/-- `decide` and one turn of TODAY make the same choice on `K`: the same kind, and the same kept
set `K \ Rm` for a refinement. -/
def Match (K : Nat → Prop) : Dec → Turn → Prop
  | .reject, .reject => True
  | .acc, .acc => True
  | .dfr, .dfr => True
  | .refine rm, .refine K' => ∀ v, K' v ↔ K v ∧ rm v = false
  | _, _ => False

theorem find?_congr {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons]
    rw [h a (List.mem_cons_self ..)]
    split
    · rfl
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- C3. "DECIDE IS TODAY'S TEST. For a component K with facts a as in C1(c), decide makes the same
choice (reject, refine with the same removed set, ACC, DEF) as one turn of the loop of TODAY on K,
by F1." `K` is strongly connected in G (an SCC) and `a` is exact for `K`. -/
theorem c3_decide (g : Gr) (K : Nat → Prop) (a : Bits) (hK : SC g.E K) (hx : Exact g a K) :
    Match K (dec g a) (turn g K) := by
  -- each bit against the condition of TODAY that reads it
  have e_cyc : a.cyc = true ↔ cyclic g K := by
    show Sel.cyc.get a = true ↔ _
    rw [hx .cyc]
    simp only [Sel.get, vfacts, efacts, and_true]
    constructor
    · intro h
      rcases h with ⟨v, hv, hs⟩ | ⟨x, hx', h1, h2⟩
      · obtain ⟨x, hx2, e1, e2⟩ := sl_iff.mp hs
        exact Or.inr ⟨x, hx2, e1.trans e2.symm, e1 ▸ hv⟩
      · exact Or.inl ⟨x.src, x.dst, h1, h2, (mem_E'.mp hx').2⟩
    · intro h
      rcases h with ⟨u, w, hu, hw, hne⟩ | ⟨x, hx', e, hk⟩
      · right
        have p := path_fold.mp (hK.2 u w hu hw)
        rcases p.first with he | ⟨z, ⟨h1, h2, y, hy, ys, yd⟩, _⟩
        · exact absurd he hne
        · exact ⟨y, hy, ys ▸ h1, yd ▸ h2⟩
      · left
        exact ⟨x.src, hk, sl_iff.mpr ⟨x, hx', rfl, e.symm⟩⟩
  have e_edge : ∀ (s : Sel) (p : EF → Bool), (∀ v, s.get (vfacts g v) = g.fold p v) →
      (∀ x, s.get (efacts x) = p x.f) → (s.get a = true ↔ HasE g.E K p) := by
    intro s p hv he
    rw [hx s, f1c_fact g K p]
    simp only [hv, he]
    constructor
    · intro h
      rcases h with ⟨v, h1, h2⟩ | ⟨x, h1, h2, h3, h4⟩
      · exact Or.inr ⟨v, h1, h2⟩
      · exact Or.inl ⟨x, h1, h2, h3, h4⟩
    · intro h
      rcases h with ⟨x, h1, h2, h3, h4⟩ | ⟨v, h1, h2⟩
      · exact Or.inr ⟨x, h1, h2, h3, h4⟩
      · exact Or.inl ⟨v, h1, h2⟩
  have e_vert : ∀ (s : Sel) (p : Nat → Bool), (∀ v, s.get (vfacts g v) = p v) →
      (∀ x, s.get (efacts x) = false) → (s.get a = true ↔ HasV K p) := by
    intro s p hv he
    rw [hx s]
    simp only [hv, he]
    constructor
    · intro h
      rcases h with ⟨v, h1, h2⟩ | ⟨_, _, _, _, h4⟩
      · exact ⟨v, h1, h2⟩
      · cases h4
    · intro ⟨v, h1, h2⟩
      exact Or.inl ⟨v, h1, h2⟩
  have e_rc : ∀ r, a.rc r = true ↔ HasE g.E K (fun f => f.rc r) :=
    fun r => e_edge (.rc r) _ (fun _ => rfl) (fun _ => rfl)
  have e_an : ∀ k, a.an k = true ↔ HasE g.E K (fun f => f.an k) :=
    fun k => e_edge (.an k) _ (fun _ => rfl) (fun _ => rfl)
  have e_tk : ∀ c, a.tk c = true ↔ HasE g.E K (fun f => f.tk c) :=
    fun c => e_edge (.tk c) _ (fun _ => rfl) (fun _ => rfl)
  have e_fu : ∀ j, a.fu j = true ↔ HasV K (g.fu j) :=
    fun j => e_vert (.fu j) _ (fun _ => rfl) (fun _ => rfl)
  have e_tr : ∀ k, a.tr k = true ↔ HasV K (g.tr k) :=
    fun k => e_vert (.tr k) _ (fun _ => rfl) (fun _ => rfl)
  have e_ena : ∀ c, a.ena c = true ↔ HasV K (g.en c) :=
    fun c => e_vert (.ena c) _ (fun _ => rfl) (fun _ => rfl)
  have e_dis : ∀ c, a.dis c = true ↔ HasV K (fun v => !g.en c v) :=
    fun c => e_vert (.dis c) _ (fun _ => rfl) (fun _ => rfl)
  -- the conditions of `dec` against those of `turn`
  have c1 : (!a.cyc || (List.range g.R).any (fun r => !a.rc r) ||
      (List.range g.U).any (fun j => !a.fu j)) = true ↔
      (¬ cyclic g K ∨ RecFail g K ∨ UntilFail g K) := by
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true']
    constructor
    · intro h
      rcases h with (h | ⟨r, hr, h⟩) | ⟨j, hj, h⟩
      · left; intro hc; rw [e_cyc.mpr hc] at h; cases h
      · right; left; exact ⟨r, hr, fun he => by rw [(e_rc r).mpr he] at h; cases h⟩
      · right; right; exact ⟨j, hj, fun he => by rw [(e_fu j).mpr he] at h; cases h⟩
    · intro h
      rcases h with h | ⟨r, hr, h⟩ | ⟨j, hj, h⟩
      · left; left
        cases hc : a.cyc
        · rfl
        · exact absurd (e_cyc.mp hc) h
      · left; right
        refine ⟨r, hr, ?_⟩
        cases hc : a.rc r
        · rfl
        · exact absurd ((e_rc r).mp hc) h
      · right
        refine ⟨j, hj, ?_⟩
        cases hc : a.fu j
        · rfl
        · exact absurd ((e_fu j).mp hc) h
  have e_un : ∀ k, a.an k = false ↔ Unans g K k := by
    intro k
    unfold Unans
    rw [← e_an k]
    cases a.an k <;> simp
  have c2 : (List.range g.N).any (fun k => !a.an k && a.tr k) = true ↔ Trig g K := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro ⟨k, hk, h1, h2⟩
      exact ⟨k, hk, (e_un k).mp h1, (e_tr k).mp h2⟩
    · intro ⟨k, hk, h1, h2⟩
      exact ⟨k, hk, (e_un k).mpr h1, (e_tr k).mpr h2⟩
  have c3 : (List.range g.C).any (fun c => !g.strong c && !a.tk c && !a.dis c) = true ↔
      WeakFail g K := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro ⟨c, hc, ⟨h1, h2⟩, h3⟩
      refine ⟨c, hc, h1, fun he => (by rw [(e_tk c).mpr he] at h2; cases h2), fun v hv => ?_⟩
      cases he : g.en c v
      · have := (e_dis c).mpr ⟨v, hv, by show (!g.en c v) = true; rw [he]; rfl⟩
        rw [h3] at this; cases this
      · rfl
    · intro ⟨c, hc, h1, h2, h3⟩
      refine ⟨c, hc, ⟨h1, ?_⟩, ?_⟩
      · cases ht : a.tk c
        · rfl
        · exact absurd ((e_tk c).mp ht) h2
      · cases hd : a.dis c
        · rfl
        · obtain ⟨v, hv, hn⟩ := (e_dis c).mp hd
          have hn' : (!g.en c v) = true := hn
          rw [h3 v hv] at hn'; cases hn'
  have c4 : (List.range g.C).find? (fun c => g.strong c && !a.tk c && a.ena c) =
      firstStrong g K := by
    unfold firstStrong
    apply find?_congr
    intro c _
    apply bool_iff
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    unfold StrongBad
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun he => (by rw [(e_tk c).mpr he] at h2; cases h2), (e_ena c).mp h3⟩
    · intro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_⟩, (e_ena c).mpr h3⟩
      cases ht : a.tk c
      · rfl
      · exact absurd ((e_tk c).mp ht) h2
  have c5 : (List.range g.N).all (fun k => a.an k) = true ↔ AllAns g K := by
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h k hk hu
      rw [← e_un k, h k hk] at hu
      cases hu
    · intro h k hk
      cases ha : a.an k
      · exact absurd ((e_un k).mp ha) (h k hk)
      · rfl
  -- now the two choices
  unfold dec turn
  by_cases h1 : (¬ cyclic g K ∨ RecFail g K ∨ UntilFail g K)
  · rw [if_pos (c1.mpr h1)]
    rcases h1 with h | h | h
    · rw [if_pos h]; trivial
    · by_cases hc : ¬ cyclic g K
      · rw [if_pos hc]; trivial
      · rw [if_neg hc, if_pos h]; trivial
    · by_cases hc : ¬ cyclic g K
      · rw [if_pos hc]; trivial
      · rw [if_neg hc]
        by_cases hr : RecFail g K
        · rw [if_pos hr]; trivial
        · rw [if_neg hr, if_pos h]; trivial
  · have n1 : ¬ ¬ cyclic g K := fun h => h1 (Or.inl h)
    have n2 : ¬ RecFail g K := fun h => h1 (Or.inr (Or.inl h))
    have n3 : ¬ UntilFail g K := fun h => h1 (Or.inr (Or.inr h))
    have hc1 : ¬ (!a.cyc || (List.range g.R).any (fun r => !a.rc r) ||
        (List.range g.U).any (fun j => !a.fu j)) = true := fun h => h1 (c1.mp h)
    rw [if_neg hc1, if_neg n1, if_neg n2, if_neg n3]
    by_cases h2 : Trig g K
    · rw [if_pos (c2.mpr h2), if_pos h2]
      intro v
      unfold trigKeep
      constructor
      · intro ⟨hv, hn⟩
        refine ⟨hv, ?_⟩
        show (List.range g.N).any (fun k => !a.an k && g.tr k v) = false
        cases hr : (List.range g.N).any (fun k => !a.an k && g.tr k v)
        · rfl
        · obtain ⟨k, hk, hh⟩ := List.any_eq_true.mp hr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
          exact absurd ⟨k, List.mem_range.mp hk, (e_un k).mp hh.1, hh.2⟩ hn
      · intro ⟨hv, hr⟩
        have hr' : (List.range g.N).any (fun k => !a.an k && g.tr k v) = false := hr
        refine ⟨hv, fun ⟨k, hk, hu, ht⟩ => ?_⟩
        have := List.any_eq_false.mp hr' k (List.mem_range.mpr hk)
        rw [(e_un k).mpr hu, ht] at this
        exact this rfl
    · rw [if_neg (fun h => h2 (c2.mp h)), if_neg h2]
      by_cases h3 : WeakFail g K
      · rw [if_pos (c3.mpr h3), if_pos h3]; trivial
      · rw [if_neg (fun h => h3 (c3.mp h)), if_neg h3, c4]
        cases hf : firstStrong g K with
        | some c =>
          simp only
          intro v
          cases g.en c v <;> simp
        | none =>
          simp only
          by_cases h5 : AllAns g K
          · rw [if_pos (c5.mpr h5), if_pos h5]; trivial
          · rw [if_neg (fun h => h5 (c5.mp h)), if_neg h5]; trivial

end Talia.LiveSearch
