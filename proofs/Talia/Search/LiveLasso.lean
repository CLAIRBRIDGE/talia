import Talia.Search.LiveRoot

/-!
# The liveness cycle search: the lasso (LS)

Statement LS, the lasso of a component, is stated in the doc comment of its theorem below.

The model:
- A walk (`Walk E K u l w`) is a list of edges of `E`, each from the end of the one before, with all
  ends in `K`, from `u` to `w` (the empty walk stays at `u`).
- Each "shortest path" of the walk is a walk of MINIMAL length to its target, inside
  `Comp` (`walkTo`); which of the minimal walks is taken is not modelled (a classical choice). A
  target is a vertex with a fact (`Tgt.vtx`) or an edge with a fact (`Tgt.edge`).
- `Comp` is the SCC of `start` in G restricted to ACC, at the level of sets (the extra search that
  computes it is not modelled).
- The prefix is a walk of the unrestricted product of minimal length from an initial vertex to
  `start` (the BFS parent path is one of them; the parent choice of the level files is not
  modelled).
- `order` is a parameter (any function): `start` is a vertex of ACC below `n` with the smallest
  `order`. With the BFS order this is the rule of the search. The code takes the vertex with the
  least BFS distance of the component that it is given (`lasso.rs:16-27`, the first one in component
  order on a tie); the Lean takes the vertex of ACC with the least `order` and then its component.
  `order = id` (the smallest product id) is another case. Not modelled: the choice of the component,
  the `entry` prefix that replaces the canonical one (`lasso.rs:16`), and the symmetry families of
  `lasso.rs:128-153` (`threaded`), which add paths after the fair conditions.
- The targets of the corrected walk (`tgtsFix`; the original walk has no edge for a leads-to clause: finding 5), in its
  order: `fu[j]` for each `j`; `rc[r]` for each `r`; an edge with `an[n]` for each leads-to clause
  `n` that `Comp` answers (the code adds these answers to the recurring witnesses before the walk,
  `verdict.rs:111-118`, with `acceptance::answered`, `acceptance.rs:366-378`); for each fair
  condition `c` an internal edge with `tk[c]`, or for a weak `c` with none a vertex with not
  `en[c]`. The struck walk (`tgtsSpec`) has no `an` step.

The statements:
- `ls_lasso`: LS, for the corrected walk (`tgtsFix`), for every run of the method that ends within
  its fuel and has ACC not empty.
- `ls_original_false`: LS is false for the struck walk (`tgtsSpec`): on a component that TODAY
  accepts, the cycle has no edge with `an[0]`. The graph keeps the rule of Talia that `an[n]` of an
  edge is a fact of its source vertex (all edges from one vertex carry the same `an` bits).
-/

set_option linter.unusedSimpArgs false

namespace Talia.LiveSearch

open Classical

/-! ## 1. Walks -/

/-- A walk inside `K` over the edges of `E`, from `u` to `w`. -/
def Walk (E : List Edge) (K : Nat → Prop) : Nat → List Edge → Nat → Prop
  | u, [], w => u = w ∧ K u
  | u, x :: l, w => x ∈ E ∧ x.src = u ∧ K u ∧ K x.dst ∧ Walk E K x.dst l w

theorem Walk.append {E : List Edge} {K : Nat → Prop} :
    ∀ {u v w : Nat} {l1 l2 : List Edge}, Walk E K u l1 v → Walk E K v l2 w → Walk E K u (l1 ++ l2) w
  | _, _, _, [], _, ⟨h1, _⟩, h2 => by subst h1; exact h2
  | _, _, _, _ :: _, _, ⟨a, b, c, d, h⟩, h2 => ⟨a, b, c, d, Walk.append h h2⟩

theorem Walk.start {E : List Edge} {K : Nat → Prop} :
    ∀ {u w : Nat} {l : List Edge}, Walk E K u l w → K u
  | _, _, [], h => h.2
  | _, _, _ :: _, h => h.2.2.1

theorem Walk.finish {E : List Edge} {K : Nat → Prop} :
    ∀ {u w : Nat} {l : List Edge}, Walk E K u l w → K w
  | _, _, [], ⟨h1, h2⟩ => h1 ▸ h2
  | _, _, _ :: _, h => Walk.finish h.2.2.2.2

/-- Each edge of a walk is in `E` with both ends in `K`. -/
theorem Walk.edges {E : List Edge} {K : Nat → Prop} :
    ∀ {u w : Nat} {l : List Edge}, Walk E K u l w → ∀ x ∈ l, x ∈ E ∧ K x.src ∧ K x.dst
  | _, _, [], _, _, hx => absurd hx List.not_mem_nil
  | _, _, y :: l, h, x, hx => by
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact ⟨h.1, h.2.1 ▸ h.2.2.1, h.2.2.2.1⟩
    · exact Walk.edges h.2.2.2.2 x hx

/-- `v` is a vertex of the walk from `s` along `l`. -/
def OnWalk (s : Nat) (l : List Edge) (v : Nat) : Prop := v = s ∨ ∃ x ∈ l, x.dst = v

theorem onWalk_end {E : List Edge} {K : Nat → Prop} :
    ∀ {u w : Nat} {l : List Edge}, Walk E K u l w → OnWalk u l w
  | _, _, [], ⟨h, _⟩ => Or.inl h.symm
  | _, _, x :: l, h => by
    rcases onWalk_end h.2.2.2.2 with h' | ⟨y, hy, hy'⟩
    · exact Or.inr ⟨x, List.mem_cons_self .., h'.symm⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem onWalk_append_right {s w : Nat} {l1 l2 : List Edge} (h1 : OnWalk s l1 w) {v : Nat}
    (h : OnWalk w l2 v) : OnWalk s (l1 ++ l2) v := by
  rcases h with h | ⟨x, hx, hv⟩
  · subst h
    rcases h1 with h1 | ⟨x, hx, hv⟩
    · exact Or.inl h1
    · exact Or.inr ⟨x, List.mem_append_left _ hx, hv⟩
  · exact Or.inr ⟨x, List.mem_append_right _ hx, hv⟩

theorem onWalk_append_left {s : Nat} {l1 l2 : List Edge} {v : Nat} (h : OnWalk s l1 v) :
    OnWalk s (l1 ++ l2) v := by
  rcases h with h | ⟨x, hx, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, List.mem_append_left _ hx, hv⟩

/-- A path inside `K` gives a walk inside `K`. -/
theorem path_walk {E : List Edge} {K : Nat → Prop} {u w : Nat} (h : Path E K u w) :
    ∃ l, Walk E K u l w := by
  induction h with
  | refl hu => exact ⟨[], rfl, hu⟩
  | step s _ ih =>
    obtain ⟨hu, hv, x, hx, h1, h2⟩ := s
    obtain ⟨l, hl⟩ := ih
    exact ⟨x :: l, hx, h1, hu, h2 ▸ hv, h2 ▸ hl⟩

/-- A least witness of a property of numbers. -/
theorem exists_min {P : Nat → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases hm : ∃ m, m < k ∧ P m
    · obtain ⟨m, hm1, hm2⟩ := hm
      exact ih m hm1 hm2
    · exact ⟨k, hk, fun m h1 h2 => hm ⟨m, h1, h2⟩⟩

/-! ## 2. The walk of the lasso -/

/-- A target of the walk: a vertex with a fact, or an edge with a fact. -/
inductive Tgt
  | vtx (p : Nat → Bool)
  | edge (p : EF → Bool)

/-- The walk `l` that ends at `w` reaches the target. -/
def Goal : Tgt → List Edge → Nat → Prop
  | .vtx p, _, w => p w = true
  | .edge p, l, _ => ∃ x ∈ l, p x.f = true

/-- There is a walk of length `k` inside `K` from `u` that reaches `t`. -/
def WalkLen (E : List Edge) (K : Nat → Prop) (u : Nat) (t : Tgt) (k : Nat) : Prop :=
  ∃ l w, l.length = k ∧ Walk E K u l w ∧ Goal t l w

/-- `a shortest path to the target`: a walk of minimal length from `u` inside `K` that reaches `t`
(with its end); the empty walk at `u` when there is none. -/
noncomputable def walkTo (E : List Edge) (K : Nat → Prop) (u : Nat) (t : Tgt) : List Edge × Nat :=
  if h : ∃ k, WalkLen E K u t k then
    (Classical.choose (Classical.choose_spec (exists_min h)).1,
      Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_min h)).1))
  else ([], u)

theorem walkTo_spec {E : List Edge} {K : Nat → Prop} {u : Nat} {t : Tgt}
    (h : ∃ k, WalkLen E K u t k) :
    Walk E K u (walkTo E K u t).1 (walkTo E K u t).2 ∧ Goal t (walkTo E K u t).1 (walkTo E K u t).2 ∧
      ∀ l w, Walk E K u l w → Goal t l w → (walkTo E K u t).1.length ≤ l.length := by
  unfold walkTo
  rw [dif_pos h]
  have hm := exists_min h
  have h1 := (Classical.choose_spec hm).1
  have h2 := Classical.choose_spec (Classical.choose_spec h1)
  refine ⟨h2.2.1, h2.2.2, fun l w hw hg => ?_⟩
  rw [h2.1]
  apply Classical.byContradiction
  intro hlt
  exact (Classical.choose_spec hm).2 l.length (by omega) ⟨l, w, rfl, hw, hg⟩

/-- The walk over a list of targets, each from the end of the one before. -/
noncomputable def walkAll (E : List Edge) (K : Nat → Prop) : Nat → List Tgt → List Edge × Nat
  | u, [] => ([], u)
  | u, t :: ts => ((walkTo E K u t).1 ++ (walkAll E K (walkTo E K u t).2 ts).1,
      (walkAll E K (walkTo E K u t).2 ts).2)

/-- The cycle: the walk over the targets from `start`, then back to `start`; an empty cycle takes a
self-loop at `start`, else an internal edge from `start` and the way back. -/
noncomputable def lassoCycle (g : Gr) (K : Nat → Prop) (s : Nat) (tg : List Tgt) : List Edge :=
  match (walkAll g.E K s tg).1 ++ (walkTo g.E K (walkAll g.E K s tg).2 (.vtx (fun v => v == s))).1 with
  | [] =>
    if h : ∃ x ∈ g.E, x.src = s ∧ x.dst = s then [Classical.choose h]
    else if h' : ∃ x ∈ g.E, x.src = s ∧ K x.dst then
      Classical.choose h' :: (walkTo g.E K (Classical.choose h').dst (.vtx (fun v => v == s))).1
    else []
  | c => c

/-- The targets of the original (struck) walk: each until, each recurring predicate, and for each
fair condition an internal edge that takes it or, for a weak one with none, a vertex where it is not
enabled. -/
noncomputable def tgtsSpec (g : Gr) (K : Nat → Prop) : List Tgt :=
  (List.range g.U).map (fun j => Tgt.vtx (g.fu j)) ++
  (List.range g.R).map (fun r => Tgt.edge (fun f => f.rc r)) ++
  (List.range g.C).filterMap (fun c =>
    if HasE g.E K (fun f => f.tk c) then some (Tgt.edge (fun f => f.tk c))
    else if g.strong c = false then some (Tgt.vtx (fun v => !g.en c v)) else none)

/-- The targets of the corrected walk, in its order: each until, each recurring
predicate, an edge with `an[n]` for each leads-to clause `n` that `K` answers (finding 5), and the
fair conditions as in `tgtsSpec`. -/
noncomputable def tgtsFix (g : Gr) (K : Nat → Prop) : List Tgt :=
  (List.range g.U).map (fun j => Tgt.vtx (g.fu j)) ++
  (List.range g.R).map (fun r => Tgt.edge (fun f => f.rc r)) ++
  (List.range g.N).filterMap (fun k =>
    if HasE g.E K (fun f => f.an k) then some (Tgt.edge (fun f => f.an k)) else none) ++
  (List.range g.C).filterMap (fun c =>
    if HasE g.E K (fun f => f.tk c) then some (Tgt.edge (fun f => f.tk c))
    else if g.strong c = false then some (Tgt.vtx (fun v => !g.en c v)) else none)

/-- Every target is reached by the walk over all targets: a vertex target at a vertex of it, an
edge target by one of its edges. -/
def GoalIn (s : Nat) (l : List Edge) : Tgt → Prop
  | .vtx p => ∃ v, OnWalk s l v ∧ p v = true
  | .edge p => ∃ x ∈ l, p x.f = true

theorem goalIn_left {s : Nat} {l1 l2 : List Edge} {t : Tgt} (h : GoalIn s l1 t) :
    GoalIn s (l1 ++ l2) t := by
  cases t with
  | vtx p => obtain ⟨v, hv, hp⟩ := h; exact ⟨v, onWalk_append_left hv, hp⟩
  | edge p => obtain ⟨x, hx, hp⟩ := h; exact ⟨x, List.mem_append_left _ hx, hp⟩

theorem goalIn_right {s w : Nat} {l1 l2 : List Edge} (h1 : OnWalk s l1 w) {t : Tgt}
    (h : GoalIn w l2 t) : GoalIn s (l1 ++ l2) t := by
  cases t with
  | vtx p => obtain ⟨v, hv, hp⟩ := h; exact ⟨v, onWalk_append_right h1 hv, hp⟩
  | edge p => obtain ⟨x, hx, hp⟩ := h; exact ⟨x, List.mem_append_right _ hx, hp⟩

/-- Each target can be reached from every vertex of a strongly connected `K`. -/
def Reachable (E : List Edge) (K : Nat → Prop) (t : Tgt) : Prop :=
  match t with
  | .vtx p => ∃ v, K v ∧ p v = true
  | .edge p => ∃ x ∈ E, K x.src ∧ K x.dst ∧ p x.f = true

theorem walkLen_of {E : List Edge} {K : Nat → Prop} (hK : ∀ u w, K u → K w → Path E K u w)
    {u : Nat} (hu : K u) {t : Tgt} (ht : Reachable E K t) : ∃ k, WalkLen E K u t k := by
  cases t with
  | vtx p =>
    obtain ⟨v, hv, hp⟩ := ht
    obtain ⟨l, hl⟩ := path_walk (hK u v hu hv)
    exact ⟨l.length, l, v, rfl, hl, hp⟩
  | edge p =>
    obtain ⟨x, hx, h1, h2, hp⟩ := ht
    obtain ⟨l, hl⟩ := path_walk (hK u x.src hu h1)
    refine ⟨(l ++ [x]).length, l ++ [x], x.dst, rfl, hl.append ⟨hx, rfl, h1, h2, rfl, h2⟩, ?_⟩
    exact ⟨x, List.mem_append_right _ (List.mem_singleton_self _), hp⟩

theorem walkAll_spec {E : List Edge} {K : Nat → Prop} (hK : ∀ u w, K u → K w → Path E K u w) :
    ∀ (ts : List Tgt) (u : Nat), K u → (∀ t ∈ ts, Reachable E K t) →
      Walk E K u (walkAll E K u ts).1 (walkAll E K u ts).2 ∧
        ∀ t ∈ ts, GoalIn u (walkAll E K u ts).1 t
  | [], u, hu, _ => ⟨⟨rfl, hu⟩, fun t ht => absurd ht List.not_mem_nil⟩
  | t :: ts, u, hu, hr => by
    have h1 := walkTo_spec (walkLen_of hK hu (hr t (List.mem_cons_self ..)))
    have hw1 := h1.1.finish
    have h2 := walkAll_spec hK ts _ hw1 (fun t' ht' => hr t' (List.mem_cons_of_mem _ ht'))
    refine ⟨h1.1.append h2.1, fun t' ht' => ?_⟩
    show GoalIn u ((walkTo E K u t).1 ++ (walkAll E K (walkTo E K u t).2 ts).1) t'
    rcases List.mem_cons.mp ht' with h | h
    · subst h
      apply goalIn_left
      cases t' with
      | vtx p => exact ⟨_, onWalk_end h1.1, h1.2.1⟩
      | edge p => exact h1.2.1
    · exact goalIn_right (onWalk_end h1.1) (h2.2 t' h)

/-! ## 3. The accepted component of the start -/

/-- `turn K = ACC` gives the facts of an accepted component. -/
theorem turn_acc_facts {g : Gr} {K : Nat → Prop} (h : turn g K = .acc) :
    cyclic g K ∧ ¬ RecFail g K ∧ ¬ UntilFail g K ∧ ¬ WeakFail g K ∧ firstStrong g K = none ∧
      AllAns g K := by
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
  | some c => rw [hf] at h; cases h
  | none =>
    rw [hf] at h
    simp only at h
    by_cases h6 : AllAns g K
    · exact ⟨Classical.byContradiction h1, h2, h3, h5, rfl, h6⟩
    · rw [if_neg h6] at h; cases h

/-- The component of ACC_ref that holds `v` (`Today A v acc`): it is the SCC of `v` in G restricted
to the accepted vertices, strongly connected, accepted by its turn, and each of its vertices is
accepted. Two components of ACC_ref are never strongly connected through accepted vertices. -/
theorem acc_comp {g : Gr} {A : Nat → Prop} {v : Nat} {o : Out} (h : Today g A v o) (ho : o = .acc) :
    ∃ K : Nat → Prop, K v ∧ SC g.E K ∧ turn g K = .acc ∧ (∀ w, K w → Today g A w .acc) ∧
      ∀ w, Path g.E (fun z => Today g A z .acc) v w → Path g.E (fun z => Today g A z .acc) w v →
        K w := by
  induction h with
  | out _ => cases ho
  | reject _ _ => cases ho
  | dfr _ _ => cases ho
  | @acc A v hA ht =>
    refine ⟨SCC g.E A v, SCC.self hA, scc_sc hA, ht, fun w hw => ?_, fun w h1 h2 => ?_⟩
    · exact Today.acc hw.sub (by rw [scc_same hw]; exact ht)
    · exact ⟨h1.mono (fun _ h => h) (fun z hz => today_mem hz (by decide)),
        h2.mono (fun _ h => h) (fun z hz => today_mem hz (by decide))⟩
  | @refine A K' v o hA ht _ ih =>
    obtain ⟨K, h1, h2, h3, h4, h5⟩ := ih ho
    subst ho
    have hsub : ∀ z, Path g.E (fun z => Today g A z .acc) v z →
        Path g.E (fun z => Today g A z .acc) z v → Today g K' z .acc := by
      intro z p1 p2
      have hz : Today g A z .acc := p1.right
      have hs : SCC g.E A v z :=
        ⟨p1.mono (fun _ h => h) (fun y hy => today_mem hy (by decide)),
          p2.mono (fun _ h => h) (fun y hy => today_mem hy (by decide))⟩
      have ht' : turn g (SCC g.E A z) = .refine K' := by rw [scc_same hs]; exact ht
      exact (today_refine (today_mem hz (by decide)) ht' .acc).mp hz
    refine ⟨K, h1, h2, h3, fun w hw => ?_, fun w p1 p2 => h5 w ?_ ?_⟩
    · have hw' := h4 w hw
      have hwK' : K' w := today_mem hw' (by decide)
      -- `w` is in the component of `v` in `A`: through `K'`, inside that component
      have hK'sub : ∀ y, K' y → SCC g.E A v y := (turn_refine ht).1
      exact Today.refine (hK'sub w hwK').sub (by rw [scc_same (hK'sub w hwK')]; exact ht) hw'
    · exact path_restrict p1 p2 (fun z hz => hsub z hz.1 hz.2)
    · exact path_restrict p2 p1 (fun z hz => hsub z (p1.trans hz.1) (hz.2.trans p2))

/-! ## 4. The start, the prefix, and LS -/

/-- `start := the vertex of ACC with the smallest order(v)`: a vertex of ACC below `n` with the
smallest `order` (0 when ACC has no vertex below `n`). -/
noncomputable def startOf (order : Nat → Nat) (n : Nat) (ACC : Nat → Prop) : Nat :=
  if h : ∃ k, ∃ v, v < n ∧ ACC v ∧ order v = k then
    Classical.choose (Classical.choose_spec (exists_min h)).1
  else 0

theorem startOf_spec {order : Nat → Nat} {n : Nat} {ACC : Nat → Prop} (h : ∃ v, v < n ∧ ACC v) :
    startOf order n ACC < n ∧ ACC (startOf order n ACC) ∧
      ∀ w, w < n → ACC w → order (startOf order n ACC) ≤ order w := by
  have h' : ∃ k, ∃ v, v < n ∧ ACC v ∧ order v = k := by
    obtain ⟨v, h1, h2⟩ := h; exact ⟨order v, v, h1, h2, rfl⟩
  unfold startOf
  rw [dif_pos h']
  have hm := exists_min h'
  have hs := Classical.choose_spec (Classical.choose_spec hm).1
  refine ⟨hs.1, hs.2.1, fun w hw ha => ?_⟩
  rw [hs.2.2]
  apply Classical.byContradiction
  intro hlt
  exact (Classical.choose_spec hm).2 (order w) (by omega) ⟨w, hw, ha, rfl⟩

/-- The prefix: a walk of the unrestricted product of minimal length from an initial vertex to
`s`, with that initial vertex (the empty walk at `s` when there is none). -/
noncomputable def prefixOf (U : List Edge) (Init : Nat → Prop) (s : Nat) : List Edge × Nat :=
  if h : ∃ k, ∃ i l, Init i ∧ l.length = k ∧ Walk U (fun _ => True) i l s then
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_min h)).1),
      Classical.choose (Classical.choose_spec (exists_min h)).1)
  else ([], s)

theorem prefixOf_spec {U : List Edge} {Init : Nat → Prop} {s : Nat} (h : ReachE U Init s) :
    Init (prefixOf U Init s).2 ∧ Walk U (fun _ => True) (prefixOf U Init s).2 (prefixOf U Init s).1 s := by
  obtain ⟨i, hi, hp⟩ := h
  obtain ⟨l, hl⟩ := path_walk hp
  have h' : ∃ k, ∃ i l, Init i ∧ l.length = k ∧ Walk U (fun _ => True) i l s :=
    ⟨l.length, i, l, hi, rfl, hl⟩
  unfold prefixOf
  rw [dif_pos h']
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_min h')).1)
  exact ⟨hs.1, hs.2.2⟩

/-- The start of the lasso of the method. -/
noncomputable def lsStart (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat) (order : Nat → Nat) : Nat :=
  startOf order n (accNew g n A fuel)

/-- `Comp := the SCC of start in G restricted to ACC`. -/
def lsComp (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat) (order : Nat → Nat) : Nat → Prop :=
  SCC g.E (accNew g n A fuel) (lsStart g n A fuel order)

/-- The cycle of the lasso: the corrected walk (finding 5). -/
noncomputable def lsCycle (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat) (order : Nat → Nat) :
    List Edge :=
  lassoCycle g (lsComp g n A fuel order) (lsStart g n A fuel order) (tgtsFix g (lsComp g n A fuel order))

theorem walk_vertex {E : List Edge} {K : Nat → Prop} {s w : Nat} {l : List Edge} (h : Walk E K s l w)
    {v : Nat} (hv : OnWalk s l v) : K v := by
  rcases hv with hv | ⟨x, hx, hv⟩
  · subst hv; exact h.start
  · rw [← hv]; exact (h.edges x hx).2.2

/-- LS. "THE LASSO. When ACC is not empty: prefix followed by cycle is a path of G (the unrestricted
product for the prefix, G for the cycle) that starts in Init, whose cycle lies in one component of
ACC_ref, returns to start, and meets: each fu[j] at a vertex of the cycle; each rc[r] on an edge of
the cycle; for each fair condition c, a tk[c] edge on the cycle, or (weak c) a vertex of the cycle
with not en[c], or (strong c) no vertex of the cycle with en[c]; for each leads-to clause n, an
an[n] edge on the cycle. start is the vertex of ACC with the smallest order(v)."

Proved for the corrected walk (`tgtsFix`); for the original walk it is false
(`ls_original_false`). What the printed loop must contain, by kind of clause (the list
for a replay check of a lasso): an until `j`: a vertex of the cycle with `fu[j]`; a recurring
predicate `r`: an edge of the cycle with `rc[r]`; a leads-to clause `n`: an edge of the cycle with
`an[n]` (the cycle has no vertex with `p_n` and no answer otherwise; TODAY accepts only components
with `unans = {}`); a weak fair condition `c`: an edge of the cycle with `tk[c]`, or a vertex of the
cycle with not `en[c]`; a strong fair condition `c`: an edge of the cycle with `tk[c]`, or no vertex
of the cycle with `en[c]`. The cycle is a non-empty walk of G from `start` back to `start` inside
`Comp`; `Comp` is strongly connected, its turn of TODAY is ACC, and each of its vertices is in
ACC_ref. The prefix is a walk of the unrestricted product `U` from a vertex of `Init` to `start`.
For every run of the method that ends within its fuel; `A` is the reach of `U` from `Init`. -/
theorem ls_lasso (g : Gr) (U : List Edge) (Init : Nat → Prop) (n : Nat) (A : Nat → Bool)
    (hB : Below n (fun v => A v = true)) (hA : ∀ v, A v = true ↔ ReachE U Init v)
    (order : Nat → Nat) (fuel : Nat) (hs : (methodSt g n A fuel).stop = false)
    (hne : ∃ v, accNew g n A fuel v) :
    (accNew g n A fuel (lsStart g n A fuel order) ∧
      ∀ w, w < n → accNew g n A fuel w → order (lsStart g n A fuel order) ≤ order w) ∧
    (Init (prefixOf U Init (lsStart g n A fuel order)).2 ∧
      Walk U (fun _ => True) (prefixOf U Init (lsStart g n A fuel order)).2
        (prefixOf U Init (lsStart g n A fuel order)).1 (lsStart g n A fuel order)) ∧
    (Walk g.E (lsComp g n A fuel order) (lsStart g n A fuel order) (lsCycle g n A fuel order)
        (lsStart g n A fuel order) ∧ lsCycle g n A fuel order ≠ []) ∧
    (SC g.E (lsComp g n A fuel order) ∧ turn g (lsComp g n A fuel order) = .acc ∧
      ∀ w, lsComp g n A fuel order w → Today g (fun u => A u = true) w .acc) ∧
    (∀ j, j < g.U → ∃ v, OnWalk (lsStart g n A fuel order) (lsCycle g n A fuel order) v ∧
      g.fu j v = true) ∧
    (∀ r, r < g.R → ∃ x ∈ lsCycle g n A fuel order, x.f.rc r = true) ∧
    (∀ k, k < g.N → ∃ x ∈ lsCycle g n A fuel order, x.f.an k = true) ∧
    (∀ c, c < g.C → (∃ x ∈ lsCycle g n A fuel order, x.f.tk c = true) ∨
      (g.strong c = false ∧ ∃ v, OnWalk (lsStart g n A fuel order) (lsCycle g n A fuel order) v ∧
        g.en c v = false) ∨
      (g.strong c = true ∧ ∀ v, OnWalk (lsStart g n A fuel order) (lsCycle g n A fuel order) v →
        g.en c v = false)) := by
  -- ACC is the union of the components of ACC_ref
  have hacc : ∀ v, accNew g n A fuel v ↔ Today g (fun u => A u = true) v .acc :=
    m_acc g n A hB fuel hs
  have hACC : accNew g n A fuel = fun v => Today g (fun u => A u = true) v .acc :=
    funext (fun v => propext (hacc v))
  have hne' : ∃ v, v < n ∧ accNew g n A fuel v := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hB v (today_mem ((hacc v).mp hv) (by decide)), hv⟩
  obtain ⟨_, hsACC, hsmin⟩ : lsStart g n A fuel order < n ∧ accNew g n A fuel (lsStart g n A fuel order) ∧
      ∀ w, w < n → accNew g n A fuel w → order (lsStart g n A fuel order) ≤ order w :=
    startOf_spec hne'
  have hst : Today g (fun u => A u = true) (lsStart g n A fuel order) .acc := (hacc _).mp hsACC
  obtain ⟨K0, h1, h2, h3, h4, h5⟩ := acc_comp hst rfl
  -- Comp is that component
  have hK : lsComp g n A fuel order = K0 := by
    funext w
    apply propext
    unfold lsComp
    rw [hACC]
    constructor
    · intro ⟨p1, p2⟩; exact h5 w p1 p2
    · intro hw
      have hsub : ∀ z, K0 z → Today g (fun u => A u = true) z .acc := h4
      exact ⟨(h2.2 _ w h1 hw).mono (fun _ h => h) hsub, (h2.2 w _ hw h1).mono (fun _ h => h) hsub⟩
  have hcyc : lsCycle g n A fuel order =
      lassoCycle g K0 (lsStart g n A fuel order) (tgtsFix g K0) := by
    unfold lsCycle; rw [hK]
  rw [hK, hcyc]
  generalize hsdef : lsStart g n A fuel order = s at *
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := turn_acc_facts h3
  have hpath : ∀ u w, K0 u → K0 w → Path g.E K0 u w := h2.2
  -- every target of the walk can be reached
  have hreach : ∀ t ∈ tgtsFix g K0, Reachable g.E K0 t := by
    intro t ht
    unfold tgtsFix at ht
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filterMap] at ht
    rcases ht with ((⟨j, hj, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨k, hk, hsk⟩) | ⟨c, hc, hsome⟩
    · exact Classical.byContradiction (fun hn => f3 ⟨j, hj, fun h => hn h⟩)
    · exact Classical.byContradiction (fun hn => f2 ⟨r, hr, fun ⟨x, hx, a, b, c'⟩ => hn ⟨x, hx, a, b, c'⟩⟩)
    · by_cases han : HasE g.E K0 (fun f => f.an k)
      · rw [if_pos han] at hsk; cases hsk
        obtain ⟨x, hx, a, b, c'⟩ := han; exact ⟨x, hx, a, b, c'⟩
      · rw [if_neg han] at hsk; cases hsk
    · by_cases htk : HasE g.E K0 (fun f => f.tk c)
      · rw [if_pos htk] at hsome; cases hsome
        obtain ⟨x, hx, a, b, c'⟩ := htk; exact ⟨x, hx, a, b, c'⟩
      · rw [if_neg htk] at hsome
        by_cases hw : g.strong c = false
        · rw [if_pos hw] at hsome; cases hsome
          apply Classical.byContradiction
          intro hn
          apply f4
          refine ⟨c, hc, hw, htk, fun v hv => ?_⟩
          cases he : g.en c v
          · exact absurd ⟨v, hv, by simp [he]⟩ hn
          · rfl
        · rw [if_neg hw] at hsome; cases hsome
  obtain ⟨wa1, wa2⟩ := walkAll_spec hpath (tgtsFix g K0) s h1 hreach
  have hback := walkTo_spec (walkLen_of hpath wa1.finish
    (t := .vtx (fun v => v == s)) ⟨s, h1, by simp⟩)
  have hbackend : (walkTo g.E K0 (walkAll g.E K0 s (tgtsFix g K0)).2 (.vtx (fun v => v == s))).2 = s := by
    have := hback.2.1; simp only [Goal, beq_iff_eq] at this; exact this
  rw [hbackend] at hback
  -- the cycle and its goals
  have main : Walk g.E K0 s (lassoCycle g K0 s (tgtsFix g K0)) s ∧ lassoCycle g K0 s (tgtsFix g K0) ≠ [] ∧
      ∀ t ∈ tgtsFix g K0, GoalIn s (lassoCycle g K0 s (tgtsFix g K0)) t := by
    unfold lassoCycle
    split
    · rename_i hnil
      have hw1 : (walkAll g.E K0 s (tgtsFix g K0)).1 = [] := (List.append_eq_nil_iff.mp hnil).1
      -- every target was met at `s` by the empty walk, so each is a vertex target true at `s`
      have hgoal : ∀ t ∈ tgtsFix g K0, ∀ l, GoalIn s l t := by
        intro t ht l
        have := wa2 t ht
        rw [hw1] at this
        cases t with
        | vtx p =>
          obtain ⟨v, hv, hp⟩ := this
          rcases hv with hv | ⟨x, hx, _⟩
          · exact ⟨v, Or.inl hv, hp⟩
          · exact absurd hx List.not_mem_nil
        | edge p =>
          obtain ⟨x, hx, _⟩ := this
          exact absurd hx List.not_mem_nil
      by_cases hl : ∃ x ∈ g.E, x.src = s ∧ x.dst = s
      · rw [dif_pos hl]
        obtain ⟨hx, hs1, hs2⟩ := Classical.choose_spec hl
        have hd : K0 (Classical.choose hl).dst := by rw [hs2]; exact h1
        refine ⟨⟨hx, hs1, h1, hd, hs2, hd⟩, List.cons_ne_nil _ _, fun t ht => hgoal t ht _⟩
      · rw [dif_neg hl]
        have hex : ∃ x ∈ g.E, x.src = s ∧ K0 x.dst := by
          rcases f1 with ⟨u, w, hu, hw, hne⟩ | ⟨x, hx, he, hk⟩
          · obtain ⟨w', hw', hne'⟩ : ∃ w', K0 w' ∧ w' ≠ s := by
              by_cases hu' : u = s
              · exact ⟨w, hw, fun h => hne (hu'.trans h.symm)⟩
              · exact ⟨u, hu, hu'⟩
            rcases (hpath s w' h1 hw').first with he | ⟨z, ⟨_, hz, x, hx, a, b⟩, _⟩
            · exact absurd he.symm hne'
            · exact ⟨x, hx, a, b ▸ hz⟩
          · -- a self-loop in K0 at a vertex other than `s`: then K0 has two vertices
            have hxs : x.src ≠ s := fun h => hl ⟨x, hx, h, he ▸ h⟩
            rcases (hpath s x.src h1 hk).first with he' | ⟨z, ⟨_, hz, y, hy, a, b⟩, _⟩
            · exact absurd he'.symm hxs
            · exact ⟨y, hy, a, b ▸ hz⟩
        rw [dif_pos hex]
        obtain ⟨hx, hs1, hk⟩ := Classical.choose_spec hex
        have hb := walkTo_spec (walkLen_of hpath hk (t := .vtx (fun v => v == s)) ⟨s, h1, by simp⟩)
        have hbe : (walkTo g.E K0 (Classical.choose hex).dst (.vtx (fun v => v == s))).2 = s := by
          have := hb.2.1; simp only [Goal, beq_iff_eq] at this; exact this
        rw [hbe] at hb
        exact ⟨⟨hx, hs1, h1, hk, hb.1⟩, List.cons_ne_nil _ _, fun t ht => hgoal t ht _⟩
    · rename_i c hc
      exact ⟨wa1.append hback.1, hc, fun t ht => goalIn_left (wa2 t ht)⟩
  obtain ⟨m1, m2, m3⟩ := main
  have mem : ∀ t, t ∈ tgtsFix g K0 → GoalIn s (lassoCycle g K0 s (tgtsFix g K0)) t := m3
  refine ⟨⟨hsACC, hsmin⟩, prefixOf_spec ((hA s).mp (today_mem hst (by decide))), ⟨m1, m2⟩,
    ⟨h2, h3, h4⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact mem (.vtx (g.fu j)) (by
      unfold tgtsFix
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
  · intro r hr
    exact mem (.edge (fun f => f.rc r)) (by
      unfold tgtsFix
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩))))
  · intro k hk
    have han : HasE g.E K0 (fun f => f.an k) := Classical.byContradiction (f6 k hk)
    exact mem (.edge (fun f => f.an k)) (by
      unfold tgtsFix
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk, by rw [if_pos han]⟩)))
  · intro c hc
    have hin : ∀ t, (if HasE g.E K0 (fun f => f.tk c) then some (Tgt.edge (fun f => f.tk c))
        else if g.strong c = false then some (Tgt.vtx (fun v => !g.en c v)) else none) = some t →
        GoalIn s (lassoCycle g K0 s (tgtsFix g K0)) t := by
      intro t ht
      apply mem t
      unfold tgtsFix
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, ht⟩)
    by_cases htk : HasE g.E K0 (fun f => f.tk c)
    · left
      have := hin _ (by rw [if_pos htk])
      exact this
    · by_cases hw : g.strong c = false
      · right; left
        have := hin _ (by rw [if_neg htk, if_pos hw])
        obtain ⟨v, hv, hp⟩ := this
        refine ⟨hw, v, hv, ?_⟩
        cases he : g.en c v
        · rfl
        · simp [he] at hp
      · right; right
        have hst' : g.strong c = true := by cases h : g.strong c <;> simp_all
        refine ⟨hst', fun v hv => ?_⟩
        have hvK := walk_vertex m1 hv
        cases he : g.en c v
        · rfl
        · exact absurd (firstStrong_none f5 c hc) (fun hn => hn ⟨hst', htk, v, hvK, he⟩)

/-! ## 5. The original walk misses a leads-to clause (finding 5) -/

/-- Edge facts with every `an` set. -/
def efAn : EF := ⟨fun _ => false, fun _ => true, fun _ => false⟩

/-- The graph of finding 5, with `an[0]` a fact of the source vertex (the rule of Talia: `q` reads
the state only): `0 -> 1`, `1 -> 0` with `an[0]` (`q` holds at 1), and a self-loop at 0 without it.
No trigger, no other fact. -/
def exLs : Gr :=
  ⟨[⟨0, 1, ef0⟩, ⟨1, 0, efAn⟩, ⟨0, 0, ef0⟩], 0, 0, 1, 0, fun _ _ => false, fun _ _ => false,
    fun _ _ => false, fun _ => false⟩

/-- Finding 5: LS is false for the original walk. TODAY accepts the component `{0, 1}`
(the edge `1 -> 0` answers clause 0), but the struck walk from `start = 0` has no target, the way
back to `0` is empty, and the empty cycle takes the self-loop at 0: the cycle has no edge with
`an[0]`. Each edge carries the `an` bit of its source vertex, so the example obeys the rule of
Talia that `q` reads the state only. -/
theorem ls_original_false :
    turn exLs (fun v => v = 0 ∨ v = 1) = .acc ∧
      ¬ ∃ x ∈ lassoCycle exLs (fun v => v = 0 ∨ v = 1) 0 (tgtsSpec exLs (fun v => v = 0 ∨ v = 1)),
        x.f.an 0 = true := by
  let K : Nat → Prop := fun v => v = 0 ∨ v = 1
  have hans : ¬ Unans exLs K 0 := fun h =>
    h ⟨⟨1, 0, efAn⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inr rfl, Or.inl rfl, rfl⟩
  constructor
  · unfold turn
    have hc : ¬ ¬ cyclic exLs K := fun h => h (Or.inl ⟨0, 1, Or.inl rfl, Or.inr rfl, by decide⟩)
    have hr : ¬ RecFail exLs K := fun ⟨r, hr, _⟩ => absurd hr (Nat.not_lt_zero r)
    have hu : ¬ UntilFail exLs K := fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
    have ht : ¬ Trig exLs K := fun ⟨k, hk, hk', _⟩ => by
      have : k = 0 := by have : k < 1 := hk; omega
      subst this; exact hans hk'
    have hw : ¬ WeakFail exLs K := fun ⟨c, hc, _⟩ => absurd hc (Nat.not_lt_zero c)
    have hf : firstStrong exLs K = none := rfl
    have ha : AllAns exLs K := fun k hk => by
      have : k = 0 := by have : k < 1 := hk; omega
      subst this; exact hans
    rw [if_neg hc, if_neg hr, if_neg hu, if_neg ht, if_neg hw, hf]
    simp only
    rw [if_pos ha]
  · have htg : tgtsSpec exLs K = [] := rfl
    have hwa : walkAll exLs.E K 0 [] = ([], 0) := rfl
    have hb := walkTo_spec (E := exLs.E) (K := K) (u := 0) (t := .vtx (fun v => v == 0))
      ⟨0, [], 0, rfl, ⟨rfl, Or.inl rfl⟩, by simp [Goal]⟩
    have hlen := hb.2.2 [] 0 ⟨rfl, Or.inl rfl⟩ (by simp [Goal])
    have hnil : (walkTo exLs.E K 0 (.vtx (fun v => v == 0))).1 = [] := by simpa using hlen
    have hl : ∃ x ∈ exLs.E, x.src = 0 ∧ x.dst = 0 := ⟨⟨0, 0, ef0⟩, by simp [exLs], rfl, rfl⟩
    have hcyc : lassoCycle exLs K 0 (tgtsSpec exLs K) = [Classical.choose hl] := by
      unfold lassoCycle
      rw [htg, hwa]
      simp only [List.nil_append]
      rw [hnil]
      simp only
      rw [dif_pos hl]
    show ¬ ∃ x ∈ lassoCycle exLs K 0 (tgtsSpec exLs K), x.f.an 0 = true
    rw [hcyc]
    intro ⟨x, hx, han⟩
    rw [List.mem_singleton] at hx
    obtain ⟨hmem, h1, h2⟩ := Classical.choose_spec hl
    rw [← hx] at h1 h2 hmem
    simp only [exLs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rw [h] at h1 h2 han <;> simp_all [efAn, ef0]

/-! ## 6. The fuel: more fuel gives the same state -/

/-- `search` with the run of fuel `k` and with the run of fuel `k'` give the same state, when the
first ends without the stop flag and the two runs agree on every run that ends without it. -/
theorem search_mono (g : Gr) (L : Nat → Bool) (r r' : Word → Nat → St → St)
    (hr : ∀ fr base st, st.stop = true → (r fr base st).stop = true)
    (heq : ∀ fr base st, (r fr base st).stop = false → r' fr base st = r fr base st)
    (fr : Word) (st0 : St) :
    ∀ (l : List Nat) (st : St),
      (l.foldl (fun st' v0 => if st'.W v0 = fr then r fr st0.CS.length (visit g L st' v0) else st')
        st).stop = false →
      l.foldl (fun st' v0 => if st'.W v0 = fr then r' fr st0.CS.length (visit g L st' v0) else st') st =
        l.foldl (fun st' v0 => if st'.W v0 = fr then r fr st0.CS.length (visit g L st' v0) else st') st := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons v l ih =>
    intro st h
    simp only [List.foldl_cons] at h ⊢
    by_cases hv : st.W v = fr
    · rw [if_pos hv] at h
      rw [if_pos hv, if_pos hv]
      have hs : (r fr st0.CS.length (visit g L st v)).stop = false := by
        cases hx : (r fr st0.CS.length (visit g L st v)).stop
        · rfl
        · rw [search_stop g L r hr fr st0 l _ hx] at h; cases h
      rw [heq _ _ _ hs]
      exact ih _ h
    · rw [if_neg hv] at h
      rw [if_neg hv, if_neg hv]
      exact ih _ h

/-- The state after the pop of a root, with the runner `r` for the nested search. -/
def rootSt (g : Gr) (L : Nat → Bool) (r : Word → Nat → St → St) (st : St) (cs : List Frame)
    (rs : List (Nat × Bits)) (p : Nat) (a : Bits) : St :=
  { (match dec g a with
      | .refine rm =>
        search g L r ((members st p).filter (fun v => !rm v)) .fresh
          { st with CS := cs, RS := rs, W := refineW st.W (members st p) rm }
      | d => markDec { st with CS := cs, RS := rs } (members st p) d) with vn := p }

/-- A run that ends within the fuel `k` (stop flag false) gives the same state with every fuel
`k' >= k`. So the results of M (`m_acc`, `m_some`, `m_noleads`) and LS do not depend on the fuel
once it is enough. This is not a bound: that some fuel is enough is NOT PROVED. -/
theorem run_mono (g : Gr) (L : Nat → Bool) : ∀ (k : Nat) (fr : Word) (base : Nat) (st : St),
    (run g L k fr base st).stop = false → ∀ k', k ≤ k' → run g L k' fr base st = run g L k fr base st := by
  intro k
  induction k with
  | zero => intro fr base st h; simp [run] at h
  | succ k ih =>
    intro fr base st h k' hk
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    have hk' : k ≤ k'' := by omega
    cases h1 : st.stop
    case true => simp [run, h1] at h
    case false =>
    by_cases h2 : st.CS.length ≤ base
    · rw [run_eq_base h1 h2, run_eq_base h1 h2]
    cases hc : st.CS with
    | nil => rw [hc] at h2; simp at h2
    | cons f cs =>
      cases hl : f.list with
      | cons e rest =>
        obtain ⟨w, b⟩ := e
        cases hw : isComplete (st.W w)
        · by_cases hf : st.W w = fr
          · rw [run_eq_visit h1 h2 hc hl hw hf] at h ⊢
            rw [run_eq_visit h1 h2 hc hl hw hf]
            exact ih _ _ _ h _ hk'
          · cases hW : st.W w with
            | live pw =>
              have hf' : Word.live pw ≠ fr := fun e => hf (hW.trans e)
              rw [run_eq_merge h1 h2 hc hl hW hf'] at h ⊢
              rw [run_eq_merge h1 h2 hc hl hW hf']
              exact ih _ _ _ h _ hk'
            | dead => rw [hW] at hw; cases hw
            | acc => rw [hW] at hw; cases hw
            | zero =>
              rw [hc] at h2; simp only [List.length_cons] at h2
              rw [hW] at hf
              simp [run, h1, hc, hl, hw, hf, hW, h2, isComplete] at h
            | fresh =>
              rw [hc] at h2; simp only [List.length_cons] at h2
              rw [hW] at hf
              simp [run, h1, hc, hl, hw, hf, hW, h2, isComplete] at h
        · rw [run_eq_skip h1 h2 hc hl hw] at h ⊢
          rw [run_eq_skip h1 h2 hc hl hw]
          exact ih _ _ _ h _ hk'
      | nil =>
        cases hrs : st.RS with
        | nil =>
          rw [hc] at h2; simp only [List.length_cons] at h2
          simp [run, h1, hc, hl, hrs, h2] at h
        | cons e rs =>
          obtain ⟨p, a⟩ := e
          by_cases hr : st.W f.v = .live p
          · have hroot : ∀ k0, run g L (k0 + 1) fr base st =
                run g L k0 fr base (rootSt g L (run g L k0) st cs rs p a) :=
              fun k0 => run_eq_root h1 h2 hc hl hrs hr
            rw [hroot] at h ⊢
            rw [hroot]
            have hXs : (rootSt g L (run g L k) st cs rs p a).stop = false := by
              cases hx : (rootSt g L (run g L k) st cs rs p a).stop
              · rfl
              · rw [run_stop g L k _ _ _ hx] at h; cases h
            have hX' : rootSt g L (run g L k'') st cs rs p a = rootSt g L (run g L k) st cs rs p a := by
              cases hd : dec g a with
              | refine rm =>
                have hs2 : (search g L (run g L k) ((members st p).filter (fun v => !rm v)) .fresh
                    { st with CS := cs, RS := rs, W := refineW st.W (members st p) rm }).stop = false := by
                  unfold rootSt at hXs; rw [hd] at hXs; exact hXs
                simp only [rootSt, hd]
                unfold search at hs2 ⊢
                rw [search_mono g L (run g L k) (run g L k'') (run_stop g L k)
                  (fun fr base st hs => ih fr base st hs k'' hk') _ _ _ _ hs2]
              | reject => simp only [rootSt, hd]
              | acc => simp only [rootSt, hd]
              | dfr => simp only [rootSt, hd]
            rw [hX']
            exact ih _ _ _ h _ hk'
          · cases hcs : cs with
            | nil =>
              have h2' : ¬ 1 ≤ base := by rw [hc, hcs] at h2; simp at h2; omega
              simp [run, h1, hc, hl, hrs, hr, hcs, h2'] at h
            | cons f1 cs' =>
              rw [hcs] at hc
              rw [run_eq_nonroot h1 h2 hc hl hrs hr] at h ⊢
              rw [run_eq_nonroot h1 h2 hc hl hrs hr]
              exact ih _ _ _ h _ hk'

/-- The state of the method does not depend on the fuel once it is enough. -/
theorem method_mono (g : Gr) (n : Nat) (A : Nat → Bool) (fuel : Nat)
    (hs : (methodSt g n A fuel).stop = false) (fuel' : Nat) (hf : fuel ≤ fuel') :
    methodSt g n A fuel' = methodSt g n A fuel := by
  unfold methodSt top search at *
  exact search_mono g _ _ _ (run_stop g _ fuel)
    (fun fr base st h => run_mono g _ fuel fr base st h fuel' hf) _ _ _ _ hs

end Talia.LiveSearch
