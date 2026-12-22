import Talia.Ref.Agree

/-!
# Two graphs with one shape have one verdict

The rewrite changes the names of the steps and the names of the asserts. It changes no
state. `explore_agree` says: when the two successor functions give the same steps up to the
names, the two searches give the same graph up to the names. `verdictOf_agree` says: two
models with such graphs, and readings that agree, have verdicts that agree. A temporal
property reads the names of the fair actions, so the map of the names must be injective on
the names that the model has.
-/

namespace Talia.Ref

/-- A step with the new names. -/
def mapOut (φ : Label → Label) (o : StepOut) : StepOut :=
  { next := o.next, labels := o.labels.map φ, stop := o.stop }

/-- A step of a graph with the new names. -/
def mapEdge (φ : Label → Label) (e : Edge) : Edge := (e.1, e.2.1, e.2.2.map φ)

/-- An assert of a graph with the new name. -/
def mapEvent (ψ : String → String) (ev : Nat × String × Bool) : Nat × String × Bool :=
  (ev.1, ψ ev.2.1, ev.2.2)

/-- Two results of the successor function of one state are related: the same steps with the
step names under φ, the same asserts with the names under ψ, and each next state satisfies
Inv. -/
def SuccRel (φ : Label → Label) (ψ : String → String) (Inv : St → Prop) (r r' : Succ) : Prop :=
  r'.outs = r.outs.map (mapOut φ) ∧ r'.events = r.events.map (fun ev => (ψ ev.1, ev.2)) ∧
    ∀ o, o ∈ r.outs → Inv o.next

/-- Two graphs are related: the same states at the same places, the same steps with the step
names under φ, the same dead states, the same asserts with the names under ψ; each state
satisfies Inv; each step is between two places of the graph; the same stopped places. -/
def GraphRel (φ : Label → Label) (ψ : String → String) (Inv : St → Prop) (g g' : Graph) : Prop :=
  g'.states = g.states ∧ g'.inits = g.inits ∧ g'.edges = g.edges.map (mapEdge φ) ∧
    g'.dead = g.dead ∧ g'.events = g.events.map (mapEvent ψ) ∧
    (∀ s, s ∈ g.states.toList → Inv s) ∧
    (∀ e, e ∈ g.edges.toList → e.1 < g.states.size ∧ e.2.1 < g.states.size) ∧
    g'.stopped = g.stopped

/-! ## The search -/

/-- A read at a place of an array gives a member of the array. -/
theorem getElem!_mem {α : Type} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size) :
    a[i]! ∈ a.toList := by
  rw [getElem!_pos a i h]
  exact Array.getElem_mem_toList h

/-- `addOuts` of the steps with the new names gives the same states and the steps with the
new names. -/
theorem addOuts_map (φ : Label → Label) (i : Nat) : ∀ (outs : List StepOut) (st : Array Node)
    (ed : Array Edge), addOuts i (outs.map (mapOut φ)) (st, ed.map (mapEdge φ)) =
      ((addOuts i outs (st, ed)).1, (addOuts i outs (st, ed)).2.map (mapEdge φ))
  | [], _, _ => rfl
  | o :: rest, st, ed => by
    simp only [List.map_cons, addOuts, mapOut]
    cases st.findIdx? (fun x => x == (o.next, o.stop)) with
    | some j =>
      have h := addOuts_map φ i rest st (ed.push (i, j, o.labels))
      rw [Array.map_push] at h
      exact h
    | none =>
      have h := addOuts_map φ i rest (st.push (o.next, o.stop)) (ed.push (i, st.size, o.labels))
      rw [Array.map_push] at h
      exact h

/-- `addOuts` keeps the two invariants of the search: each state satisfies Inv, and each step
is between two places. -/
theorem addOuts_inv (Inv : St → Prop) (i : Nat) : ∀ (outs : List StepOut) (st : Array Node)
    (ed : Array Edge), (∀ o, o ∈ outs → Inv o.next) → (∀ s, s ∈ st.toList → Inv s.1) →
    (∀ e, e ∈ ed.toList → e.1 < st.size ∧ e.2.1 < st.size) → i < st.size →
    (∀ s, s ∈ (addOuts i outs (st, ed)).1.toList → Inv s.1) ∧
      (∀ e, e ∈ (addOuts i outs (st, ed)).2.toList →
        e.1 < (addOuts i outs (st, ed)).1.size ∧ e.2.1 < (addOuts i outs (st, ed)).1.size)
  | [], _, _, _, hs, he, _ => ⟨hs, he⟩
  | o :: rest, st, ed, ho, hs, he, hi => by
    simp only [addOuts]
    cases hf : st.findIdx? (fun x => x == (o.next, o.stop)) with
    | some j =>
      have hj : j < st.size := (Array.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
      refine addOuts_inv Inv i rest st (ed.push (i, j, o.labels))
        (fun x hx => ho x (by simp [hx])) hs ?_ hi
      intro e hm
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact he e hm
      · exact ⟨hi, hj⟩
    | none =>
      refine addOuts_inv Inv i rest (st.push (o.next, o.stop)) (ed.push (i, st.size, o.labels))
        (fun x hx => ho x (by simp [hx])) ?_ ?_ ?_
      · intro s hm
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hs s hm
        · exact ho o (by simp)
      · intro e hm
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rw [Array.size_push]
        rcases hm with hm | rfl
        · exact ⟨Nat.lt_succ_of_lt (he e hm).1, Nat.lt_succ_of_lt (he e hm).2⟩
        · exact ⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_self _⟩
      · rw [Array.size_push]
        exact Nat.lt_succ_of_lt hi

/-- The asserts of one state join the two lists in the same way. -/
theorem foldl_events (ψ : String → String) (n : Nat) : ∀ (evs : List (String × Bool))
    (acc : List (Nat × String × Bool)),
    (evs.map (fun ev => (ψ ev.1, ev.2))).foldl (fun acc ev => (n, ev.1, ev.2) :: acc)
        (acc.map (mapEvent ψ)) =
      (evs.foldl (fun acc ev => (n, ev.1, ev.2) :: acc) acc).map (mapEvent ψ)
  | [], _ => rfl
  | ev :: evs, acc => by
    simp only [List.map_cons, List.foldl_cons]
    exact foldl_events ψ n evs ((n, ev.1, ev.2) :: acc)

/-- Two records of the search are related: the same place, states and dead states; the steps
and the asserts with the new names; the two invariants. -/
def SearchRel (φ : Label → Label) (ψ : String → String) (Inv : St → Prop) (x x' : Search) :
    Prop :=
  x'.next = x.next ∧ x'.states = x.states ∧ x'.edges = x.edges.map (mapEdge φ) ∧
    x'.dead = x.dead ∧ x'.events = x.events.map (mapEvent ψ) ∧
    (∀ s, s ∈ x.states.toList → Inv s.1) ∧
    (∀ e, e ∈ x.edges.toList → e.1 < x.states.size ∧ e.2.1 < x.states.size)

/-- The two searches agree round by round. -/
theorem exploreLoop_agree (φ : Label → Label) (ψ : String → String) (Inv : St → Prop)
    (succ succ' : St → Res Succ)
    (hs : ∀ s, Inv s → AgreeR (SuccRel φ ψ Inv) (succ s) (succ' s)) :
    ∀ (fuel : Nat) (x x' : Search), SearchRel φ ψ Inv x x' →
      AgreeR (SearchRel φ ψ Inv) (exploreLoop succ fuel x) (exploreLoop succ' fuel x')
  | 0, _, _, h => AgreeR.ok h
  | fuel + 1, x, x', h => by
    obtain ⟨hn, hst, hed, hde, hev, hinv, hedge⟩ := h
    by_cases hlt : x.next < x.states.size
    · by_cases hsp : x.states[x.next]!.2 = true
      · have hlt' : x'.next < x'.states.size := by rw [hn, hst]; exact hlt
        have hsp' : x'.states[x'.next]!.2 = true := by rw [hn, hst]; exact hsp
        simp only [exploreLoop, hlt, hlt', hsp, hsp', ↓reduceIte]
        exact exploreLoop_agree φ ψ Inv succ succ' hs fuel _ _
          ⟨congrArg (· + 1) hn, hst, hed, hde, hev, hinv, hedge⟩
      have hsf : x.states[x.next]!.2 = false := by simpa using hsp
      simp only [exploreLoop, hn, hst, hed, hde, hev, hlt, hsf, Bool.false_eq_true, ↓reduceIte]
      refine AgreeR.bind (hs _ (hinv _ (getElem!_mem _ _ hlt))) (fun r r' hr => ?_)
      obtain ⟨ho, he, hio⟩ := hr
      have hinv2 := addOuts_inv Inv x.next r.outs x.states x.edges hio hinv hedge hlt
      refine exploreLoop_agree φ ψ Inv succ succ' hs fuel _ _
        ⟨rfl, ?_, ?_, ?_, ?_, hinv2.1, hinv2.2⟩
      · simp only [ho, addOuts_map]
      · simp only [ho, addOuts_map]
      · simp only [ho, List.isEmpty_map]
      · rw [he]
        exact foldl_events ψ x.next r.events x.events
    · simp only [exploreLoop, hn, hst, hlt, ↓reduceIte]
      exact AgreeR.ok ⟨hn, hst, hed, hde, hev, hinv, hedge⟩

/-- THE STOPPED PLACES of a graph are the places of the nodes with the flag (a step that fails
an action constraint reached them). -/
theorem stoppedOf_mem (ns : Array Node) (i : Nat) :
    i ∈ stoppedOf ns ↔ i < ns.size ∧ ns[i]!.2 = true := by
  simp [stoppedOf, List.mem_filter, List.mem_range]

/-- Each initial state of the search satisfies Inv. -/
theorem initStates_inv (Inv : St → Prop) : ∀ (inits : List St) (acc : Array St),
    (∀ s, s ∈ inits → Inv s) → (∀ s, s ∈ acc.toList → Inv s) →
    ∀ s, s ∈ (inits.foldl (fun acc s => if acc.contains s then acc else acc.push s) acc).toList →
      Inv s
  | [], _, _, ha => ha
  | a :: l, acc, hi, ha => by
    simp only [List.foldl_cons]
    refine initStates_inv Inv l _ (fun s hs => hi s (by simp [hs])) ?_
    intro s hs
    by_cases hc : acc.contains a = true
    · rw [if_pos hc] at hs
      exact ha s hs
    · rw [if_neg hc, Array.toList_push, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact ha s hs
      · exact hi s (by simp)

/-- THE TWO SEARCHES AGREE: when the two successor functions give related results on each
state that satisfies Inv, and each initial state satisfies Inv, the two graphs are related,
or both searches fail, or one side refuses for depth. -/
theorem explore_agree (φ : Label → Label) (ψ : String → String) (Inv : St → Prop) (budget : Nat)
    (inits : List St) (succ succ' : St → Res Succ) (hi : ∀ s, s ∈ inits → Inv s)
    (hs : ∀ s, Inv s → AgreeR (SuccRel φ ψ Inv) (succ s) (succ' s)) :
    AgreeR (GraphRel φ ψ Inv) (explore budget inits succ) (explore budget inits succ') := by
  simp only [explore]
  have hi0 : ∀ n, n ∈ ((initStates inits).map (fun s => (s, false))).toList → Inv n.1 := by
    intro n hn
    rw [Array.toList_map] at hn
    obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hn
    exact initStates_inv Inv inits #[] hi (fun s h => by simp at h) s hs'
  refine AgreeR.bind (exploreLoop_agree φ ψ Inv succ succ' hs (budget + 1) _ _
    ⟨rfl, rfl, by simp, rfl, rfl, hi0, fun e h => by simp at h⟩) (fun x x' h => ?_)
  obtain ⟨hn, hst, hed, hde, hev, hinv, hedge⟩ := h
  by_cases hc : (decide (x.next < x.states.size) || decide (x.states.size > budget)) = true
  · simp only [hn, hst, hc, ↓reduceIte]
    exact AgreeR.err _ _
  · simp only [hn, hst, hc]
    refine AgreeR.ok ⟨rfl, rfl, hed, hde, hev, fun s hs' => ?_, fun e he => ?_, rfl⟩
    · rw [Array.toList_map] at hs'
      obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hs'
      exact hinv n hn'
    · rw [Array.size_map]
      exact hedge e he

/-! ## The verdict of a property that reads no fair action -/

/-- A failure for depth is the verdict `depth`. -/
theorem refusal_deep {e : String} (h : e ∈ deepMsgs) : refusal e = .depth := by
  simp [refusal, h]

/-- The verdict of a failure is `depth` or a refusal. -/
theorem refusal_cases (e : String) : refusal e = .depth ∨ ∃ r, refusal e = .refused r := by
  unfold refusal
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- Two verdicts agree: equal, or two refusals, or a refusal for depth on one side. -/
def VAgree (v v' : Verdict) : Prop :=
  v = v' ∨ (∃ r r', v = .refused r ∧ v' = .refused r') ∨
    (v = .depth ∨ v' = .depth)

/-- The reading that the verdict of a kind takes of the body. -/
def readMode : PropKind → Mode
  | .temporal .alwaysEventually => .angle
  | _ => .framed

/-- The verdict of the kind reads the fair actions. -/
def readsFair : PropKind → Bool
  | .temporal _ => true
  | _ => false

/-- A step name of the model: a fair action, or a name on a step of the graph. -/
def LabelOf (m : Model) (l : Label) : Prop := l ∈ m.units ∨ ∃ e, e ∈ m.g.edges.toList ∧ l ∈ e.2.2

/-- Two results that agree give verdicts that agree. -/
theorem verdict_of_res {r r' : Res Verdict} (h : AgreeR VAgree r r') :
    VAgree (match (generalizing := false) r with | .ok v => v | .error e => refusal e)
      (match (generalizing := false) r' with | .ok v => v | .error e => refusal e) := by
  rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨e, e', rfl, rfl⟩ | ⟨e, he, rfl | rfl⟩
  · exact hab
  · rcases refusal_cases e with h1 | ⟨r1, h1⟩
    · exact Or.inr (Or.inr (Or.inl h1))
    · rcases refusal_cases e' with h2 | ⟨r2, h2⟩
      · exact Or.inr (Or.inr (Or.inr h2))
      · exact Or.inr (Or.inl ⟨r1, r2, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl (refusal_deep he)))
  · exact Or.inr (Or.inr (Or.inr (refusal_deep he)))

/-- Agreement passes through `mapM` over one list. -/
theorem listMapM_agree {α β : Type} (f g : α → Res β) : ∀ l : List α,
    (∀ a, a ∈ l → Agree (f a) (g a)) → Agree (l.mapM f) (l.mapM g)
  | [], _ => Agree.rfl
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact Agree.bind (h a (by simp)) (fun _ =>
      Agree.bind (listMapM_agree f g l (fun x hx => h x (by simp [hx]))) (fun _ => Agree.rfl))

/-- Agreement passes through the map of a result. -/
theorem map_agree {α β : Type} (f : α → β) {x y : Res α} (h : Agree x y) :
    Agree (f <$> x) (f <$> y) := by
  rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨e, e', rfl, rfl⟩ | ⟨e, he, rfl | rfl⟩
  · exact AgreeR.ok (congrArg f hab)
  · exact AgreeR.err e e'
  · exact AgreeR.deepL he _
  · exact AgreeR.deepR he _

/-- Agreement passes through `anyM` over a list and its map. -/
theorem anyM_agree {α α' : Type} (φ : α → α') (f : α → Res Bool) (g : α' → Res Bool) :
    ∀ l : List α, (∀ a, a ∈ l → Agree (f a) (g (φ a))) →
      Agree (l.anyM f) ((l.map φ).anyM g)
  | [], _ => by
    simp only [List.anyM, List.map_nil]
    exact Agree.rfl
  | a :: l, h => by
    simp only [List.anyM, List.map_cons]
    refine Agree.bind (h a (by simp)) (fun b => ?_)
    cases b
    · exact anyM_agree φ f g l (fun x hx => h x (by simp [hx]))
    · exact Agree.rfl

/-- The two tables of a state formula agree. -/
theorem stateTable_agree {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {m m' : Model} (hg : GraphRel φ ψ Inv m.g m'.g) (rf rf' : RF)
    (h : ∀ s, Inv s → Agree (rf.rd .framed s s) (rf'.rd .framed s s)) :
    Agree (stateTable m rf) (stateTable m' rf') := by
  obtain ⟨hst, _, _, _, _, hinv, _⟩ := hg
  unfold stateTable
  rw [hst, Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact map_agree _ (listMapM_agree _ _ _ (fun s hs => h s (hinv s hs)))

/-! ## The fair loop reads the step names in two places -/

/-- A test that does not read the step names passes through the map of the steps. -/
theorem filter_mapEdge (φ : Label → Label) (p : Edge → Bool) (h : ∀ e, p (mapEdge φ e) = p e) :
    ∀ l : List Edge, (l.map (mapEdge φ)).filter p = (l.filter p).map (mapEdge φ)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, h a, filter_mapEdge φ p h l]
    cases p a <;> rfl

/-- A function that does not read the step names does not see the map of the steps. -/
theorem map_mapEdge {γ : Type} (φ : Label → Label) (p : Edge → γ)
    (h : ∀ e, p (mapEdge φ e) = p e) : ∀ l : List Edge, (l.map (mapEdge φ)).map p = l.map p
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, h a, map_mapEdge φ p h l]

/-- `any` over a map, with a test that is equal on each member. -/
theorem any_map_congr {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool) :
    ∀ l : List α, (∀ a, a ∈ l → p (f a) = q a) → (l.map f).any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.any_cons, h a (by simp),
      any_map_congr f p q l (fun x hx => h x (by simp [hx]))]

/-- `all` over a map, with a test that is equal on each member. -/
theorem all_map_congr {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool) :
    ∀ l : List α, (∀ a, a ∈ l → p (f a) = q a) → (l.map f).all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.all_cons, h a (by simp),
      all_map_congr f p q l (fun x hx => h x (by simp [hx]))]

/-- A list of names has the new name of `u` exactly when it has `u`, when no other name of
the list has the new name of `u`. -/
theorem contains_map_inj (φ : Label → Label) (u : Label) : ∀ l : List Label,
    (∀ a, a ∈ l → φ a = φ u → a = u) → (l.map φ).contains (φ u) = l.contains u
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.contains_cons, List.contains_cons,
      contains_map_inj φ u l (fun x hx => h x (by simp [hx]))]
    by_cases hua : u = a
    · subst hua
      simp
    · have hne : φ u ≠ φ a := fun he => hua (h a (by simp) he.symm).symm
      rw [beq_eq_false_iff_ne.mpr hua, beq_eq_false_iff_ne.mpr hne]

/-- A fair action is enabled in the same states of the two graphs. -/
theorem enabledAt_map {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {g g' : Graph} (hg : GraphRel φ ψ Inv g g') (u : Label)
    (hinj : ∀ e, e ∈ g.edges.toList → ∀ a, a ∈ e.2.2 → φ a = φ u → a = u) (i : Nat) :
    enabledAt g' (φ u) i = enabledAt g u i := by
  obtain ⟨hst, _, hed, _⟩ := hg
  unfold enabledAt
  rw [hed, hst, ← Array.any_toList, ← Array.any_toList, Array.toList_map]
  refine any_map_congr _ _ _ _ (fun e he => ?_)
  show (e.1 == i && g.states[e.2.1]! != g.states[i]! && (e.2.2.map φ).contains (φ u)) =
    (e.1 == i && g.states[e.2.1]! != g.states[i]! && e.2.2.contains u)
  rw [contains_map_inj φ u e.2.2 (hinj e he)]

/-- The test of `fairLoop` on one strongly connected component. -/
def compOk (units : List Label) (en : Label → Nat → Bool) (need : Option (Nat → Nat → Bool))
    (allowed : List (Nat × Nat)) (allowedReal : List Edge) (comp : List Nat) : Bool :=
  let inside := allowed.filter (fun e => comp.contains e.1 && comp.contains e.2)
  let insideReal := allowedReal.filter (fun e => comp.contains e.1 && comp.contains e.2.1)
  !inside.isEmpty &&
  (match need with
    | none => true
    | some f => inside.any (fun e => f e.1 e.2)) &&
  units.all (fun u =>
    comp.any (fun i => !en u i) ||
    insideReal.any (fun e => e.1 != e.2.1 && e.2.2.contains u))

/-- `fairLoop` as a function of the number of states, the list of steps and the test
"enabled". -/
def fairOn (n : Nat) (es : List Edge) (en : Label → Nat → Bool) (units : List Label)
    (okState : Nat → Bool) (okEdge : Nat → Nat → Bool) (need : Option (Nat → Nat → Bool))
    (starts : List Nat) : Bool :=
  let real := es.filter (fun e => okState e.1 && okState e.2.1)
  let pf := (adjacency n (real.map (fun e => (e.1, e.2.1)))).1
  let live := reachSet n pf (starts.filter okState)
  let stutter := (List.range n).filter (fun i => okState i && okEdge i i)
  let allowedReal := real.filter (fun e => okEdge e.1 e.2.1)
  let allowed := allowedReal.map (fun e => (e.1, e.2.1)) ++ stutter.map (fun i => (i, i))
  let fb := adjacency n allowed
  (sccs n live fb.1 fb.2).any (compOk units en need allowed allowedReal)

/-- `fairLoop` is `fairOn` of the parts of the graph. -/
theorem fairLoop_eq (g : Graph) (units : List Label) (okState : Nat → Bool)
    (okEdge : Nat → Nat → Bool) (need : Option (Nat → Nat → Bool)) (starts : List Nat) :
    fairLoop g units okState okEdge need starts =
      fairOn g.states.size g.edges.toList (enabledAt g) units
        (fun i => okState i && !g.stopped.contains i) okEdge need starts := rfl

/-- The test on one component gives the same answer after the map of the names. -/
theorem compOk_map (φ : Label → Label) (units : List Label) (en en' : Label → Nat → Bool)
    (need : Option (Nat → Nat → Bool)) (allowed : List (Nat × Nat)) (ar : List Edge)
    (comp : List Nat) (hen : ∀ u, u ∈ units → ∀ i, en' (φ u) i = en u i)
    (hinj : ∀ u, u ∈ units → ∀ e, e ∈ ar → (e.2.2.map φ).contains (φ u) = e.2.2.contains u) :
    compOk (units.map φ) en' need allowed (ar.map (mapEdge φ)) comp =
      compOk units en need allowed ar comp := by
  simp only [compOk]
  rw [filter_mapEdge φ (fun e => comp.contains e.1 && comp.contains e.2.1) (fun _ => rfl)]
  congr 1
  refine all_map_congr φ _ _ units (fun u hu => ?_)
  dsimp only
  congr 1
  · exact congrArg (List.any comp) (funext fun i => by rw [hen u hu i])
  · refine any_map_congr _ _ _ _ (fun e he => ?_)
    show (e.1 != e.2.1 && (e.2.2.map φ).contains (φ u)) = (e.1 != e.2.1 && e.2.2.contains u)
    rw [hinj u hu e (List.mem_filter.mp he).1]

/-- `fairOn` gives the same answer after the map of the names. -/
theorem fairOn_map (φ : Label → Label) (n : Nat) (es : List Edge) (en en' : Label → Nat → Bool)
    (units : List Label) (hen : ∀ u, u ∈ units → ∀ i, en' (φ u) i = en u i)
    (hinj : ∀ u, u ∈ units → ∀ e, e ∈ es → ∀ a, a ∈ e.2.2 → φ a = φ u → a = u)
    (okState : Nat → Bool) (okEdge : Nat → Nat → Bool) (need : Option (Nat → Nat → Bool))
    (starts : List Nat) :
    fairOn n (es.map (mapEdge φ)) en' (units.map φ) okState okEdge need starts =
      fairOn n es en units okState okEdge need starts := by
  simp only [fairOn]
  rw [filter_mapEdge φ (fun e => okState e.1 && okState e.2.1) (fun _ => rfl),
    map_mapEdge φ (fun e => (e.1, e.2.1)) (fun _ => rfl),
    filter_mapEdge φ (fun e => okEdge e.1 e.2.1) (fun _ => rfl),
    map_mapEdge φ (fun e => (e.1, e.2.1)) (fun _ => rfl)]
  exact congrArg (List.any _) (funext fun comp =>
    compOk_map φ units en en' need _
      ((es.filter (fun e => okState e.1 && okState e.2.1)).filter (fun e => okEdge e.1 e.2.1))
      comp hen (fun u hu e he => contains_map_inj φ u e.2.2
        (hinj u hu e (List.mem_filter.mp (List.mem_filter.mp he).1).1)))

/-- THE FAIR LOOP DOES NOT SEE THE MAP OF THE NAMES, when no step name of the graph other
than a fair action has the new name of the fair action. -/
theorem fairLoop_map {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {g g' : Graph} (hg : GraphRel φ ψ Inv g g') (units : List Label)
    (hinj : ∀ u, u ∈ units → ∀ e, e ∈ g.edges.toList → ∀ a, a ∈ e.2.2 → φ a = φ u → a = u)
    (okState : Nat → Bool) (okEdge : Nat → Nat → Bool) (need : Option (Nat → Nat → Bool))
    (starts : List Nat) :
    fairLoop g' (units.map φ) okState okEdge need starts =
      fairLoop g units okState okEdge need starts := by
  have hen : ∀ u, u ∈ units → ∀ i, enabledAt g' (φ u) i = enabledAt g u i :=
    fun u hu i => enabledAt_map hg u (hinj u hu) i
  obtain ⟨hst, _, hed, _, _, _, _, hsp⟩ := hg
  rw [fairLoop_eq, fairLoop_eq, hst, hed, hsp, Array.toList_map]
  exact fairOn_map φ _ _ _ _ units hen hinj _ okEdge need starts

/-- The fair loop of two models with related graphs. -/
theorem fairLoop_model {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {m m' : Model} (hg : GraphRel φ ψ Inv m.g m'.g)
    (hu : m'.units = m.units.map φ ∧
      ∀ a b, LabelOf m a → LabelOf m b → φ a = φ b → a = b)
    (okState : Nat → Bool) (okEdge : Nat → Nat → Bool) (need : Option (Nat → Nat → Bool))
    (starts : List Nat) :
    fairLoop m'.g m'.units okState okEdge need starts =
      fairLoop m.g m.units okState okEdge need starts := by
  rw [hu.1]
  exact fairLoop_map hg m.units
    (fun u hm e he a ha h => hu.2 a u (Or.inr ⟨e, he, ha⟩) (Or.inl hm) h) okState okEdge need starts

/-- A member of a list with no duplicate is a member of the list. -/
theorem mem_of_mem_loop {α : Type} (r : α → α → Bool) (x : α) : ∀ (as bs : List α),
    x ∈ List.eraseDupsBy.loop r as bs → x ∈ as ∨ x ∈ bs
  | [], bs, h => by
    simp only [List.eraseDupsBy.loop] at h
    exact Or.inr (List.mem_reverse.mp h)
  | a :: as, bs, h => by
    simp only [List.eraseDupsBy.loop] at h
    cases hb : bs.any (r a) with
    | true =>
      rw [hb] at h
      rcases mem_of_mem_loop r x as bs h with h1 | h1
      · exact Or.inl (by simp [h1])
      · exact Or.inr h1
    | false =>
      rw [hb] at h
      rcases mem_of_mem_loop r x as (a :: bs) h with h1 | h1
      · exact Or.inl (by simp [h1])
      · rcases List.mem_cons.mp h1 with h2 | h2
        · exact Or.inl (by simp [h2])
        · exact Or.inr h2

/-- A member of `eraseDups` is a member of the list. -/
theorem mem_of_mem_eraseDups {α : Type} [BEq α] (x : α) (l : List α) (h : x ∈ l.eraseDups) :
    x ∈ l := by
  rcases mem_of_mem_loop (fun a b => a == b) x l [] h with h1 | h1
  · exact h1
  · simp at h1

/-- The two tables of a reading on the steps agree. -/
theorem edgeTable_agree {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {m m' : Model} (hg : GraphRel φ ψ Inv m.g m'.g) (rf rf' : RF) (mode : Mode)
    (h : ∀ s t, Inv s → Inv t → Agree (rf.rd mode s t) (rf'.rd mode s t)) :
    Agree (edgeTable m rf mode) (edgeTable m' rf' mode) := by
  obtain ⟨hst, _, hed, _, _, hinv, hedge, _⟩ := hg
  unfold edgeTable
  dsimp only
  rw [hst, hed, Array.toList_map, map_mapEdge φ (fun e => (e.1, e.2.1)) (fun _ => rfl)]
  refine listMapM_agree _ _ _ (fun pr hpr => ?_)
  have hb : pr.1 < m.g.states.size ∧ pr.2 < m.g.states.size := by
    rcases List.mem_append.mp (mem_of_mem_eraseDups _ _ hpr) with h1 | h1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      exact hedge e he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      exact ⟨List.mem_range.mp hi, List.mem_range.mp hi⟩
  exact Agree.bind (h _ _ (hinv _ (getElem!_mem _ _ hb.1)) (hinv _ (getElem!_mem _ _ hb.2)))
    (fun _ => Agree.rfl)

/-! ## The verdict -/

/-- THE TWO VERDICTS AGREE: two models with related graphs and the same deadlock option, and
readings that agree on the states that satisfy Inv, have verdicts that agree. A temporal
property reads the fair actions: for it, the fair actions of the second model are the new
names of the fair actions of the first, and the map of the names is injective on the step
names of the model. -/
theorem verdictOf_agree {φ : Label → Label} {ψ : String → String} {Inv : St → Prop} {m m' : Model}
    (hg : GraphRel φ ψ Inv m.g m'.g) (hd : m'.allowDeadlock = m.allowDeadlock)
    (kind : PropKind) (step goalStep : Bool) (rf rf' rfg rfg' : RF)
    (hrf : ∀ s t, Inv s → Inv t → Agree (rf.rd (readMode kind) s t) (rf'.rd (readMode kind) s t))
    (hgoal : ∀ s, Inv s → Agree (rfg.rd .framed s s) (rfg'.rd .framed s s))
    (hu : readsFair kind = true → m'.units = m.units.map φ ∧
      ∀ a b, LabelOf m a → LabelOf m b → φ a = φ b → a = b) :
    VAgree (verdictOf m kind step goalStep rf rfg) (verdictOf m' kind step goalStep rf' rfg') := by
  have hg0 := hg
  obtain ⟨hst, hin, hed, hde, _, hinv, hedge, _⟩ := hg0
  have hb : m'.blocked = m.blocked := by simp only [Model.blocked, hd, hde]
  unfold verdictOf
  refine verdict_of_res ?_
  cases kind with
  | refused r => exact AgreeR.ok (Or.inl rfl)
  | invariant =>
    dsimp only
    rw [hst, hed, hb, Array.toList_map]
    refine AgreeR.cond step ?_ ?_
    · refine Agree.bind (anyM_agree (mapEdge φ) _ _ _ (fun e he => ?_))
        (fun _ => AgreeR.ok (Or.inl rfl))
      have hi1 := hinv _ (getElem!_mem _ _ (hedge e he).1)
      have hi2 := hinv _ (getElem!_mem _ _ (hedge e he).2)
      exact AgreeR.cond _ Agree.rfl (Agree.bind (hrf _ _ hi1 hi2) (fun _ => Agree.rfl))
    · exact Agree.bind (stateTable_agree hg rf rf' (fun s hs => hrf s s hs hs))
        (fun _ => AgreeR.ok (Or.inl rfl))
  | reach =>
    dsimp only
    rw [hb]
    exact AgreeR.cond step (AgreeR.ok (Or.inl rfl))
      (Agree.bind (stateTable_agree hg rf rf' (fun s hs => hrf s s hs hs))
        (fun _ => AgreeR.ok (Or.inl rfl)))
  | temporal shape =>
    cases shape with
    | alwaysEventually =>
      dsimp only
      rw [hb]
      refine AgreeR.cond _ (AgreeR.ok (Or.inl rfl)) ?_
      refine Agree.bind (edgeTable_agree hg rf rf' .angle hrf) (fun tb => AgreeR.ok (Or.inl ?_))
      rw [hst, fairLoop_model hg (hu rfl)]
    | eventuallyAlways =>
      dsimp only
      rw [hb]
      refine AgreeR.cond _ (AgreeR.ok (Or.inl rfl)) ?_
      refine Agree.bind (edgeTable_agree hg rf rf' .framed hrf) (fun tb => AgreeR.ok (Or.inl ?_))
      rw [hst, fairLoop_model hg (hu rfl)]
    | always =>
      dsimp only
      rw [hb]
      refine AgreeR.cond _ (AgreeR.ok (Or.inl rfl)) ?_
      exact AgreeR.cond step (AgreeR.ok (Or.inl rfl))
        (Agree.bind (stateTable_agree hg rf rf' (fun s hs => hrf s s hs hs))
          (fun _ => AgreeR.ok (Or.inl rfl)))
    | eventually =>
      dsimp only
      rw [hb]
      refine AgreeR.cond _ (AgreeR.ok (Or.inl rfl)) ?_
      refine AgreeR.cond step (AgreeR.ok (Or.inl rfl)) ?_
      refine Agree.bind (stateTable_agree hg rf rf' (fun s hs => hrf s s hs hs))
        (fun tb => AgreeR.ok (Or.inl ?_))
      rw [hin, fairLoop_model hg (hu rfl)]
    | leadsTo =>
      dsimp only
      rw [hb]
      refine AgreeR.cond _ (AgreeR.ok (Or.inl rfl)) ?_
      refine AgreeR.cond _ (AgreeR.ok (Or.inl rfl)) ?_
      refine Agree.bind (stateTable_agree hg rf rf' (fun s hs => hrf s s hs hs)) (fun ta => ?_)
      refine Agree.bind (stateTable_agree hg rfg rfg' hgoal) (fun tb => AgreeR.ok (Or.inl ?_))
      rw [hst, fairLoop_model hg (hu rfl)]

end Talia.Ref
