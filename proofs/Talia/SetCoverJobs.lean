import Talia.SetCovers

namespace Talia

open MapValue (Covers)
open EncoderSimplifications

section Consumers

variable {S Aux K : Type} {read : S → K → Bool} {i : Nat}
variable {ts : List (SymbolicValuation S Aux → K)} {v : SymbolicValuation S Aux}

theorem cover_forall_iff (h : FrameCover read i ts v) (body : K → Prop) :
    setRefines (read (v.state i)) body ↔ ∀ t ∈ ts, read (v.state i) (t v) = true → body (t v) := by
  rw [forall_cover_iff body h]
  constructor
  · exact fun f t ht d => f (t v) (List.mem_map_of_mem ht) d
  · intro f k hk d
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
    exact f t ht d

theorem cover_exists_iff (h : FrameCover read i ts v) (body : K → Prop) :
    (∃ k, read (v.state i) k = true ∧ body k) ↔ ∃ t ∈ ts, read (v.state i) (t v) = true ∧ body (t v) := by
  rw [exists_cover_iff body h]
  constructor
  · rintro ⟨k, hk, d, b⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
    exact ⟨t, ht, d, b⟩
  · rintro ⟨t, ht, d, b⟩
    exact ⟨t v, List.mem_map_of_mem ht, d, b⟩

theorem cover_not_exists_iff (h : FrameCover read i ts v) (body : K → Prop) :
    (¬ ∃ k, read (v.state i) k = true ∧ body k) ↔
      ∀ t ∈ ts, read (v.state i) (t v) = true → ¬ body (t v) := by
  rw [cover_exists_iff h body]
  exact ⟨fun n t ht d b => n ⟨t, ht, d, b⟩, fun a ⟨t, ht, d, b⟩ => a t ht d b⟩

theorem cover_conjunction_iff (h : FrameCover read i ts v) (body : K → Prop) :
    setRefines (read (v.state i)) body ↔
      ts.foldr (fun t rest => (read (v.state i) (t v) = true → body (t v)) ∧ rest) True := by
  rw [cover_forall_iff h body]
  exact forall_list_iff_conjunction (fun t => read (v.state i) (t v) = true → body (t v)) ts

theorem cover_disjunction_iff (h : FrameCover read i ts v) (body : K → Prop) :
    (∃ k, read (v.state i) k = true ∧ body k) ↔
      ts.foldr (fun t rest => (read (v.state i) (t v) = true ∧ body (t v)) ∨ rest) False := by
  rw [cover_exists_iff h body]
  exact exists_list_iff_disjunction (fun t => read (v.state i) (t v) = true ∧ body (t v)) ts

theorem cover_items_guard_at (h : FrameCover read i ts v) :
    ItemsGuard (read (v.state i)) (ts.map (· v)) (fun k => read (v.state i) k = true) :=
  cover_items_guard h

theorem cover_sites_iff (h : FrameCover read i ts v) (active : SymbolicValuation S Aux → Prop)
    {written : (SymbolicValuation S Aux → K) → List (SymbolicValuation S Aux → K → Prop)}
    {quantified : List (SymbolicValuation S Aux → K → Prop)} {error : SymbolicValuation S Aux → K → Prop}
    (means : SitesMean (fun w => read (w.state i)) ts written quantified error v) :
    ((∃ e ∈ writtenSites active ts (fun w k => read (w.state i) k = true) written, e v) ↔
      ∃ e ∈ quantifiedSites active (fun w => read (w.state i)) quantified, e v) ∧
    ((∀ e ∈ writtenSites active ts (fun w k => read (w.state i) k = true) written, ¬ e v) ↔
      ∀ e ∈ quantifiedSites active (fun w => read (w.state i)) quantified, ¬ e v) :=
  written_sites_iff (cover_items_guard h) means

end Consumers

section Jobs

variable {P S Aux K : Type}

theorem cover_bounded_rewrite {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S}
    {depth : Nat} (sound : plan.Sound p depth) {i : Nat} (hi : i ≤ depth)
    (body : SymbolicValuation S Aux → K → Prop) :
    BoundedRewrite p depth (fun v => setRefines (plan.read (v.state i)) (body v))
      (fun v => ∀ t ∈ plan.covers i, plan.read (v.state i) (t v) = true → body v (t v)) ∧
    BoundedRewrite p depth (fun v => ∃ k, plan.read (v.state i) k = true ∧ body v k)
      (fun v => ∃ t ∈ plan.covers i, plan.read (v.state i) (t v) = true ∧ body v (t v)) :=
  ⟨bounded_rewrite fun v path => cover_forall_iff (plan_covers sound v path i hi) (body v),
    bounded_rewrite fun v path => cover_exists_iff (plan_covers sound v path i hi) (body v)⟩

theorem expanded_steps_iff {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S}
    {depth : Nat} (sound : plan.Sound p depth) (rewritten : Nat → SymbolicValuation S Aux → Prop)
    (same : ∀ v i, i < depth → FrameCover plan.read i (plan.covers i) v →
      (rewritten i v ↔ (p v.auxiliary).stepAssertion (v.selector i) (v.state i) (v.state (i + 1))))
    (v : SymbolicValuation S Aux) :
    v.OnPath p depth ↔ (p v.auxiliary).system.init (v.state 0) ∧ ∀ i < depth, rewritten i v := by
  constructor
  · intro path
    refine ⟨path.1, fun i hi => (same v i hi (plan_covers sound v path i (by omega))).mpr (path.2 i hi)⟩
  · rintro ⟨init, steps⟩
    have prefixes : ∀ j ≤ depth, (p v.auxiliary).pathAssertions j v.state v.selector := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨init, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ j ih =>
        intro hj
        have before := ih (by omega)
        have covered := plan_covers_prefix sound j (by omega) v before
        refine ⟨init, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
        · exact before.2 i lt
        · exact (same v i (by omega) covered).mp (steps i (by omega))
    exact prefixes depth (Nat.le_refl _)

private theorem reach_stutter {M : Sys S} {s : S} (h : M.Reach s) : ∃ n, M.withStutter.ReachAt n s := by
  refine Sys.Reach.induct (M := M) (motive := fun x => ∃ n, M.withStutter.ReachAt n x)
    (fun x hx => ⟨0, hx⟩) ?_ s h
  rintro x y _ ⟨n, hn⟩ step
  exact ⟨n + 1, x, hn, Or.inr step⟩

theorem reach_iff_path (p : Aux → SymbolicProgram P S) (aux : Aux) (s : S) :
    (p aux).system.toSys.Reach s ↔
      ∃ (d : Nat) (v : SymbolicValuation S Aux), v.auxiliary = aux ∧ v.OnPath p d ∧ v.state d = s := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := reach_stutter h
    obtain ⟨state, selector, path, last⟩ := ((p aux).pathAssertions_iff_reachAt n s).mpr hn
    exact ⟨n, ⟨state, selector, aux⟩, rfl, path, last⟩
  · rintro ⟨d, v, rfl, path, rfl⟩
    exact SymbolicProgram.prefix_reach path d (Nat.le_refl _)

theorem cover_state_job {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S}
    (sound : ∀ d, plan.Sound p d) (aux : Aux) (body : S → K → Prop) :
    StateJob (p aux).system.toSys (fun s => setRefines (plan.read s) (body s)) ↔
      ∀ (d : Nat) (v : SymbolicValuation S Aux), v.auxiliary = aux → v.OnPath p d →
        ∀ t ∈ plan.covers d, plan.read (v.state d) (t v) = true → body (v.state d) (t v) := by
  constructor
  · intro job d v hv path
    have reach := (reach_iff_path p aux _).mpr ⟨d, v, hv, path, rfl⟩
    exact (cover_forall_iff (plan_covers (sound d) v path d (Nat.le_refl _)) _).mp (job _ reach)
  · intro all s reach
    obtain ⟨d, v, hv, path, rfl⟩ := (reach_iff_path p aux s).mp reach
    exact (cover_forall_iff (plan_covers (sound d) v path d (Nat.le_refl _)) _).mpr (all d v hv path)

theorem cover_reach_job {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S}
    (sound : ∀ d, plan.Sound p d) (aux : Aux) (body : S → K → Prop) :
    ReachJob (p aux).system.toSys (fun s => ∃ k, plan.read s k = true ∧ body s k) ↔
      ∃ (d : Nat) (v : SymbolicValuation S Aux), v.auxiliary = aux ∧ v.OnPath p d ∧
        ∃ t ∈ plan.covers d, plan.read (v.state d) (t v) = true ∧ body (v.state d) (t v) := by
  constructor
  · rintro ⟨s, reach, found⟩
    obtain ⟨d, v, hv, path, rfl⟩ := (reach_iff_path p aux s).mp reach
    exact ⟨d, v, hv, path, (cover_exists_iff (plan_covers (sound d) v path d (Nat.le_refl _)) _).mp found⟩
  · rintro ⟨d, v, hv, path, found⟩
    exact ⟨_, (reach_iff_path p aux _).mpr ⟨d, v, hv, path, rfl⟩,
      (cover_exists_iff (plan_covers (sound d) v path d (Nat.le_refl _)) _).mpr found⟩

def expandedAt (plan : SetCoverPlan S Aux K) (p : Aux → SymbolicProgram P S) (aux : Aux)
    (body : S → K → Prop) (s : S) : Prop :=
  ∀ (d : Nat) (v : SymbolicValuation S Aux), v.auxiliary = aux → v.OnPath p d → v.state d = s →
    ∀ t ∈ plan.covers d, plan.read s (t v) = true → body s (t v)

theorem cover_jobs {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S}
    (sound : ∀ d, plan.Sound p d) (aux : Aux) (body : S → K → Prop) :
    JobRewrite (p aux).system.toSys (fun s => setRefines (plan.read s) (body s))
      (expandedAt plan p aux body) := by
  apply job_rewrite
  intro s reach
  constructor
  · intro all d v hv path last
    subst last
    exact (cover_forall_iff (plan_covers (sound d) v path d (Nat.le_refl _)) _).mp all
  · intro expanded
    obtain ⟨d, v, hv, path, rfl⟩ := (reach_iff_path p aux s).mp reach
    exact (cover_forall_iff (plan_covers (sound d) v path d (Nat.le_refl _)) _).mpr
      (expanded d v hv path rfl)

end Jobs

section Boundaries

variable {P S Aux K : Type}

theorem proposal_cover {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S} {depth : Nat}
    (sound : plan.Sound p depth) {d : Nat} (hd : d < depth) {v : SymbolicValuation S Aux}
    (before : (p v.auxiliary).pathAssertions d v.state v.selector)
    {a : SymbolicAction S} (ha : a ∈ (p v.auxiliary).actions) (nz : a.id ≠ 0)
    (guard : a.guard (v.state d)) :
    Covers (plan.read (a.next (v.state d))) ((plan.covers (d + 1)).map (· v)) := by
  have covered := plan_covers_prefix sound d (by omega) v before
  obtain ⟨us, joined, sub⟩ := sound.2.1 d hd
  rcases sound.2.2.2 v d hd before covered a ha nz guard with keep | ⟨e, he, value, premises⟩
  · rw [keep]
    exact covers_mono (covers_mono covered (joinCovers_base joined)) sub
  · obtain ⟨ce, hc, sub'⟩ := joinCovers_write joined e he
    rw [value]
    exact covers_mono (covers_mono (SetExpr.cover_sound e v ce premises hc) sub') sub

theorem proposal_question_iff {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S} {depth : Nat}
    (sound : plan.Sound p depth) {d : Nat} (hd : d < depth)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (action : SymbolicValuation S Aux → SymbolicAction S) (body : SymbolicValuation S Aux → K → Prop)
    (around : Prop → SymbolicValuation S Aux → Prop) :
    (∃ v, SymbolicContext p d constraints retained v ∧ action v ∈ (p v.auxiliary).actions ∧
      (action v).id ≠ 0 ∧ (action v).guard (v.state d) ∧
      around (setRefines (plan.read ((action v).next (v.state d))) (body v)) v) ↔
    (∃ v, SymbolicContext p d constraints retained v ∧ action v ∈ (p v.auxiliary).actions ∧
      (action v).id ≠ 0 ∧ (action v).guard (v.state d) ∧
      around (∀ t ∈ plan.covers (d + 1), plan.read ((action v).next (v.state d)) (t v) = true →
        body v (t v)) v) := by
  have same : ∀ v, SymbolicContext p d constraints retained v → action v ∈ (p v.auxiliary).actions →
      (action v).id ≠ 0 → (action v).guard (v.state d) →
      (setRefines (plan.read ((action v).next (v.state d))) (body v) ↔
        ∀ t ∈ plan.covers (d + 1), plan.read ((action v).next (v.state d)) (t v) = true → body v (t v)) := by
    intro v h ha nz g
    have cov := proposal_cover sound hd h.1 ha nz g
    rw [forall_cover_iff _ cov]
    constructor
    · exact fun f t ht dd => f (t v) (List.mem_map_of_mem ht) dd
    · intro f k hk dd
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact f t ht dd
  constructor
  · rintro ⟨v, h, ha, nz, g, q⟩
    exact ⟨v, h, ha, nz, g, by rwa [← propext (same v h ha nz g)]⟩
  · rintro ⟨v, h, ha, nz, g, q⟩
    exact ⟨v, h, ha, nz, g, by rwa [propext (same v h ha nz g)]⟩

private def boxProgram : Unit → SymbolicProgram Unit (Bool → Bool) :=
  fun _ => ⟨[()], fun _ => True, fun _ => SetValue.empty, [⟨1, fun _ => True, fun s => SetValue.insert s true⟩]⟩

private def boxProposal (v : SymbolicValuation (Bool → Bool) Unit) : Bool → Bool :=
  SetValue.insert (v.state 0) true

private def boxError (v : SymbolicValuation (Bool → Bool) Unit) : Prop :=
  ∃ k, boxProposal v k = true ∧ k ≠ false

theorem post_check_cover_changes_error :
    (∀ v, SymbolicContext boxProgram 0 [] [boxError] v → Covers (boxProposal v) [false]) ∧
    (∃ v, SymbolicContext boxProgram 0 [] [] v ∧ boxError v) ∧
    ¬ ∃ v, SymbolicContext boxProgram 0 [] [] v ∧ ∃ k ∈ [false], boxProposal v k = true ∧ k ≠ false := by
  refine ⟨fun v h k hk => ?_, ?_, ?_⟩
  · have none := h.2.2 boxError (List.mem_singleton_self _)
    cases k
    · exact List.mem_singleton_self _
    · exact absurd ⟨true, hk, Bool.noConfusion⟩ none
  · refine ⟨⟨fun _ => SetValue.empty, fun _ => 0, ()⟩, ⟨⟨⟨(), List.mem_singleton_self _, trivial, rfl⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩, by simp, by simp⟩, true, ?_, Bool.noConfusion⟩
    simp [boxProposal, SetValue.insert, upd]
  · rintro ⟨_, _, k, hk, _, ne⟩
    exact ne (List.mem_singleton.mp hk)

theorem havoc_needs_own_cover :
    let M : Sys (Bool → Bool) := ⟨fun s => s = SetValue.empty, fun s t => t = s⟩
    StateJob M (fun s => Covers s []) ∧
      ¬ ∀ s : Bool → Bool, (∃ k, s k = true ∧ k = true) ↔ (∃ k ∈ ([] : List Bool), s k = true ∧ k = true) := by
  intro M
  refine ⟨?_, fun h => ?_⟩
  · apply Sys.Reach.induct
    · intro s hs k hk
      rw [hs] at hk
      simp [SetValue.empty] at hk
    · intro s t _ ih step
      rw [step]
      exact ih
  · obtain ⟨k, hk, _⟩ := (h fun _ => true).mp ⟨true, rfl, rfl⟩
    cases hk

theorem mapped_cover {S C J : Type} {M : Sys S} {abstract : Sys C} {obs : S → C} {readC : C → J → Bool}
    {cover : C → List J} (covered : ∀ c, abstract.Reach c → Covers (readC c) (cover c))
    (mapped : MappedReach M abstract obs) :
    ∀ x, M.Reach x → Covers (readC (obs x)) (cover (obs x)) :=
  fun x hx => covered (obs x) (mapped x hx)

theorem mapped_cover_needs_reach :
    ∃ (M : Sys Bool) (abstract : Sys (Unit → Bool)) (obs : Bool → Unit → Bool),
      (∀ c, abstract.Reach c → Covers c []) ∧ ∃ x, M.Reach x ∧ ¬ Covers (obs x) [] := by
  refine ⟨⟨fun x => x = true, fun _ _ => False⟩, ⟨fun c => c = fun _ => false, fun _ _ => False⟩,
    fun x _ => x, ?_, true, Sys.Reach.init rfl, fun h => by cases h () rfl⟩
  intro c hc
  obtain ⟨c0, h0, star⟩ := hc
  cases star with
  | refl => intro k hk; rw [h0] at hk; cases hk
  | tail _ step => exact step.elim

theorem loop_transport {read : S → K → Bool} {ts : List (SymbolicValuation S Aux → K)}
    {v : SymbolicValuation S Aux} {l d : Nat} (loop : v.state l = v.state d)
    (covered : FrameCover read l ts v) : FrameCover read d ts v := by
  unfold FrameCover at covered ⊢
  rw [← loop]
  exact covered

theorem set_eq_on_covers {a b : K → Bool} {ca cb : List K} (ha : Covers a ca) (hb : Covers b cb) :
    a = b ↔ ∀ k ∈ ca ++ cb, a k = b k := by
  constructor
  · rintro rfl _ _
    rfl
  · intro h
    funext k
    cases hak : a k <;> cases hbk : b k
    · rfl
    · have := h k (List.mem_append_right _ (hb k hbk))
      rw [hak, hbk] at this
      exact this
    · have := h k (List.mem_append_left _ (ha k hak))
      rw [hak, hbk] at this
      exact this
    · rfl

theorem borrowed_cover_eq_unsound :
    ∃ (a b : Bool → Bool) (ca : List Bool), Covers a ca ∧ (∀ k ∈ ca, a k = b k) ∧ a ≠ b := by
  refine ⟨fun k => !k, fun _ => true, [false], fun k hk => ?_, fun k hk => ?_, fun h => ?_⟩
  · cases k
    · exact List.mem_singleton_self _
    · cases hk
  · rw [List.mem_singleton.mp hk]
    rfl
  · cases congrFun h true

theorem exhaustion_changes_context :
    let p : Unit → SymbolicProgram Unit (Bool → Bool) := fun _ => ⟨[()], fun _ => True, fun _ => fun _ => true, []⟩
    let v : SymbolicValuation (Bool → Bool) Unit := ⟨fun _ => fun _ => true, fun _ => 0, ()⟩
    SymbolicContext p 0 [] [] v ∧ ¬ SymbolicContext p 0 [fun w => Covers (w.state 0) [false]] [] v := by
  intro p v
  have path : v.OnPath p 0 :=
    ⟨⟨(), List.mem_singleton_self _, trivial, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine ⟨⟨path, by simp, by simp⟩, fun h => ?_⟩
  have exhaust := h.2.1 _ (List.mem_singleton_self _)
  have bad := exhaust true rfl
  simp at bad

end Boundaries

section CoverValues

open ValueProducers

variable {J K L : Type}

theorem store_bind_cover_eq [DecidableEq K] {a : J → Bool} {ca : List J} (ha : Covers a ca)
    {b : J → L → Bool} (cb : J → List L) (hb : ∀ x, a x = true → Covers (b x) (cb x)) (f : J → L → K) :
    storePairs (ca.flatMap fun x => (cb x).map fun y => (a x && b x y, f x y)) = SetValue.bind a b f := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [storePairs_mem, SetValue.bind_mem]
  constructor
  · rintro ⟨q, hq, g, e⟩
    obtain ⟨x, _, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
    simp only [Bool.and_eq_true] at g
    exact ⟨x, g.1, y, g.2, e⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(a x && b x y, f x y), List.mem_flatMap.mpr ⟨x, ha x hx, List.mem_map_of_mem (hb x hx y hy)⟩,
      by simp [hx, hy], rfl⟩

theorem cover_pairs {S Aux : Type} {dom : K → Bool} {ts : List (SymbolicValuation S Aux → K)}
    {v : SymbolicValuation S Aux} (h : Covers dom (ts.map (· v))) :
    PairCover dom (asPairs (ts.map fun t => (dom (t v), t v))) := by
  refine ⟨fun i hi g => ?_, fun k d => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    exact g
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (h k d)
    exact ⟨(dom (t v) = true, t v), List.mem_map_of_mem (List.mem_map_of_mem ht), d, rfl⟩

theorem cover_size [DecidableEq K] {S Aux : Type} {dom : K → Bool} {ts : List (SymbolicValuation S Aux → K)}
    {v : SymbolicValuation S Aux} (h : Covers dom (ts.map (· v))) :
    HasSize dom ((firstFrom (fun _ => false) (ts.map fun t => (dom (t v), t v))).map
      fun p => if p.1 then (1 : Nat) else 0).sum :=
  first_count_size (cover_pairs h)

theorem cover_fold_eq [DecidableEq K] {S Aux V : Type} {dom : K → Bool} {ts : List (SymbolicValuation S Aux → K)}
    {v : SymbolicValuation S Aux} (h : Covers dom (ts.map (· v))) (op : K → V → V) (init : V)
    (comm : ∀ x y z, op y (op x z) = op x (op y z)) {l : List K} (nl : l.Nodup) (el : MapValue.Exact dom l) :
    (firstFrom (fun _ => false) (ts.map fun t => (dom (t v), t v))).foldr
      (fun p acc => if p.1 then op p.2 acc else acc) init = l.foldr op init :=
  first_fold_eq (cover_pairs h) op init comm nl el

theorem cover_image_min_iff {s : J → Bool} {cands : List J} (h : Covers s cands) (f : J → Int) (r : Int) :
    IsMin (SetValue.image s f) r ↔ (∃ c ∈ cands, s c = true ∧ f c = r) ∧ ∀ c ∈ cands, s c = true → r ≤ f c := by
  have pc := pair_image_cover (items_guard_pairs (cover_items_guard h)) f
  rw [pair_min_iff pc]
  simp only [List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨⟨_, ⟨c, hc, rfl⟩, g, e⟩, low⟩
    exact ⟨⟨c, hc, g, e⟩, fun c hc g => low _ ⟨c, hc, rfl⟩ g⟩
  · rintro ⟨⟨c, hc, g, e⟩, low⟩
    exact ⟨⟨_, ⟨c, hc, rfl⟩, g, e⟩, fun i ⟨c, hc, he⟩ g => by subst he; exact low c hc g⟩

theorem cover_image_max_iff {s : J → Bool} {cands : List J} (h : Covers s cands) (f : J → Int) (r : Int) :
    IsMax (SetValue.image s f) r ↔ (∃ c ∈ cands, s c = true ∧ f c = r) ∧ ∀ c ∈ cands, s c = true → f c ≤ r := by
  have pc := pair_image_cover (items_guard_pairs (cover_items_guard h)) f
  rw [pair_max_iff pc]
  simp only [List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨⟨_, ⟨c, hc, rfl⟩, g, e⟩, high⟩
    exact ⟨⟨c, hc, g, e⟩, fun c hc g => high _ ⟨c, hc, rfl⟩ g⟩
  · rintro ⟨⟨c, hc, g, e⟩, high⟩
    exact ⟨⟨_, ⟨c, hc, rfl⟩, g, e⟩, fun i ⟨c, hc, he⟩ g => by subst he; exact high c hc g⟩

end CoverValues

theorem unguarded_cover_not_equivalent :
    ∃ (s : Bool → Bool) (ts : List Bool) (body : Bool → Prop),
      Covers s ts ∧ ¬ (setRefines s body ↔ ∀ k ∈ ts, body k) := by
  refine ⟨fun k => !k, [false, true], fun k => k = false, fun k _ => by cases k <;> simp, fun h => ?_⟩
  have all := h.mp (fun k hk => by cases k <;> simp_all)
  exact Bool.noConfusion (all true (by simp))

theorem missing_member_not_equivalent :
    ∃ (s : Bool → Bool) (ts : List Bool) (body : Bool → Prop),
      ¬ (setRefines s body ↔ ∀ k ∈ ts, s k = true → body k) ∧
      ¬ ((∃ k, s k = true ∧ ¬ body k) ↔ ∃ k ∈ ts, s k = true ∧ ¬ body k) := by
  refine ⟨fun _ => true, [false], fun k => k = false, fun h => ?_, fun h => ?_⟩
  · have all := h.mpr (fun k hk _ => List.mem_singleton.mp hk)
    exact Bool.noConfusion (all true rfl)
  · obtain ⟨k, hk, _, nb⟩ := h.mp ⟨true, rfl, Bool.noConfusion⟩
    exact nb (List.mem_singleton.mp hk)

end Talia
