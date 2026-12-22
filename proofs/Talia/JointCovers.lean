import Talia.SetCoverJobs

namespace Talia

open MapValue (Covers)

section Agree

variable {Key W J : Type}

def MapAgree (a b : MapValue Key W) : Prop :=
  a.dom = b.dom ∧ ∀ k, a.dom k = true → a.value k = b.value k

theorem rowCover_of_agree {a b : MapValue Key W} {rowSet : W → J → Bool} {slots : List (Key × List J)}
    (agree : MapAgree a b) (h : RowCover b rowSet slots) : RowCover a rowSet slots := by
  intro k hk
  obtain ⟨s, hs, e, c⟩ := h k (agree.1 ▸ hk)
  exact ⟨s, hs, e, by rw [agree.2 k hk]; exact c⟩

theorem mapAgree_refl (a : MapValue Key W) : MapAgree a a := ⟨rfl, fun _ _ => rfl⟩

theorem row_read_absent_not_covered :
    ∃ (m : MapValue Bool (Bool → Bool)) (slots : List (Bool × List Bool)),
      RowCover m id slots ∧ m.dom true = false ∧ ¬ Covers (m.value true) (slots.flatMap Prod.snd) := by
  refine ⟨⟨fun _ => false, fun _ _ => true, 0⟩, [], fun k hk => by simp at hk, rfl, fun h => ?_⟩
  have := h true rfl
  simp at this

end Agree

structure JointPlan (S Aux : Type) : Type 1 where
  SetVar : Type
  Elem : SetVar → Type
  readSet : (x : SetVar) → S → Elem x → Bool
  setInits : (x : SetVar) → List (SetExpr (SymbolicValuation S Aux) (Elem x))
  setWrites : (x : SetVar) → Nat → List (SetExpr (SymbolicValuation S Aux) (Elem x))
  setCovers : (x : SetVar) → Nat → List (SymbolicValuation S Aux → Elem x)
  MapVar : Type
  Key : MapVar → Type
  keyEq : (m : MapVar) → DecidableEq (Key m)
  Item : MapVar → Type
  readMap : (m : MapVar) → S → MapValue (Key m) (Item m → Bool)
  mapInits : (m : MapVar) → List (MapWrite (SymbolicValuation S Aux) (Key m) (Item m))
  mapWrites : (m : MapVar) → Nat → List (MapWrite (SymbolicValuation S Aux) (Key m) (Item m))
  mapSlots : (m : MapVar) → Nat →
    List ((SymbolicValuation S Aux → Key m) × List (SymbolicValuation S Aux → Item m))

namespace JointPlan

variable {P S Aux : Type} (plan : JointPlan S Aux)

def Covered (i : Nat) (v : SymbolicValuation S Aux) : Prop :=
  (∀ x, FrameCover (plan.readSet x) i (plan.setCovers x i) v) ∧
  ∀ m, RowCover (plan.readMap m (v.state i)) id (slotsAt (plan.mapSlots m i) v)

def Sound (p : Aux → SymbolicProgram P S) (depth : Nat) (ok : Nat → SymbolicValuation S Aux → Prop) :
    Prop :=
  (∀ x, ∃ us, joinCovers [] (plan.setInits x) = some us ∧ ∀ t ∈ us, t ∈ plan.setCovers x 0) ∧
  (∀ x, ∀ i < depth, ∃ us, joinCovers (plan.setCovers x i) (plan.setWrites x i) = some us ∧
    ∀ t ∈ us, t ∈ plan.setCovers x (i + 1)) ∧
  (∀ m, ∃ us, joinSlots [] (plan.mapInits m) = some us ∧ ∀ s ∈ us, s ∈ plan.mapSlots m 0) ∧
  (∀ m, ∀ i < depth, ∃ us, joinSlots (plan.mapSlots m i) (plan.mapWrites m i) = some us ∧
    ∀ s ∈ us, s ∈ plan.mapSlots m (i + 1)) ∧
  (∀ v : SymbolicValuation S Aux, ∀ b ∈ (p v.auxiliary).paths, (p v.auxiliary).guard b →
    (∀ x, ∃ e ∈ plan.setInits x, plan.readSet x ((p v.auxiliary).written b) = e.eval v ∧ e.Premises v) ∧
    ∀ m, ∃ w ∈ plan.mapInits m, (letI := plan.keyEq m
      MapAgree (plan.readMap m ((p v.auxiliary).written b)) (w.eval emptyMapValue v)) ∧ w.Premises v) ∧
  (∀ v : SymbolicValuation S Aux, ∀ i < depth,
    (p v.auxiliary).pathAssertions i v.state v.selector → (∀ j ≤ i, ok j v) →
    plan.Covered i v →
    ∀ a ∈ (p v.auxiliary).actions, a.id ≠ 0 → a.guard (v.state i) →
      (∀ x, plan.readSet x (a.next (v.state i)) = plan.readSet x (v.state i) ∨
        ∃ e ∈ plan.setWrites x i, plan.readSet x (a.next (v.state i)) = e.eval v ∧ e.Premises v) ∧
      ∀ m, MapAgree (plan.readMap m (a.next (v.state i))) (plan.readMap m (v.state i)) ∨
        ∃ w ∈ plan.mapWrites m i, (letI := plan.keyEq m
          MapAgree (plan.readMap m (a.next (v.state i))) (w.eval (plan.readMap m (v.state i)) v)) ∧
          w.Premises v)

variable {plan}

theorem covers_prefix {p : Aux → SymbolicProgram P S} {depth : Nat} {ok : Nat → SymbolicValuation S Aux → Prop}
    (sound : plan.Sound p depth ok) :
    ∀ j ≤ depth, ∀ v : SymbolicValuation S Aux, (p v.auxiliary).pathAssertions j v.state v.selector →
      (∀ i < j, ok i v) → plan.Covered j v := by
  obtain ⟨setInit, setStep, mapInit, mapStep, initOk, stepOk⟩ := sound
  intro j
  induction j with
  | zero =>
    intro _ v path _
    obtain ⟨b, hb, guard, same⟩ := path.1
    obtain ⟨sets, maps⟩ := initOk v b hb guard
    refine ⟨fun x => ?_, fun m => ?_⟩
    · obtain ⟨e, he, value, premises⟩ := sets x
      obtain ⟨us, joined, sub⟩ := setInit x
      obtain ⟨ce, hc, sub'⟩ := joinCovers_write joined e he
      unfold FrameCover
      rw [same, value]
      exact covers_mono (covers_mono (SetExpr.cover_sound e v ce premises hc) sub') sub
    · letI := plan.keyEq m
      obtain ⟨w, hw, agree, premises⟩ := maps m
      obtain ⟨us, joined, sub⟩ := mapInit m
      obtain ⟨_, each⟩ := joinSlots_parts joined
      obtain ⟨sw, hs, sub'⟩ := each w hw
      rw [same]
      exact rowCover_mono (rowCover_of_agree agree (MapWrite.sound _ [] w v empty_row_cover premises hs))
        (slotsAt_mono v fun s h => sub s (sub' s h))
  | succ j ih =>
    intro hj v path oks
    have before : (p v.auxiliary).pathAssertions j v.state v.selector :=
      ⟨path.1, fun i hi => path.2 i (by omega)⟩
    have covered := ih (by omega) v before fun i hi => oks i (by omega)
    rcases path.2 j (by omega) with ⟨_, same⟩ | ⟨a, _, ha, nz, guard, next⟩
    · refine ⟨fun x => ?_, fun m => ?_⟩
      · obtain ⟨us, joined, sub⟩ := setStep x j (by omega)
        unfold FrameCover
        rw [same]
        exact covers_mono (covers_mono (covered.1 x) (joinCovers_base joined)) sub
      · letI := plan.keyEq m
        obtain ⟨us, joined, sub⟩ := mapStep m j (by omega)
        obtain ⟨base, _⟩ := joinSlots_parts joined
        rw [same]
        exact rowCover_mono (covered.2 m) (slotsAt_mono v fun s h => sub s (base s h))
    · obtain ⟨sets, maps⟩ := stepOk v j (by omega) before (fun i hi => oks i (by omega)) covered a ha nz guard
      refine ⟨fun x => ?_, fun m => ?_⟩
      · obtain ⟨us, joined, sub⟩ := setStep x j (by omega)
        unfold FrameCover
        rw [next]
        rcases sets x with keep | ⟨e, he, value, premises⟩
        · rw [keep]
          exact covers_mono (covers_mono (covered.1 x) (joinCovers_base joined)) sub
        · obtain ⟨ce, hc, sub'⟩ := joinCovers_write joined e he
          rw [value]
          exact covers_mono (covers_mono (SetExpr.cover_sound e v ce premises hc) sub') sub
      · letI := plan.keyEq m
        obtain ⟨us, joined, sub⟩ := mapStep m j (by omega)
        obtain ⟨base, each⟩ := joinSlots_parts joined
        rw [next]
        rcases maps m with keep | ⟨w, hw, agree, premises⟩
        · exact rowCover_mono (rowCover_of_agree keep (covered.2 m)) (slotsAt_mono v fun s h => sub s (base s h))
        · obtain ⟨sw, hs, sub'⟩ := each w hw
          exact rowCover_mono (rowCover_of_agree agree (MapWrite.sound _ _ w v (covered.2 m) premises hs))
            (slotsAt_mono v fun s h => sub s (sub' s h))

theorem covers {p : Aux → SymbolicProgram P S} {depth : Nat} {ok : Nat → SymbolicValuation S Aux → Prop}
    (sound : plan.Sound p depth ok) (v : SymbolicValuation S Aux) (path : v.OnPath p depth)
    (oks : ∀ i < depth, ok i v) : ∀ i ≤ depth, plan.Covered i v :=
  fun i hi => covers_prefix sound i hi v ⟨path.1, fun j hj => path.2 j (by omega)⟩
    fun j hj => oks j (by omega)

theorem covers_context {p : Aux → SymbolicProgram P S} {depth : Nat} {ok : Nat → SymbolicValuation S Aux → Prop}
    (sound : plan.Sound p depth ok) {constraints retained : List (SymbolicValuation S Aux → Prop)}
    (checks : ∀ v, SymbolicContext p depth constraints retained v → ∀ i < depth, ok i v)
    {v : SymbolicValuation S Aux} (h : SymbolicContext p depth constraints retained v) :
    ∀ i ≤ depth, plan.Covered i v :=
  covers sound v h.1 (checks v h)

theorem set_source_premises {i : Nat} {v : SymbolicValuation S Aux} (covered : plan.Covered i v)
    (y : plan.SetVar) :
    (SetExpr.source (fun w : SymbolicValuation S Aux => plan.readSet y (w.state i)) (some (plan.setCovers y i))).Premises v :=
  (source_premises (plan.readSet y) i (plan.setCovers y i) v).mpr (covered.1 y)

theorem row_source_premises {i : Nat} {v : SymbolicValuation S Aux} (covered : plan.Covered i v)
    (m : plan.MapVar) (key : SymbolicValuation S Aux → plan.Key m)
    (present : (plan.readMap m (v.state i)).dom (key v) = true) :
    (SetExpr.row (fun w : SymbolicValuation S Aux => plan.readMap m (w.state i)) key
      (some (plan.mapSlots m i))).Premises v := by
  simp only [SetExpr.Premises, Option.some.injEq]
  exact ⟨present, fun ss e => e ▸ covered.2 m⟩

theorem bounded_rewrite_at {p : Aux → SymbolicProgram P S} {depth : Nat}
    (sound : plan.Sound p depth (fun _ _ => True)) (x : plan.SetVar) {i : Nat} (hi : i ≤ depth)
    (body : SymbolicValuation S Aux → plan.Elem x → Prop) :
    BoundedRewrite p depth (fun v => setRefines (plan.readSet x (v.state i)) (body v))
      (fun v => ∀ t ∈ plan.setCovers x i, plan.readSet x (v.state i) (t v) = true → body v (t v)) ∧
    BoundedRewrite p depth (fun v => ∃ k, plan.readSet x (v.state i) k = true ∧ body v k)
      (fun v => ∃ t ∈ plan.setCovers x i, plan.readSet x (v.state i) (t v) = true ∧ body v (t v)) := by
  have cov : ∀ v, v.OnPath p depth → FrameCover (plan.readSet x) i (plan.setCovers x i) v :=
    fun v path => (covers sound v path (fun _ _ => trivial) i hi).1 x
  refine ⟨bounded_rewrite fun v path => ?_, bounded_rewrite fun v path => ?_⟩
  · rw [EncoderSimplifications.forall_cover_iff _ (cov v path)]
    constructor
    · exact fun f t ht d => f (t v) (List.mem_map_of_mem ht) d
    · intro f k hk d
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact f t ht d
  · rw [EncoderSimplifications.exists_cover_iff _ (cov v path)]
    constructor
    · rintro ⟨k, hk, d, b⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact ⟨t, ht, d, b⟩
    · rintro ⟨t, ht, d, b⟩
      exact ⟨t v, List.mem_map_of_mem ht, d, b⟩

theorem question_iff_with_checks {p : Aux → SymbolicProgram P S} {depth : Nat}
    {ok : Nat → SymbolicValuation S Aux → Prop} (sound : plan.Sound p depth ok)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (checks : ∀ v, SymbolicContext p depth constraints retained v → ∀ i < depth, ok i v)
    (x : plan.SetVar) {i : Nat} (hi : i ≤ depth) (body : SymbolicValuation S Aux → plan.Elem x → Prop)
    (around : Prop → SymbolicValuation S Aux → Prop) :
    (∃ v, SymbolicContext p depth constraints retained v ∧
      around (setRefines (plan.readSet x (v.state i)) (body v)) v) ↔
    (∃ v, SymbolicContext p depth constraints retained v ∧
      around (∀ t ∈ plan.setCovers x i, plan.readSet x (v.state i) (t v) = true → body v (t v)) v) := by
  apply question_iff
  intro v h
  rw [EncoderSimplifications.forall_cover_iff _ ((covers_context sound checks h i hi).1 x)]
  constructor
  · exact fun f t ht d => f (t v) (List.mem_map_of_mem ht) d
  · intro f k hk d
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
    exact f t ht d

theorem row_rewrite_iff {i : Nat} {v : SymbolicValuation S Aux} (covered : plan.Covered i v)
    (m : plan.MapVar) (key : SymbolicValuation S Aux → plan.Key m)
    (chosen : List ((SymbolicValuation S Aux → plan.Key m) × List (SymbolicValuation S Aux → plan.Item m)))
    (keeps : ∀ s ∈ plan.mapSlots m i, s.1 v = key v → s ∈ chosen)
    (present : (plan.readMap m (v.state i)).dom (key v) = true) (body : plan.Item m → Prop) :
    (setRefines ((plan.readMap m (v.state i)).value (key v)) body ↔
      ∀ t ∈ chosen.flatMap Prod.snd, (plan.readMap m (v.state i)).value (key v) (t v) = true → body (t v)) ∧
    ((∃ k, (plan.readMap m (v.state i)).value (key v) k = true ∧ body k) ↔
      ∃ t ∈ chosen.flatMap Prod.snd, (plan.readMap m (v.state i)).value (key v) (t v) = true ∧ body (t v)) := by
  have cov : Covers ((plan.readMap m (v.state i)).value (key v)) ((chosen.flatMap Prod.snd).map (· v)) := by
    have h := row_read_superset_covers (rowSet := id) (covered.2 m) present
      (chosen := slotsAt chosen v) (by
        intro s hs e
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact List.mem_map_of_mem (keeps t ht e))
    intro x hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp (h x hx)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
  constructor
  · rw [EncoderSimplifications.forall_cover_iff _ cov]
    constructor
    · exact fun f t ht d => f (t v) (List.mem_map_of_mem ht) d
    · intro f k hk d
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact f t ht d
  · rw [EncoderSimplifications.exists_cover_iff _ cov]
    constructor
    · rintro ⟨k, hk, d, b⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact ⟨t, ht, d, b⟩
    · rintro ⟨t, ht, d, b⟩
      exact ⟨t v, List.mem_map_of_mem ht, d, b⟩

theorem row_bounded_rewrite {p : Aux → SymbolicProgram P S} {depth : Nat}
    (sound : plan.Sound p depth (fun _ _ => True)) (m : plan.MapVar) {i : Nat} (hi : i ≤ depth)
    (key : SymbolicValuation S Aux → plan.Key m)
    (chosen : List ((SymbolicValuation S Aux → plan.Key m) × List (SymbolicValuation S Aux → plan.Item m)))
    (keeps : ∀ v, v.OnPath p depth → ∀ s ∈ plan.mapSlots m i, s.1 v = key v → s ∈ chosen)
    (present : ∀ v, v.OnPath p depth → (plan.readMap m (v.state i)).dom (key v) = true)
    (body : SymbolicValuation S Aux → plan.Item m → Prop) :
    BoundedRewrite p depth (fun v => setRefines ((plan.readMap m (v.state i)).value (key v)) (body v))
      (fun v => ∀ t ∈ chosen.flatMap Prod.snd,
        (plan.readMap m (v.state i)).value (key v) (t v) = true → body v (t v)) ∧
    BoundedRewrite p depth (fun v => ∃ k, (plan.readMap m (v.state i)).value (key v) k = true ∧ body v k)
      (fun v => ∃ t ∈ chosen.flatMap Prod.snd,
        (plan.readMap m (v.state i)).value (key v) (t v) = true ∧ body v (t v)) :=
  ⟨bounded_rewrite fun v path => (row_rewrite_iff (covers sound v path (fun _ _ => trivial) i hi) m key
      chosen (keeps v path) (present v path) (body v)).1,
    bounded_rewrite fun v path => (row_rewrite_iff (covers sound v path (fun _ _ => trivial) i hi) m key
      chosen (keeps v path) (present v path) (body v)).2⟩

theorem expanded_steps_iff {p : Aux → SymbolicProgram P S} {depth : Nat}
    {ok : Nat → SymbolicValuation S Aux → Prop} (sound : plan.Sound p depth ok)
    (rewritten : Nat → SymbolicValuation S Aux → Prop)
    (same : ∀ v i, i < depth → plan.Covered i v →
      (rewritten i v ↔ (p v.auxiliary).stepAssertion (v.selector i) (v.state i) (v.state (i + 1))))
    (v : SymbolicValuation S Aux) (oks : ∀ i < depth, ok i v) :
    v.OnPath p depth ↔ (p v.auxiliary).system.init (v.state 0) ∧ ∀ i < depth, rewritten i v := by
  constructor
  · intro path
    exact ⟨path.1, fun i hi => (same v i hi (covers sound v path oks i (by omega))).mpr (path.2 i hi)⟩
  · rintro ⟨init, steps⟩
    have prefixes : ∀ j ≤ depth, (p v.auxiliary).pathAssertions j v.state v.selector := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨init, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ j ih =>
        intro hj
        have before := ih (by omega)
        have covered := covers_prefix sound j (by omega) v before fun i hi => oks i (by omega)
        refine ⟨init, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
        · exact before.2 i lt
        · exact (same v i (by omega) covered).mp (steps i (by omega))
    exact prefixes depth (Nat.le_refl _)

theorem proposal_cover {p : Aux → SymbolicProgram P S} {depth : Nat}
    {ok : Nat → SymbolicValuation S Aux → Prop} (sound : plan.Sound p depth ok) {d : Nat} (hd : d < depth)
    {v : SymbolicValuation S Aux} (before : (p v.auxiliary).pathAssertions d v.state v.selector)
    (earlier : ∀ j < d, ok j v) (own : ok d v) {a : SymbolicAction S} (ha : a ∈ (p v.auxiliary).actions)
    (nz : a.id ≠ 0) (guard : a.guard (v.state d)) (x : plan.SetVar) :
    Covers (plan.readSet x (a.next (v.state d))) ((plan.setCovers x (d + 1)).map (· v)) := by
  have covered := covers_prefix sound d (by omega) v before earlier
  obtain ⟨_, setStep, _, _, _, stepOk⟩ := sound
  have oks : ∀ j ≤ d, ok j v := fun j hj => by
    rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · exact earlier j lt
    · exact own
  obtain ⟨us, joined, sub⟩ := setStep x d hd
  rcases (stepOk v d hd before oks covered a ha nz guard).1 x with keep | ⟨e, he, value, premises⟩
  · rw [keep]
    exact covers_mono (covers_mono (covered.1 x) (joinCovers_base joined)) sub
  · obtain ⟨ce, hc, sub'⟩ := joinCovers_write joined e he
    rw [value]
    exact covers_mono (covers_mono (SetExpr.cover_sound e v ce premises hc) sub') sub

theorem proposal_question_iff {p : Aux → SymbolicProgram P S} {depth : Nat}
    {ok : Nat → SymbolicValuation S Aux → Prop} (sound : plan.Sound p depth ok) {d : Nat} (hd : d < depth)
    (constraints retained : List (SymbolicValuation S Aux → Prop))
    (checks : ∀ v, SymbolicContext p d constraints retained v → ∀ j < d, ok j v)
    (action : SymbolicValuation S Aux → SymbolicAction S) (x : plan.SetVar)
    (body : SymbolicValuation S Aux → plan.Elem x → Prop) (around : Prop → SymbolicValuation S Aux → Prop) :
    (∃ v, SymbolicContext p d constraints retained v ∧ ok d v ∧ action v ∈ (p v.auxiliary).actions ∧
      (action v).id ≠ 0 ∧ (action v).guard (v.state d) ∧
      around (setRefines (plan.readSet x ((action v).next (v.state d))) (body v)) v) ↔
    (∃ v, SymbolicContext p d constraints retained v ∧ ok d v ∧ action v ∈ (p v.auxiliary).actions ∧
      (action v).id ≠ 0 ∧ (action v).guard (v.state d) ∧
      around (∀ t ∈ plan.setCovers x (d + 1),
        plan.readSet x ((action v).next (v.state d)) (t v) = true → body v (t v)) v) := by
  have same : ∀ v, SymbolicContext p d constraints retained v → ok d v → action v ∈ (p v.auxiliary).actions →
      (action v).id ≠ 0 → (action v).guard (v.state d) →
      (setRefines (plan.readSet x ((action v).next (v.state d))) (body v) ↔
        ∀ t ∈ plan.setCovers x (d + 1), plan.readSet x ((action v).next (v.state d)) (t v) = true →
          body v (t v)) := by
    intro v h own ha nz g
    rw [EncoderSimplifications.forall_cover_iff _
      (proposal_cover sound hd h.1 (checks v h) own ha nz g x)]
    constructor
    · exact fun f t ht dd => f (t v) (List.mem_map_of_mem ht) dd
    · intro f k hk dd
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact f t ht dd
  constructor
  · rintro ⟨v, h, own, ha, nz, g, q⟩
    exact ⟨v, h, own, ha, nz, g, by rwa [← propext (same v h own ha nz g)]⟩
  · rintro ⟨v, h, own, ha, nz, g, q⟩
    exact ⟨v, h, own, ha, nz, g, by rwa [propext (same v h own ha nz g)]⟩

theorem reach_state_job {p : Aux → SymbolicProgram P S}
    (sound : ∀ d, plan.Sound p d (fun _ _ => True)) (aux : Aux) (x : plan.SetVar) (body : S → plan.Elem x → Prop) :
    StateJob (p aux).system.toSys (fun s => setRefines (plan.readSet x s) (body s)) ↔
      ∀ (d : Nat) (v : SymbolicValuation S Aux), v.auxiliary = aux → v.OnPath p d →
        ∀ t ∈ plan.setCovers x d, plan.readSet x (v.state d) (t v) = true → body (v.state d) (t v) := by
  have conv : ∀ d (v : SymbolicValuation S Aux), v.OnPath p d →
      (setRefines (plan.readSet x (v.state d)) (body (v.state d)) ↔
        ∀ t ∈ plan.setCovers x d, plan.readSet x (v.state d) (t v) = true → body (v.state d) (t v)) := by
    intro d v path
    rw [EncoderSimplifications.forall_cover_iff _ ((covers (sound d) v path (fun _ _ => trivial) d
      (Nat.le_refl _)).1 x)]
    constructor
    · exact fun f t ht dd => f (t v) (List.mem_map_of_mem ht) dd
    · intro f k hk dd
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact f t ht dd
  constructor
  · intro job d v hv path
    exact (conv d v path).mp (job _ ((reach_iff_path p aux _).mpr ⟨d, v, hv, path, rfl⟩))
  · intro all s reach
    obtain ⟨d, v, hv, path, rfl⟩ := (reach_iff_path p aux s).mp reach
    exact (conv d v path).mpr (all d v hv path)

end JointPlan

section Built

variable {P Raw Built Aux : Type}

theorem JointPlan.built_sound (d : FixedStateRep Raw Built) (p : Aux → SymbolicProgram P Raw)
    (errors : Aux → FixedWriteErrors P Raw) (contract : ∀ aux, d.WriteErrorsExact (p aux) (errors aux))
    (plan : JointPlan Built Aux) (depth : Nat) (ok : Nat → SymbolicValuation Built Aux → Prop)
    (rawSet : (x : plan.SetVar) → Raw → plan.Elem x → Bool)
    (hset : ∀ x s, plan.readSet x s = rawSet x (d.decode s))
    (rawMap : (m : plan.MapVar) → Raw → MapValue (plan.Key m) (plan.Item m → Bool))
    (hmap : ∀ m s, plan.readMap m s = rawMap m (d.decode s))
    (setInit : ∀ x, ∃ us, joinCovers [] (plan.setInits x) = some us ∧ ∀ t ∈ us, t ∈ plan.setCovers x 0)
    (setStep : ∀ x, ∀ i < depth, ∃ us, joinCovers (plan.setCovers x i) (plan.setWrites x i) = some us ∧
      ∀ t ∈ us, t ∈ plan.setCovers x (i + 1))
    (mapInit : ∀ m, ∃ us, joinSlots [] (plan.mapInits m) = some us ∧ ∀ s ∈ us, s ∈ plan.mapSlots m 0)
    (mapStep : ∀ m, ∀ i < depth, ∃ us, joinSlots (plan.mapSlots m i) (plan.mapWrites m i) = some us ∧
      ∀ s ∈ us, s ∈ plan.mapSlots m (i + 1))
    (initOk : ∀ v : SymbolicValuation Built Aux, ∀ b ∈ (p v.auxiliary).paths, (p v.auxiliary).guard b →
      ¬ (errors v.auxiliary).initial b →
      (∀ x, ∃ e ∈ plan.setInits x, rawSet x ((p v.auxiliary).written b) = e.eval v ∧ e.Premises v) ∧
      ∀ m, ∃ w ∈ plan.mapInits m, (letI := plan.keyEq m
        MapAgree (rawMap m ((p v.auxiliary).written b)) (w.eval emptyMapValue v)) ∧ w.Premises v)
    (stepOk : ∀ v : SymbolicValuation Built Aux, ∀ i < depth,
      (d.built (p v.auxiliary) (errors v.auxiliary)).pathAssertions i v.state v.selector →
      (∀ j ≤ i, ok j v) → plan.Covered i v →
      ∀ a ∈ (p v.auxiliary).actions, a.id ≠ 0 → a.guard (d.decode (v.state i)) →
        ¬ (errors v.auxiliary).step a (d.decode (v.state i)) →
        (∀ x, rawSet x (a.next (d.decode (v.state i))) = rawSet x (d.decode (v.state i)) ∨
          ∃ e ∈ plan.setWrites x i, rawSet x (a.next (d.decode (v.state i))) = e.eval v ∧ e.Premises v) ∧
        ∀ m, MapAgree (rawMap m (a.next (d.decode (v.state i)))) (rawMap m (d.decode (v.state i))) ∨
          ∃ w ∈ plan.mapWrites m i, (letI := plan.keyEq m
            MapAgree (rawMap m (a.next (d.decode (v.state i)))) (w.eval (rawMap m (d.decode (v.state i))) v)) ∧
            w.Premises v) :
    plan.Sound (fun aux => d.built (p aux) (errors aux)) depth ok := by
  classical
  refine ⟨setInit, setStep, mapInit, mapStep, ?_, ?_⟩
  · intro v b hb guard
    obtain ⟨g, ne⟩ := guard
    have good : d.Asserts ((p v.auxiliary).written b) :=
      Classical.byContradiction fun bad => ne (((contract v.auxiliary).1 b hb g).mpr bad)
    have same : d.decode (d.encode ((p v.auxiliary).written b)) = (p v.auxiliary).written b :=
      d.decode_encode good
    obtain ⟨sets, maps⟩ := initOk v b hb g ne
    refine ⟨fun x => ?_, fun m => ?_⟩
    · obtain ⟨e, he, value, premises⟩ := sets x
      refine ⟨e, he, ?_, premises⟩
      change plan.readSet x (d.encode ((p v.auxiliary).written b)) = e.eval v
      rw [hset, same, value]
    · obtain ⟨w, hw, agree, premises⟩ := maps m
      refine ⟨w, hw, ?_, premises⟩
      change MapAgree (plan.readMap m (d.encode ((p v.auxiliary).written b))) _
      rw [hmap, same]
      exact agree
  · intro v i hi path oks covered a' ha' nz guard
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨g, ne⟩ := guard
    have good : d.Asserts (a.next (d.decode (v.state i))) :=
      Classical.byContradiction fun bad =>
        ne (((contract v.auxiliary).2 a ha nz _ (d.decode_asserts _) g).mpr bad)
    have same : d.decode (d.encode (a.next (d.decode (v.state i)))) = a.next (d.decode (v.state i)) :=
      d.decode_encode good
    obtain ⟨sets, maps⟩ := stepOk v i hi path oks covered a ha nz g ne
    refine ⟨fun x => ?_, fun m => ?_⟩
    · change plan.readSet x (d.encode (a.next (d.decode (v.state i)))) = plan.readSet x (v.state i) ∨
        ∃ e ∈ plan.setWrites x i, plan.readSet x (d.encode (a.next (d.decode (v.state i)))) = e.eval v ∧
          e.Premises v
      rw [hset, hset, same]
      exact sets x
    · change MapAgree (plan.readMap m (d.encode (a.next (d.decode (v.state i))))) (plan.readMap m (v.state i)) ∨
        ∃ w ∈ plan.mapWrites m i, (letI := plan.keyEq m
          MapAgree (plan.readMap m (d.encode (a.next (d.decode (v.state i)))))
            (w.eval (plan.readMap m (v.state i)) v)) ∧ w.Premises v
      rw [hmap, hmap, same]
      exact maps m

end Built

end Talia
