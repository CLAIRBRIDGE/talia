import Talia.EncoderSimplifications

namespace Talia

open MapValue (Covers Exact)
open EncoderSimplifications

namespace SetValue

variable {J K L : Type}

def filter (a p : K → Bool) : K → Bool := fun k => a k && p k

noncomputable def image (a : J → Bool) (f : J → K) : K → Bool :=
  fun k => @decide (∃ j, a j = true ∧ f j = k) (Classical.propDecidable _)

noncomputable def bind (a : J → Bool) (b : J → L → Bool) (f : J → L → K) : K → Bool :=
  fun k => @decide (∃ x, a x = true ∧ ∃ y, b x y = true ∧ f x y = k) (Classical.propDecidable _)

theorem image_mem {a : J → Bool} {f : J → K} {k : K} :
    image a f k = true ↔ ∃ j, a j = true ∧ f j = k := by
  unfold image
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem bind_mem {a : J → Bool} {b : J → L → Bool} {f : J → L → K} {k : K} :
    bind a b f k = true ↔ ∃ x, a x = true ∧ ∃ y, b x y = true ∧ f x y = k := by
  unfold bind
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end SetValue

namespace ValueProducers

section Store

variable {K : Type}

def asPairs (items : List (Bool × K)) : List (Prop × K) := items.map fun p => (p.1 = true, p.2)

def storePairs [DecidableEq K] (items : List (Bool × K)) : K → Bool :=
  items.foldr (fun p acc => if p.1 then upd acc p.2 true else acc) (fun _ => false)

theorem storePairs_mem [DecidableEq K] (items : List (Bool × K)) (k : K) :
    storePairs items k = true ↔ ∃ p ∈ items, p.1 = true ∧ p.2 = k := by
  induction items with
  | nil => simp [storePairs]
  | cons p rest ih =>
    obtain ⟨b, x⟩ := p
    simp only [storePairs, List.foldr_cons] at ih ⊢
    cases b
    · simp only [Bool.false_eq_true, if_false, ih, List.mem_cons]
      constructor
      · rintro ⟨q, hq, h⟩
        exact ⟨q, Or.inr hq, h⟩
      · rintro ⟨q, hq | hq, h⟩
        · subst hq
          exact absurd h.1 Bool.false_ne_true
        · exact ⟨q, hq, h⟩
    · simp only [if_true]
      by_cases e : k = x
      · subst e
        simp [upd]
      · simp only [upd, e, if_false, ih, List.mem_cons]
        constructor
        · rintro ⟨q, hq, h⟩
          exact ⟨q, Or.inr hq, h⟩
        · rintro ⟨q, hq | hq, h⟩
          · subst hq
            exact absurd h.2.symm e
          · exact ⟨q, hq, h⟩

theorem pair_cover_iff_store [DecidableEq K] (dom : K → Bool) (items : List (Bool × K)) :
    PairCover dom (asPairs items) ↔ dom = storePairs items := by
  constructor
  · intro h
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [storePairs_mem]
    constructor
    · intro d
      obtain ⟨i, hi, g, e⟩ := h.2 k d
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact ⟨p, hp, g, e⟩
    · rintro ⟨p, hp, g, rfl⟩
      exact h.1 _ (List.mem_map_of_mem hp) g
  · rintro rfl
    refine ⟨fun i hi g => ?_, fun k d => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact (storePairs_mem items _).mpr ⟨p, hp, g, rfl⟩
    · obtain ⟨p, hp, g, e⟩ := (storePairs_mem items k).mp d
      exact ⟨_, List.mem_map_of_mem hp, g, e⟩

theorem set_term_eq [DecidableEq K] {dom : K → Bool} {items : List (Bool × K)}
    (h : PairCover dom (asPairs items)) : storePairs items = dom :=
  ((pair_cover_iff_store dom items).mp h).symm

theorem other_encoding_not_pair_cover :
    ¬ PairCover (fun k : Nat => decide (k = 1)) (asPairs [(true, 0)]) := by
  intro h
  have bad := h.1 (True, 0) (by simp [asPairs]) trivial
  simp at bad

theorem pair_values_cover {dom : K → Bool} {items : List (Prop × K)} (h : PairCover dom items) :
    Covers dom (items.map Prod.snd) := by
  intro k d
  obtain ⟨i, hi, _, e⟩ := h.2 k d
  exact List.mem_map.mpr ⟨i, hi, e⟩

theorem pair_empty_iff {dom : K → Bool} {items : List (Prop × K)} (h : PairCover dom items) :
    (∀ k, dom k = false) ↔ ∀ i ∈ items, ¬ i.1 := by
  constructor
  · intro none i hi g
    have := h.1 i hi g
    rw [none] at this
    cases this
  · intro none k
    cases d : dom k
    · rfl
    · obtain ⟨i, hi, g, _⟩ := h.2 k d
      exact absurd g (none i hi)

theorem list_length_not_emptiness :
    ∃ (dom : Nat → Bool) (items : List (Prop × Nat)), PairCover dom items ∧ items ≠ [] ∧ ∀ k, dom k = false :=
  ⟨fun _ => false, [(False, 0)], ⟨fun i hi g => by simp only [List.mem_singleton] at hi; subst hi; exact (g : False).elim,
    fun _ d => Bool.noConfusion d⟩,
    List.cons_ne_nil _ _, fun _ => rfl⟩

end Store

section Comprehensions

variable {J K L : Type}

theorem pair_filter_cover {a : K → Bool} {items : List (Prop × K)} (h : PairCover a items)
    (p : K → Bool) :
    PairCover (SetValue.filter a p) (items.map fun i => (i.1 ∧ p i.2 = true, i.2)) := by
  refine ⟨fun i hi g => ?_, fun k d => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    simp only [SetValue.filter, Bool.and_eq_true]
    exact ⟨h.1 j hj g.1, g.2⟩
  · simp only [SetValue.filter, Bool.and_eq_true] at d
    obtain ⟨j, hj, g, e⟩ := h.2 k d.1
    exact ⟨_, List.mem_map_of_mem hj, ⟨g, by rw [e]; exact d.2⟩, e⟩

theorem pair_image_cover {a : J → Bool} {items : List (Prop × J)} (h : PairCover a items)
    (f : J → K) : PairCover (SetValue.image a f) (items.map fun i => (i.1, f i.2)) := by
  refine ⟨fun i hi g => ?_, fun k d => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact SetValue.image_mem.mpr ⟨j.2, h.1 j hj g, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := SetValue.image_mem.mp d
    obtain ⟨j, hj, g, e⟩ := h.2 x hx
    exact ⟨_, List.mem_map_of_mem hj, g, by rw [e]⟩

theorem pair_bind_cover {a : J → Bool} {outer : List (Prop × J)} (ha : PairCover a outer)
    {b : J → L → Bool} {inner : J → List (Prop × L)}
    (hb : ∀ x, a x = true → PairCover (b x) (inner x)) (f : J → L → K) :
    PairCover (SetValue.bind a b f)
      (outer.flatMap fun i => (inner i.2).map fun j => (i.1 ∧ j.1, f i.2 j.2)) := by
  refine ⟨fun i hi g => ?_, fun k d => ?_⟩
  · obtain ⟨o, ho, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have ma := ha.1 o ho g.1
    exact SetValue.bind_mem.mpr ⟨o.2, ma, j.2, (hb o.2 ma).1 j hj g.2, rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := SetValue.bind_mem.mp d
    obtain ⟨o, ho, go, eo⟩ := ha.2 x hx
    subst eo
    obtain ⟨j, hj, gj, ej⟩ := (hb o.2 hx).2 y hy
    subst ej
    exact ⟨_, List.mem_flatMap.mpr ⟨o, ho, List.mem_map_of_mem hj⟩, ⟨go, gj⟩, rfl⟩

theorem uniform_store_member [DecidableEq K] {V : Type} (w : K → V) (base : K → V)
    (items : List (Bool × K)) {k : K} (h : ∃ p ∈ items, p.1 = true ∧ p.2 = k) :
    items.foldr (fun p acc => if p.1 then upd acc p.2 (w p.2) else acc) base k = w k := by
  induction items with
  | nil => obtain ⟨_, hp, _⟩ := h; cases hp
  | cons p rest ih =>
    obtain ⟨b, x⟩ := p
    simp only [List.foldr_cons]
    by_cases g : b = true
    · subst g
      simp only [if_true, upd]
      by_cases e : k = x
      · subst e; simp
      · simp only [e, if_false]
        obtain ⟨q, hq, hg, he⟩ := h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd he.symm e
        · exact ih ⟨q, hq, hg, he⟩
    · simp only [g, Bool.false_eq_true, if_false]
      obtain ⟨q, hq, hg, he⟩ := h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd hg g
      · exact ih ⟨q, hq, hg, he⟩

end Comprehensions

section First

variable {K : Type} [DecidableEq K]

def firstFrom (seen : K → Bool) : List (Bool × K) → List (Bool × K)
  | [] => []
  | (b, k) :: rest => (b && !seen k, k) :: firstFrom (if b then upd seen k true else seen) rest

def trueValues (items : List (Bool × K)) : List K :=
  items.filterMap fun p => if p.1 then some p.2 else none

omit [DecidableEq K] in
theorem trueValues_mem (items : List (Bool × K)) (k : K) :
    k ∈ trueValues items ↔ ∃ p ∈ items, p.1 = true ∧ p.2 = k := by
  simp only [trueValues, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases g : p.1 = true
    · simp only [g, if_true, Option.some.injEq] at h
      exact ⟨p, hp, g, h⟩
    · simp [g] at h
  · rintro ⟨p, hp, g, e⟩
    exact ⟨p, hp, by simp [g, e]⟩

theorem first_mem (seen : K → Bool) (items : List (Bool × K)) (k : K) :
    k ∈ trueValues (firstFrom seen items) ↔ seen k = false ∧ ∃ p ∈ items, p.1 = true ∧ p.2 = k := by
  induction items generalizing seen with
  | nil => simp [firstFrom, trueValues]
  | cons p rest ih =>
    obtain ⟨b, x⟩ := p
    have split : k ∈ trueValues (firstFrom seen ((b, x) :: rest)) ↔
        ((b && !seen x) = true ∧ x = k) ∨
          k ∈ trueValues (firstFrom (if b then upd seen x true else seen) rest) := by
      simp only [firstFrom, trueValues, List.filterMap_cons]
      by_cases g : (b && !seen x) = true
      · simp only [g, if_true, List.mem_cons, true_and]
        exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr, fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
      · simp [g]
    rw [split, ih]
    cases b <;> by_cases e : k = x
    · subst e; simp
    · simp
    · subst e
      simp only [upd, if_true, Bool.true_and]
      cases hs : seen k <;> simp
    · simp only [upd, e, if_false, Bool.true_and, if_true]
      constructor
      · rintro (⟨_, he⟩ | ⟨s, q, hq, g, he⟩)
        · exact absurd he.symm e
        · exact ⟨s, q, List.mem_cons_of_mem _ hq, g, he⟩
      · rintro ⟨s, q, hq, g, he⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd he.symm e
        · exact Or.inr ⟨s, q, hq, g, he⟩

theorem first_nodup (seen : K → Bool) (items : List (Bool × K)) :
    (trueValues (firstFrom seen items)).Nodup := by
  induction items generalizing seen with
  | nil => simp [firstFrom, trueValues]
  | cons p rest ih =>
    obtain ⟨b, x⟩ := p
    by_cases g : (b && !seen x) = true
    · have hb : b = true := by cases b <;> simp_all
      have hx : seen x = false := by cases h : seen x <;> simp_all
      have tail := ih (if b then upd seen x true else seen)
      have shape : trueValues (firstFrom seen ((b, x) :: rest)) =
          x :: trueValues (firstFrom (if b then upd seen x true else seen) rest) := by
        simp [firstFrom, trueValues, g]
      rw [shape, List.nodup_cons]
      refine ⟨fun hmem => ?_, tail⟩
      have := ((first_mem _ rest x).mp hmem).1
      simp [hb, upd] at this
    · have shape : trueValues (firstFrom seen ((b, x) :: rest)) =
          trueValues (firstFrom (if b then upd seen x true else seen) rest) := by
        simp [firstFrom, trueValues, g]
      rw [shape]
      exact ih _

theorem first_exact {dom : K → Bool} {items : List (Bool × K)} (h : PairCover dom (asPairs items)) :
    Exact dom (trueValues (firstFrom (fun _ => false) items)) ∧
      (trueValues (firstFrom (fun _ => false) items)).Nodup := by
  refine ⟨fun k => ?_, first_nodup _ items⟩
  rw [first_mem, (pair_cover_iff_store dom items).mp h, storePairs_mem]
  simp

theorem nodup_exact_perm {dom : K → Bool} {l₁ l₂ : List K} (n₁ : l₁.Nodup) (n₂ : l₂.Nodup)
    (e₁ : Exact dom l₁) (e₂ : Exact dom l₂) : l₁.Perm l₂ := by
  have same : ∀ x, x ∈ l₁ ↔ x ∈ l₂ := fun x => (e₁ x).symm.trans (e₂ x)
  clear e₁ e₂
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl _
    | cons y _ => exact absurd ((same y).mpr List.mem_cons_self) (List.not_mem_nil)
  | cons a t ih =>
    have ha : a ∈ l₂ := (same a).mp List.mem_cons_self
    have ⟨na, nt⟩ := List.nodup_cons.mp n₁
    refine List.Perm.trans (List.Perm.cons a (ih nt (n₂.erase a) fun x => ?_)) (List.perm_cons_erase ha).symm
    rw [List.Nodup.mem_erase_iff n₂]
    constructor
    · intro hx
      exact ⟨fun e => na (e ▸ hx), (same x).mp (List.mem_cons_of_mem _ hx)⟩
    · rintro ⟨ne, hx⟩
      rcases List.mem_cons.mp ((same x).mpr hx) with rfl | hx
      · exact absurd rfl ne
      · exact hx

def HasSize (dom : K → Bool) (n : Nat) : Prop := ∃ l : List K, l.Nodup ∧ Exact dom l ∧ l.length = n

theorem has_size_unique {dom : K → Bool} {m n : Nat} (hm : HasSize dom m) (hn : HasSize dom n) : m = n := by
  obtain ⟨l₁, n₁, e₁, rfl⟩ := hm
  obtain ⟨l₂, n₂, e₂, rfl⟩ := hn
  exact (nodup_exact_perm n₁ n₂ e₁ e₂).length_eq

omit [DecidableEq K] in
theorem count_eq_length (items : List (Bool × K)) :
    (items.map fun p => if p.1 then (1 : Nat) else 0).sum = (trueValues items).length := by
  induction items with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, x⟩ := p
    cases b <;> simp [trueValues, ih] <;> omega

theorem first_count_size {dom : K → Bool} {items : List (Bool × K)} (h : PairCover dom (asPairs items)) :
    HasSize dom ((firstFrom (fun _ => false) items).map fun p => if p.1 then (1 : Nat) else 0).sum := by
  rw [count_eq_length]
  exact ⟨_, (first_exact h).2, (first_exact h).1, rfl⟩

theorem duplicate_count_wrong :
    PairCover (fun k : Nat => decide (k = 0)) (asPairs [(true, 0), (true, 0)]) ∧
      ([(true, 0), (true, 0)].map fun p : Bool × Nat => if p.1 then (1 : Nat) else 0).sum = 2 ∧
      HasSize (fun k : Nat => decide (k = 0)) 1 := by
  refine ⟨⟨fun i hi g => ?_, fun k d => ⟨(True, 0), by simp [asPairs], trivial, by simp at d; exact d.symm⟩⟩, rfl,
    [0], by simp, fun k => by simp, rfl⟩
  simp only [asPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

omit [DecidableEq K] in
theorem guarded_fold_eq {V : Type} (op : K → V → V) (init : V) (items : List (Bool × K)) :
    items.foldr (fun p acc => if p.1 then op p.2 acc else acc) init = (trueValues items).foldr op init := by
  induction items with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, x⟩ := p
    cases b <;> simp [trueValues, ih] <;> rfl

theorem first_fold_eq {V : Type} {dom : K → Bool} {items : List (Bool × K)}
    (h : PairCover dom (asPairs items)) (op : K → V → V) (init : V)
    (comm : ∀ x y z, op y (op x z) = op x (op y z)) {l : List K} (nl : l.Nodup) (el : Exact dom l) :
    (firstFrom (fun _ => false) items).foldr (fun p acc => if p.1 then op p.2 acc else acc) init =
      l.foldr op init := by
  rw [guarded_fold_eq]
  exact List.Perm.foldr_eq' (nodup_exact_perm (first_exact h).2 nl (first_exact h).1 el)
    (fun x _ y _ z => comm x y z) init

theorem duplicate_fold_wrong :
    ([(true, 1), (true, 1)] : List (Bool × Nat)).foldr (fun p acc => if p.1 then p.2 + acc else acc) 0 = 2 ∧
      ([1] : List Nat).foldr (· + ·) 0 = 1 :=
  ⟨rfl, rfl⟩

end First

section Order

def IsMin (dom : Int → Bool) (r : Int) : Prop := dom r = true ∧ ∀ k, dom k = true → r ≤ k

def IsMax (dom : Int → Bool) (r : Int) : Prop := dom r = true ∧ ∀ k, dom k = true → k ≤ r

theorem is_min_unique {dom : Int → Bool} {r s : Int} (hr : IsMin dom r) (hs : IsMin dom s) : r = s := by
  have := hr.2 s hs.1
  have := hs.2 r hr.1
  omega

theorem pair_min_iff {dom : Int → Bool} {items : List (Prop × Int)} (h : PairCover dom items) (r : Int) :
    IsMin dom r ↔ (∃ i ∈ items, i.1 ∧ i.2 = r) ∧ ∀ i ∈ items, i.1 → r ≤ i.2 := by
  constructor
  · rintro ⟨d, low⟩
    exact ⟨h.2 r d, fun i hi g => low i.2 (h.1 i hi g)⟩
  · rintro ⟨⟨i, hi, g, rfl⟩, low⟩
    refine ⟨h.1 i hi g, fun k d => ?_⟩
    obtain ⟨j, hj, gj, rfl⟩ := h.2 k d
    exact low j hj gj

theorem pair_max_iff {dom : Int → Bool} {items : List (Prop × Int)} (h : PairCover dom items) (r : Int) :
    IsMax dom r ↔ (∃ i ∈ items, i.1 ∧ i.2 = r) ∧ ∀ i ∈ items, i.1 → i.2 ≤ r := by
  constructor
  · rintro ⟨d, high⟩
    exact ⟨h.2 r d, fun i hi g => high i.2 (h.1 i hi g)⟩
  · rintro ⟨⟨i, hi, g, rfl⟩, high⟩
    refine ⟨h.1 i hi g, fun k d => ?_⟩
    obtain ⟨j, hj, gj, rfl⟩ := h.2 k d
    exact high j hj gj

theorem sorted_exact_unique {l₁ l₂ : List Int} (s₁ : l₁.Pairwise (· < ·)) (s₂ : l₂.Pairwise (· < ·))
    (same : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact absurd ((same y).mpr List.mem_cons_self) List.not_mem_nil
  | cons a t ih =>
    cases l₂ with
    | nil => exact absurd ((same a).mp List.mem_cons_self) List.not_mem_nil
    | cons b u =>
      have ⟨ra, rt⟩ := List.pairwise_cons.mp s₁
      have ⟨rb, ru⟩ := List.pairwise_cons.mp s₂
      have ab : a = b := by
        rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with e | hu
        · exact e
        · rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with e | ht
          · exact e.symm
          · have := ra b ht
            have := rb a hu
            omega
      subst ab
      refine congrArg _ (ih rt ru fun x => ?_)
      constructor
      · intro hx
        rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem _ hx)) with rfl | hu
        · exact absurd (ra x hx) (Int.lt_irrefl _)
        · exact hu
      · intro hx
        rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem _ hx)) with rfl | ht
        · exact absurd (rb x hx) (Int.lt_irrefl _)
        · exact ht

end Order

end ValueProducers
end Talia
