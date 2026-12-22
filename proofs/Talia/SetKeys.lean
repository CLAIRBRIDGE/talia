import Talia.TupleKeys

namespace Talia.FiniteKeys

open MapValue (Covers MapRefines domainArray)

section SetKeys

variable {K A B C V : Type}

def subsetsOf : List K → List (List K)
  | [] => [[]]
  | a :: as => subsetsOf as ++ (subsetsOf as).map (a :: ·)

theorem subsets_of_sub : ∀ (elems l : List K), l ∈ subsetsOf elems → ∀ k ∈ l, k ∈ elems
  | [], l, h, k, hk => by
    simp only [subsetsOf, List.mem_singleton] at h
    subst h
    exact absurd hk List.not_mem_nil
  | a :: as, l, h, k, hk => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem a (subsets_of_sub as l h k hk)
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (subsets_of_sub as l' hl' k hk)

theorem filter_mem_subsets_of (p : K → Bool) : ∀ elems : List K, elems.filter p ∈ subsetsOf elems
  | [] => by simp [subsetsOf]
  | a :: as => by
    rw [List.filter_cons]
    cases p a
    · exact List.mem_append_left _ (filter_mem_subsets_of p as)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_mem_subsets_of p as, rfl⟩)

def subsetMembers [DecidableEq K] (elems : List K) : List (K → Bool) :=
  (subsetsOf elems).map domainArray

theorem subset_members_mem [DecidableEq K] (elems : List K) (s : K → Bool) :
    s ∈ subsetMembers elems ↔ setRefines s (· ∈ elems) := by
  constructor
  · intro h k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact subsets_of_sub elems l hl k ((MapValue.domainArray_mem l k).mp hk)
  · intro h
    refine List.mem_map.mpr ⟨elems.filter s, filter_mem_subsets_of s elems, funext fun k => ?_⟩
    cases hs : s k
    · cases hd : domainArray (elems.filter s) k
      · rfl
      · have := List.mem_filter.mp ((MapValue.domainArray_mem _ k).mp hd)
        rw [hs] at this
        exact absurd this.2 (by simp)
    · exact (MapValue.domainArray_mem _ k).mpr (List.mem_filter.mpr ⟨h k hs, hs⟩)

theorem subset_members_exact [DecidableEq K] {elems : List K} {elementOk : K → Prop}
    (exact : ∀ k, k ∈ elems ↔ elementOk k) (s : K → Bool) :
    s ∈ subsetMembers elems ↔ setRefines s elementOk := by
  rw [subset_members_mem]
  exact ⟨fun h k hk => (exact k).mp (h k hk), fun h k hk => (exact k).mpr (h k hk)⟩

theorem subset_members_nil [DecidableEq K] : subsetMembers ([] : List K) = [fun _ => false] := rfl

theorem set_tuple_map_refines [DecidableEq K] [DecidableEq B] [DecidableEq (K → Bool)]
    (m : MapValue ((K → Bool) × B) V) (elems : List K) (ys : List B) (elementOk : K → Prop) (okB : B → Prop)
    (hx : ∀ k, k ∈ elems ↔ elementOk k) (hy : ∀ b, b ∈ ys ↔ okB b) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m (fun k => setRefines k.1 elementOk ∧ okB k.2) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers (subsetMembers elems) ys) ∧
        ∀ k ∈ pairMembers (subsetMembers elems) ys, m.dom k = true →
          (setRefines k.1 elementOk ∧ okB k.2) ∧ valueOk (m.value k)) ∧ sizeCheck :=
  tuple_map_refines m _ _ _ _ (subset_members_exact hx) hy valueOk sizeCheck

theorem set_tuple_cover {B : Type} {m : MapValue ((K → Bool) × B) V} [DecidableEq K] {elems : List K}
    {ys : List B} {elementOk : K → Prop} {okB : B → Prop} {valueOk : V → Prop} {sizeCheck : Prop}
    (hx : ∀ k, k ∈ elems ↔ elementOk k) (hy : ∀ b, b ∈ ys ↔ okB b)
    (refined : MapRefines m (fun k => setRefines k.1 elementOk ∧ okB k.2) valueOk sizeCheck) :
    Covers m.dom (pairMembers (subsetMembers elems) ys) :=
  refines_cover (pair_members_exact (subset_members_exact hx) hy) refined

def rowProduct (choices : List (List A)) : List (List A) :=
  choices.foldl (fun out ch => out.flatMap fun row => ch.map fun v => row ++ [v]) [[]]

theorem row_product_three (xs ys zs : List A) :
    rowProduct [xs, ys, zs] = (pairMembers xs (pairMembers ys zs)).map fun t => [t.1, t.2.1, t.2.2] := by
  simp [rowProduct, pairMembers, List.flatMap_map, List.map_flatMap, List.flatMap_assoc, Function.comp_def]

theorem triple_members_mem (xs : List A) (ys : List B) (zs : List C) (a : A) (b : B) (c : C) :
    (a, b, c) ∈ pairMembers xs (pairMembers ys zs) ↔ a ∈ xs ∧ b ∈ ys ∧ c ∈ zs := by
  rw [pair_members_mem, pair_members_mem]

theorem map_refines_value_only [DecidableEq K] (m : MapValue K V) (keys : List K) (keyOk : K → Prop)
    (listed : ∀ k, k ∈ keys ↔ keyOk k) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m keyOk valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom keys ∧
        ∀ k ∈ keys, m.dom k = true → valueOk (m.value k)) ∧ sizeCheck := by
  rw [map_refines_written m keys keyOk listed valueOk sizeCheck]
  constructor
  · rintro ⟨⟨hs, he, hb⟩, hc⟩
    exact ⟨⟨hs, he, fun k hk hd => (hb k hk hd).2⟩, hc⟩
  · rintro ⟨⟨hs, he, hb⟩, hc⟩
    exact ⟨⟨hs, he, fun k hk hd => ⟨(listed k).mp hk, hb k hk hd⟩⟩, hc⟩

theorem range_map_refines_value_only (m : MapTerm V) (lo hi : Int) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m (fun k => lo ≤ k ∧ k ≤ hi) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (rangeMembers lo hi) ∧
        ∀ k ∈ rangeMembers lo hi, m.dom k = true → valueOk (m.value k)) ∧ sizeCheck :=
  map_refines_value_only m _ _ (range_members_mem lo hi) valueOk sizeCheck

theorem tuple_map_refines_value_only [DecidableEq A] [DecidableEq B] (m : MapValue (A × B) V) (xs : List A)
    (ys : List B) (okA : A → Prop) (okB : B → Prop) (hx : ∀ a, a ∈ xs ↔ okA a) (hy : ∀ b, b ∈ ys ↔ okB b)
    (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m (fun k => okA k.1 ∧ okB k.2) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers xs ys) ∧
        ∀ k ∈ pairMembers xs ys, m.dom k = true → valueOk (m.value k)) ∧ sizeCheck :=
  map_refines_value_only m _ _ (pair_members_exact hx hy) valueOk sizeCheck

theorem set_tuple_map_refines_value_only [DecidableEq K] [DecidableEq B] [DecidableEq (K → Bool)]
    (m : MapValue ((K → Bool) × B) V) (elems : List K) (ys : List B) (elementOk : K → Prop) (okB : B → Prop)
    (hx : ∀ k, k ∈ elems ↔ elementOk k) (hy : ∀ b, b ∈ ys ↔ okB b) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m (fun k => setRefines k.1 elementOk ∧ okB k.2) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers (subsetMembers elems) ys) ∧
        ∀ k ∈ pairMembers (subsetMembers elems) ys, m.dom k = true → valueOk (m.value k)) ∧ sizeCheck :=
  map_refines_value_only m _ _ (pair_members_exact (subset_members_exact hx) hy) valueOk sizeCheck

end SetKeys

end Talia.FiniteKeys
