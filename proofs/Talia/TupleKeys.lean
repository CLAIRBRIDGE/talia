import Talia.EncoderSimplifications

namespace Talia.FiniteKeys

open MapValue (Covers MapEq MapRefines)

section TupleKeys

variable {A B V : Type}

def pairMembers (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun a => ys.map (a, ·)

theorem pair_members_mem (xs : List A) (ys : List B) (a : A) (b : B) :
    (a, b) ∈ pairMembers xs ys ↔ a ∈ xs ∧ b ∈ ys :=
  EncoderSimplifications.nested_pairs_mem (innerItems := fun _ => ys)

theorem pair_members_empty (xs : List A) (ys : List B) (empty : xs = [] ∨ ys = []) :
    pairMembers xs ys = [] := by
  rcases empty with rfl | rfl
  · rfl
  · simp [pairMembers]

theorem pair_members_exact {okA : A → Prop} {okB : B → Prop} {xs : List A} {ys : List B}
    (hx : ∀ a, a ∈ xs ↔ okA a) (hy : ∀ b, b ∈ ys ↔ okB b) (k : A × B) :
    k ∈ pairMembers xs ys ↔ okA k.1 ∧ okB k.2 := by
  rw [pair_members_mem, hx, hy]

theorem refinement_written_of_exact {K : Type} [DecidableEq K] (dom : K → Bool) (keys : List K)
    (keyOk : K → Prop) (exact : ∀ k, k ∈ keys ↔ keyOk k) (p : K → Prop) :
    (∀ b, dom b = true → keyOk b ∧ p b) ↔
      dom = restrictArray dom keys ∧ ∀ m ∈ keys, dom m = true → keyOk m ∧ p m := by
  constructor
  · intro h
    exact ⟨(restrict_array_cover dom keys).mpr fun k hk => (exact k).mpr (h k hk).1,
      fun m _ hm => h m hm⟩
  · rintro ⟨eq, body⟩
    exact (guarded_on_cover ((restrict_array_cover dom keys).mp eq) _).mpr body

theorem map_refines_written {K : Type} [DecidableEq K] (m : MapValue K V) (keys : List K)
    (keyOk : K → Prop) (exact : ∀ k, k ∈ keys ↔ keyOk k) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m keyOk valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom keys ∧
        ∀ k ∈ keys, m.dom k = true → keyOk k ∧ valueOk (m.value k)) ∧ sizeCheck := by
  unfold MapRefines
  rw [refinement_written_of_exact m.dom keys keyOk exact (fun k => valueOk (m.value k))]

theorem range_map_refines (m : MapTerm V) (lo hi : Int) (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m (fun k => lo ≤ k ∧ k ≤ hi) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (rangeMembers lo hi) ∧
        ∀ k ∈ rangeMembers lo hi, m.dom k = true → (lo ≤ k ∧ k ≤ hi) ∧ valueOk (m.value k)) ∧ sizeCheck :=
  map_refines_written m _ _ (range_members_mem lo hi) valueOk sizeCheck

theorem tuple_refinement_written [DecidableEq A] [DecidableEq B] (dom : A × B → Bool) (xs : List A)
    (ys : List B) (okA : A → Prop) (okB : B → Prop) (hx : ∀ a, a ∈ xs ↔ okA a) (hy : ∀ b, b ∈ ys ↔ okB b)
    (p : A × B → Prop) :
    (∀ b, dom b = true → (okA b.1 ∧ okB b.2) ∧ p b) ↔
      dom = restrictArray dom (pairMembers xs ys) ∧
        ∀ m ∈ pairMembers xs ys, dom m = true → (okA m.1 ∧ okB m.2) ∧ p m :=
  refinement_written_of_exact dom _ _ (pair_members_exact hx hy) p

theorem tuple_map_refines [DecidableEq A] [DecidableEq B] (m : MapValue (A × B) V) (xs : List A)
    (ys : List B) (okA : A → Prop) (okB : B → Prop) (hx : ∀ a, a ∈ xs ↔ okA a) (hy : ∀ b, b ∈ ys ↔ okB b)
    (valueOk : V → Prop) (sizeCheck : Prop) :
    MapRefines m (fun k => okA k.1 ∧ okB k.2) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers xs ys) ∧
        ∀ k ∈ pairMembers xs ys, m.dom k = true → (okA k.1 ∧ okB k.2) ∧ valueOk (m.value k)) ∧
        sizeCheck :=
  map_refines_written m _ _ (pair_members_exact hx hy) valueOk sizeCheck

theorem pair_range_map_refines (m : MapValue (Int × Int) V) (lo₁ hi₁ lo₂ hi₂ : Int) (valueOk : V → Prop)
    (sizeCheck : Prop) :
    MapRefines m (fun k => (lo₁ ≤ k.1 ∧ k.1 ≤ hi₁) ∧ (lo₂ ≤ k.2 ∧ k.2 ≤ hi₂)) valueOk sizeCheck ↔
      (0 ≤ m.size ∧ m.dom = restrictArray m.dom (pairMembers (rangeMembers lo₁ hi₁) (rangeMembers lo₂ hi₂)) ∧
        ∀ k ∈ pairMembers (rangeMembers lo₁ hi₁) (rangeMembers lo₂ hi₂), m.dom k = true →
          ((lo₁ ≤ k.1 ∧ k.1 ≤ hi₁) ∧ (lo₂ ≤ k.2 ∧ k.2 ≤ hi₂)) ∧ valueOk (m.value k)) ∧ sizeCheck :=
  tuple_map_refines m _ _ _ _ (range_members_mem lo₁ hi₁) (range_members_mem lo₂ hi₂) valueOk sizeCheck

theorem refines_cover {K : Type} {m : MapValue K V} {keys : List K} {keyOk : K → Prop}
    {valueOk : V → Prop} {sizeCheck : Prop} (exact : ∀ k, k ∈ keys ↔ keyOk k)
    (h : MapRefines m keyOk valueOk sizeCheck) : Covers m.dom keys :=
  fun k hk => (exact k).mpr (h.1.2 k hk).1

theorem map_eq_on_cover {K : Type} (cmp : V → V → Prop) {a b : MapValue K V} {keys : List K}
    (cover : Covers a.dom keys) :
    MapEq cmp a b ↔ a.dom = b.dom ∧ ∀ k ∈ keys, a.dom k = true → cmp (a.value k) (b.value k) := by
  unfold MapEq
  rw [guarded_on_cover cover]

theorem tuple_map_eq (cmp : V → V → Prop) {a b : MapValue (A × B) V} {xs : List A} {ys : List B}
    {okA : A → Prop} {okB : B → Prop} {valueOk : V → Prop} {sizeCheck : Prop}
    (hx : ∀ x, x ∈ xs ↔ okA x) (hy : ∀ y, y ∈ ys ↔ okB y)
    (refined : MapRefines a (fun k => okA k.1 ∧ okB k.2) valueOk sizeCheck) :
    MapEq cmp a b ↔
      a.dom = b.dom ∧ ∀ k ∈ pairMembers xs ys, a.dom k = true → cmp (a.value k) (b.value k) :=
  map_eq_on_cover cmp (refines_cover (pair_members_exact hx hy) refined)

theorem tuple_written_empty [DecidableEq A] [DecidableEq B] (dom : A × B → Bool) (xs : List A)
    (ys : List B) (empty : xs = [] ∨ ys = []) :
    dom = restrictArray dom (pairMembers xs ys) ↔ ∀ k, dom k = false := by
  rw [pair_members_empty xs ys empty, restrict_array_cover]
  constructor
  · intro cover k
    cases hk : dom k
    · rfl
    · exact absurd (cover k hk) List.not_mem_nil
  · intro none k hk
    rw [none k] at hk
    cases hk

end TupleKeys

end Talia.FiniteKeys
