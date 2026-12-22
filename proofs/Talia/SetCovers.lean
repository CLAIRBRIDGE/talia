import Talia.ValueProducers

namespace Talia

open MapValue (Covers Exact)

namespace SetValue

variable {J K L : Type}

def empty : K → Bool := fun _ => false

def insert [DecidableEq K] (s : K → Bool) (x : K) : K → Bool := upd s x true

def remove [DecidableEq K] (s : K → Bool) (x : K) : K → Bool := upd s x false

def union (a b : K → Bool) : K → Bool := fun k => a k || b k

def inter (a b : K → Bool) : K → Bool := fun k => a k && b k

def diff (a b : K → Bool) : K → Bool := fun k => a k && !b k

def range (lo hi : Int) : Int → Bool := fun k => decide (lo ≤ k ∧ k ≤ hi)

def rangeList (lo : Int) (n : Nat) : List Int := (List.range n).map fun (i : Nat) => lo + (i : Int)

theorem empty_covers : Covers (empty : K → Bool) [] := by
  intro k h
  simp [empty] at h

theorem literal_covers [DecidableEq K] (items : List K) : Covers (MapValue.domainArray items) items :=
  fun k h => (MapValue.domainArray_mem items k).mp h

theorem insert_covers [DecidableEq K] {s : K → Bool} {cs : List K} (h : Covers s cs) (x : K) :
    Covers (insert s x) (x :: cs) := by
  intro k hk
  by_cases e : k = x
  · exact List.mem_cons.mpr (Or.inl e)
  · simp only [insert, upd, e, if_false] at hk
    exact List.mem_cons_of_mem _ (h k hk)

theorem remove_covers [DecidableEq K] {s : K → Bool} {cs : List K} (h : Covers s cs) (x : K) :
    Covers (remove s x) cs := by
  intro k hk
  by_cases e : k = x
  · simp [remove, upd, e] at hk
  · simp only [remove, upd, e, if_false] at hk
    exact h k hk

theorem union_covers {a b : K → Bool} {ca cb : List K} (ha : Covers a ca) (hb : Covers b cb) :
    Covers (union a b) (ca ++ cb) := by
  intro k hk
  simp only [union, Bool.or_eq_true] at hk
  rcases hk with h | h
  · exact List.mem_append_left _ (ha k h)
  · exact List.mem_append_right _ (hb k h)

theorem inter_left_covers {a : K → Bool} {ca : List K} (ha : Covers a ca) (b : K → Bool) :
    Covers (inter a b) ca := by
  intro k hk
  simp only [inter, Bool.and_eq_true] at hk
  exact ha k hk.1

theorem inter_right_covers (a : K → Bool) {b : K → Bool} {cb : List K} (hb : Covers b cb) :
    Covers (inter a b) cb := by
  intro k hk
  simp only [inter, Bool.and_eq_true] at hk
  exact hb k hk.2

theorem diff_covers {a : K → Bool} {ca : List K} (ha : Covers a ca) (b : K → Bool) :
    Covers (diff a b) ca := by
  intro k hk
  simp only [diff, Bool.and_eq_true] at hk
  exact ha k hk.1

theorem filter_covers {a : K → Bool} {ca : List K} (ha : Covers a ca) (p : K → Bool) :
    Covers (filter a p) ca := by
  intro k hk
  simp only [filter, Bool.and_eq_true] at hk
  exact ha k hk.1

theorem image_covers {a : J → Bool} {ca : List J} (ha : Covers a ca) (f : J → K) :
    Covers (image a f) (ca.map f) := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := image_mem.mp hk
  exact List.mem_map_of_mem (ha j hj)

theorem bind_covers {a : J → Bool} {ca : List J} (ha : Covers a ca) {b : J → L → Bool}
    (cb : J → List L) (hb : ∀ x, a x = true → Covers (b x) (cb x)) (f : J → L → K) :
    Covers (bind a b f) (ca.flatMap fun x => (cb x).map (f x)) := by
  intro k hk
  obtain ⟨x, hx, y, hy, rfl⟩ := bind_mem.mp hk
  exact List.mem_flatMap.mpr ⟨x, ha x hx, List.mem_map_of_mem (hb x hx y hy)⟩

theorem product_covers {a : J → Bool} {ca : List J} (ha : Covers a ca) {b : L → Bool} {cb : List L}
    (hb : Covers b cb) (f : J → L → K) :
    Covers (bind a (fun _ => b) f) (ca.flatMap fun x => cb.map (f x)) :=
  bind_covers ha (fun _ => cb) (fun _ _ => hb) f

theorem window_covers (lo hi : Int) (width : Nat) (fits : hi - lo < width) :
    Covers (range lo hi) (rangeList lo width) := by
  intro k hk
  simp only [range, decide_eq_true_eq] at hk
  exact List.mem_map.mpr ⟨(k - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem range_covers (lo hi : Int) : Covers (range lo hi) (rangeList lo (hi - lo + 1).toNat) := by
  intro k hk
  have bounds : lo ≤ k ∧ k ≤ hi := by simpa only [range, decide_eq_true_eq] using hk
  exact window_covers lo hi (hi - lo + 1).toNat (by omega) k hk

theorem chosen_mem {a : K → Bool} {ca : List K} (ha : Covers a ca) {x : K} (chosen : a x = true) :
    x ∈ ca :=
  ha x chosen

def storeFilter [DecidableEq K] (s p : K → Bool) (cands : List K) : K → Bool :=
  cands.foldr (fun c acc => upd acc c (s c && p c)) empty

def storeFilterExact [DecidableEq K] (p : K → Bool) (cands : List K) : K → Bool :=
  cands.foldr (fun c acc => upd acc c (p c)) empty

def storeImage [DecidableEq K] (s : J → Bool) (f : J → K) (cands : List J) : K → Bool :=
  cands.foldr (fun c acc => upd acc (f c) (s c || acc (f c))) empty

def storeImageExact [DecidableEq K] (f : J → K) (cands : List J) : K → Bool :=
  cands.foldr (fun c acc => upd acc (f c) true) empty

def storeImageOverwrite [DecidableEq K] (s : J → Bool) (f : J → K) (cands : List J) : K → Bool :=
  cands.foldr (fun c acc => upd acc (f c) (s c)) empty

theorem storeFilter_mem [DecidableEq K] (s p : K → Bool) (cands : List K) (k : K) :
    storeFilter s p cands k = true ↔ k ∈ cands ∧ s k = true ∧ p k = true := by
  induction cands with
  | nil => simp [storeFilter, empty]
  | cons c cs ih =>
    by_cases e : k = c
    · subst e
      simp [storeFilter, upd]
    · simp only [storeFilter, List.foldr_cons, upd, e, if_false] at ih ⊢
      simp [ih, e]

theorem storeFilterExact_mem [DecidableEq K] (p : K → Bool) (cands : List K) (k : K) :
    storeFilterExact p cands k = true ↔ k ∈ cands ∧ p k = true := by
  induction cands with
  | nil => simp [storeFilterExact, empty]
  | cons c cs ih =>
    by_cases e : k = c
    · subst e
      simp [storeFilterExact, upd]
    · simp only [storeFilterExact, List.foldr_cons, upd, e, if_false] at ih ⊢
      simp [ih, e]

theorem storeImage_mem [DecidableEq K] (s : J → Bool) (f : J → K) (cands : List J) (k : K) :
    storeImage s f cands k = true ↔ ∃ c ∈ cands, s c = true ∧ f c = k := by
  induction cands with
  | nil => simp [storeImage, empty]
  | cons c cs ih =>
    simp only [storeImage, List.foldr_cons] at ih ⊢
    by_cases e : k = f c
    · subst e
      simp only [upd, if_true, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨d, hd, hs, hf⟩)
        · exact ⟨c, List.mem_cons_self, h, rfl⟩
        · exact ⟨d, List.mem_cons_of_mem _ hd, hs, hf⟩
      · rintro ⟨d, hd, hs, hf⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl hs
        · exact Or.inr ⟨d, hd, hs, hf⟩
    · simp only [upd, e, if_false, ih]
      constructor
      · rintro ⟨d, hd, hs, hf⟩
        exact ⟨d, List.mem_cons_of_mem _ hd, hs, hf⟩
      · rintro ⟨d, hd, hs, hf⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd hf.symm e
        · exact ⟨d, hd, hs, hf⟩

theorem storeImageExact_mem [DecidableEq K] (f : J → K) (cands : List J) (k : K) :
    storeImageExact f cands k = true ↔ ∃ c ∈ cands, f c = k := by
  induction cands with
  | nil => simp [storeImageExact, empty]
  | cons c cs ih =>
    simp only [storeImageExact, List.foldr_cons] at ih ⊢
    by_cases e : k = f c
    · subst e
      simp only [upd, if_true, true_iff]
      exact ⟨c, List.mem_cons_self, rfl⟩
    · simp only [upd, e, if_false, ih]
      constructor
      · rintro ⟨d, hd, hf⟩
        exact ⟨d, List.mem_cons_of_mem _ hd, hf⟩
      · rintro ⟨d, hd, hf⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd hf.symm e
        · exact ⟨d, hd, hf⟩

theorem store_filter_cover_eq [DecidableEq K] {s : K → Bool} {cands : List K} (cover : Covers s cands)
    (p : K → Bool) : storeFilter s p cands = filter s p := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [storeFilter_mem]
  simp only [filter, Bool.and_eq_true]
  exact ⟨fun h => h.2, fun h => ⟨cover k h.1, h⟩⟩

theorem store_filter_exact_eq [DecidableEq K] {s : K → Bool} {cands : List K} (exact : Exact s cands)
    (p : K → Bool) : storeFilterExact p cands = filter s p := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [storeFilterExact_mem]
  simp only [filter, Bool.and_eq_true]
  exact ⟨fun h => ⟨(exact k).mpr h.1, h.2⟩, fun h => ⟨(exact k).mp h.1, h.2⟩⟩

theorem store_image_cover_eq [DecidableEq K] {s : J → Bool} {cands : List J} (cover : Covers s cands)
    (f : J → K) : storeImage s f cands = image s f := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [storeImage_mem, image_mem]
  exact ⟨fun ⟨c, _, hs, hf⟩ => ⟨c, hs, hf⟩, fun ⟨c, hs, hf⟩ => ⟨c, cover c hs, hs, hf⟩⟩

theorem store_image_exact_eq [DecidableEq K] {s : J → Bool} {cands : List J} (exact : Exact s cands)
    (f : J → K) : storeImageExact f cands = image s f := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [storeImageExact_mem, image_mem]
  exact ⟨fun ⟨c, hc, hf⟩ => ⟨c, (exact c).mpr hc, hf⟩, fun ⟨c, hs, hf⟩ => ⟨c, (exact c).mp hs, hf⟩⟩

theorem store_image_overwrite_wrong :
    ∃ (s : Bool → Bool) (f : Bool → Unit) (cands : List Bool),
      Covers s cands ∧ storeImageOverwrite s f cands ≠ image s f := by
  refine ⟨id, fun _ => (), [false, true], fun k _ => by cases k <;> simp, fun h => ?_⟩
  have member : image (id : Bool → Bool) (fun _ => ()) () = true := image_mem.mpr ⟨true, rfl, rfl⟩
  have stored := congrFun h ()
  rw [member] at stored
  simp [storeImageOverwrite, upd] at stored

end SetValue

section Rows

variable {Key W J : Type}

def RowCover (m : MapValue Key W) (rowSet : W → J → Bool) (slots : List (Key × List J)) : Prop :=
  ∀ k, m.dom k = true → ∃ s ∈ slots, s.1 = k ∧ Covers (rowSet (m.value k)) s.2

theorem row_keys_covers {m : MapValue Key W} {rowSet : W → J → Bool} {slots : List (Key × List J)}
    (h : RowCover m rowSet slots) : Covers m.dom (slots.map Prod.fst) := by
  intro k hk
  obtain ⟨s, hs, hk', _⟩ := h k hk
  exact List.mem_map.mpr ⟨s, hs, hk'⟩

theorem row_read_any_covers {m : MapValue Key W} {rowSet : W → J → Bool} {slots : List (Key × List J)}
    (h : RowCover m rowSet slots) {k : Key} (present : m.dom k = true) :
    Covers (rowSet (m.value k)) (slots.flatMap Prod.snd) := by
  intro x hx
  obtain ⟨s, hs, _, cover⟩ := h k present
  exact List.mem_flatMap.mpr ⟨s, hs, cover x hx⟩

theorem row_read_covers [DecidableEq Key] {m : MapValue Key W} {rowSet : W → J → Bool}
    {slots : List (Key × List J)} (h : RowCover m rowSet slots) {k : Key} (present : m.dom k = true) :
    Covers (rowSet (m.value k)) ((slots.filter fun s => decide (s.1 = k)).flatMap Prod.snd) := by
  intro x hx
  obtain ⟨s, hs, hk, cover⟩ := h k present
  exact List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true hk⟩, cover x hx⟩

theorem row_store_covers [DecidableEq Key] {m : MapValue Key W} {rowSet : W → J → Bool}
    {slots : List (Key × List J)} (h : RowCover m rowSet slots) (k : Key) {w : W} {cs : List J}
    (hw : Covers (rowSet w) cs) :
    RowCover (MapValue.insert m k w) rowSet ((k, cs) :: slots) ∧
      RowCover (MapValue.replace m k w) rowSet ((k, cs) :: slots) := by
  constructor
  · intro j hj
    by_cases e : j = k
    · subst e
      exact ⟨(j, cs), List.mem_cons_self, rfl, by simpa [MapValue.insert, upd] using hw⟩
    · simp only [MapValue.insert, upd, e, if_false] at hj ⊢
      obtain ⟨s, hs, hk, cover⟩ := h j hj
      exact ⟨s, List.mem_cons_of_mem _ hs, hk, cover⟩
  · intro j hj
    by_cases e : j = k
    · subst e
      exact ⟨(j, cs), List.mem_cons_self, rfl, by simpa [MapValue.replace, upd] using hw⟩
    · simp only [MapValue.replace, upd, e, if_false] at hj ⊢
      obtain ⟨s, hs, hk, cover⟩ := h j hj
      exact ⟨s, List.mem_cons_of_mem _ hs, hk, cover⟩

theorem rust_replace_rows [DecidableEq Key] {m : MapValue Key W} {rowSet : W → J → Bool}
    {slots : List (Key × List J)} (h : RowCover m rowSet slots) (k : Key) {w : W} {cs : List J}
    (hw : Covers (rowSet w) cs) :
    RowCover (MapValue.replace m k w) rowSet (slots.map fun s => (s.1, s.2 ++ cs)) := by
  intro j hj
  simp only [MapValue.replace] at hj
  obtain ⟨s, hs, e, c⟩ := h j hj
  refine ⟨(s.1, s.2 ++ cs), List.mem_map_of_mem hs, e, fun x hx => ?_⟩
  by_cases same : j = k
  · subst same
    simp only [MapValue.replace, upd, if_true] at hx
    exact List.mem_append_right _ (hw x hx)
  · simp only [MapValue.replace, upd, same, if_false] at hx
    exact List.mem_append_left _ (c x hx)

theorem rust_grow_rows_wrong :
    ∃ (m : MapValue Bool (Bool → Bool)) (slots : List (Bool × List Bool)) (cs : List Bool),
      RowCover m id slots ∧ Covers (fun _ => true) cs ∧
      ¬ RowCover (MapValue.insert m true (fun _ => true)) id (slots.map fun s => (s.1, s.2 ++ cs)) := by
  refine ⟨⟨fun _ => false, fun _ _ => false, 0⟩, [], [false, true], fun k hk => by simp at hk,
    fun k _ => by cases k <;> simp, fun h => ?_⟩
  obtain ⟨s, hs, _⟩ := h true (by simp [MapValue.insert, upd])
  simp at hs

theorem row_read_superset_covers {m : MapValue Key W} {rowSet : W → J → Bool}
    {slots chosen : List (Key × List J)} (h : RowCover m rowSet slots) {k : Key} (present : m.dom k = true)
    (keeps : ∀ s ∈ slots, s.1 = k → s ∈ chosen) :
    Covers (rowSet (m.value k)) (chosen.flatMap Prod.snd) := by
  intro x hx
  obtain ⟨s, hs, e, cover⟩ := h k present
  exact List.mem_flatMap.mpr ⟨s, keeps s hs e, cover x hx⟩

theorem literal_slot_choice {Lit : Type} [DecidableEq Lit] {slots : List (Key × List J)} (literal : Key × List J → Option Lit)
    (value : Lit → Key) (read : Lit) (distinct : ∀ a b, value a = value b → a = b)
    (labels : ∀ s ∈ slots, ∀ a, literal s = some a → s.1 = value a) :
    ∀ s ∈ slots, s.1 = value read → s ∈ slots.filter fun s => match literal s with
      | some a => decide (a = read)
      | none => true := by
  intro s hs e
  refine List.mem_filter.mpr ⟨hs, ?_⟩
  cases hl : literal s with
  | none => rfl
  | some a =>
    have same := distinct a read ((labels s hs a hl).symm.trans e)
    subst same
    simp

def emptyMapValue : MapValue Key (J → Bool) := ⟨fun _ => false, fun _ _ => false, 0⟩

theorem empty_row_cover : RowCover (emptyMapValue : MapValue Key (J → Bool)) id [] := by
  intro k hk
  simp [emptyMapValue] at hk

def slotsAt {C : Type} (slots : List ((C → Key) × List (C → J))) (c : C) : List (Key × List J) :=
  slots.map fun s => (s.1 c, s.2.map (· c))

end Rows

inductive SetExpr : Type → Type → Type 1 where
  | source {C K : Type} (read : C → K → Bool) (cover : Option (List (C → K))) : SetExpr C K
  | empty {C K : Type} : SetExpr C K
  | literal {C K : Type} [DecidableEq K] (items : List (C → K)) : SetExpr C K
  | insert {C K : Type} [DecidableEq K] (e : SetExpr C K) (x : C → K) : SetExpr C K
  | remove {C K : Type} [DecidableEq K] (e : SetExpr C K) (x : C → K) : SetExpr C K
  | union {C K : Type} (a b : SetExpr C K) : SetExpr C K
  | inter {C K : Type} (a b : SetExpr C K) : SetExpr C K
  | diff {C K : Type} (a b : SetExpr C K) : SetExpr C K
  | filter {C K : Type} (e : SetExpr C K) (p : C → K → Bool) : SetExpr C K
  | image {C J K : Type} (e : SetExpr C J) (f : C → J → K) : SetExpr C K
  | bind {C J L K : Type} (e : SetExpr C J) (inner : SetExpr (C × J) L) (f : C → J → L → K) :
      SetExpr C K
  | range {C : Type} (lo hi : Int) : SetExpr C Int
  | row {C Key K : Type} (m : C → MapValue Key (K → Bool)) (key : C → Key)
      (slots : Option (List ((C → Key) × List (C → K)))) : SetExpr C K
  | ite {C K : Type} (cond : C → Bool) (a b : SetExpr C K) : SetExpr C K

namespace SetExpr

noncomputable def eval : {C K : Type} → SetExpr C K → C → K → Bool
  | _, _, .source read _, c => read c
  | _, _, .empty, _ => SetValue.empty
  | _, _, @SetExpr.literal _ _ _ items, c => MapValue.domainArray (items.map (· c))
  | _, _, @SetExpr.insert _ _ _ e x, c => SetValue.insert (e.eval c) (x c)
  | _, _, @SetExpr.remove _ _ _ e x, c => SetValue.remove (e.eval c) (x c)
  | _, _, .union a b, c => SetValue.union (a.eval c) (b.eval c)
  | _, _, .inter a b, c => SetValue.inter (a.eval c) (b.eval c)
  | _, _, .diff a b, c => SetValue.diff (a.eval c) (b.eval c)
  | _, _, .filter e p, c => SetValue.filter (e.eval c) (p c)
  | _, _, .image e f, c => SetValue.image (e.eval c) (f c)
  | _, _, .bind e inner f, c => SetValue.bind (e.eval c) (fun x => inner.eval (c, x)) (f c)
  | _, _, .range lo hi, _ => SetValue.range lo hi
  | _, _, .row m key _, c => (m c).value (key c)
  | _, _, .ite cond a b, c => if cond c then a.eval c else b.eval c

def cover : {C K : Type} → SetExpr C K → Option (List (C → K))
  | _, _, .source _ known => known
  | _, _, .empty => some []
  | _, _, @SetExpr.literal _ _ _ items => some items
  | _, _, @SetExpr.insert _ _ _ e x => e.cover.map (x :: ·)
  | _, _, @SetExpr.remove _ _ _ e _ => e.cover
  | _, _, .union a b => match a.cover, b.cover with
    | some ca, some cb => some (ca ++ cb)
    | _, _ => none
  | _, _, .inter a b => match a.cover with
    | some ca => some ca
    | none => b.cover
  | _, _, .diff a _ => a.cover
  | _, _, .filter e _ => e.cover
  | _, _, .image e f => e.cover.map fun ts => ts.map fun t c => f c (t c)
  | _, _, .bind e inner f => match e.cover, inner.cover with
    | some ca, some ci => some (ca.flatMap fun t => ci.map fun u c => f c (t c) (u (c, t c)))
    | _, _ => none
  | _, _, .range lo hi => some ((SetValue.rangeList lo (hi - lo + 1).toNat).map fun k _ => k)
  | _, _, .row _ _ slots => slots.map fun ss => ss.flatMap Prod.snd
  | _, _, .ite _ a b => match a.cover, b.cover with
    | some ca, some cb => some (ca ++ cb)
    | _, _ => none

def Premises : {C K : Type} → SetExpr C K → C → Prop
  | _, _, .source read known, c => ∀ ts, known = some ts → Covers (read c) (ts.map (· c))
  | _, _, .empty, _ => True
  | _, _, @SetExpr.literal _ _ _ _, _ => True
  | _, _, @SetExpr.insert _ _ _ e _, c => e.Premises c
  | _, _, @SetExpr.remove _ _ _ e _, c => e.Premises c
  | _, _, .union a b, c => a.Premises c ∧ b.Premises c
  | _, _, .inter a b, c => a.Premises c ∧ b.Premises c
  | _, _, .diff a b, c => a.Premises c ∧ b.Premises c
  | _, _, .filter e _, c => e.Premises c
  | _, _, .image e _, c => e.Premises c
  | _, _, .bind e inner _, c => e.Premises c ∧ ∀ x, e.eval c x = true → inner.Premises (c, x)
  | _, _, .range _ _, _ => True
  | _, _, .row m key slots, c => (m c).dom (key c) = true ∧
      ∀ ss, slots = some ss → RowCover (m c) id (slotsAt ss c)
  | _, _, .ite cond a b, c => if cond c then a.Premises c else b.Premises c

private theorem covers_map {C K : Type} {d : K → Bool} {ts : List (C → K)} {c : C}
    {xs : List K} (h : Covers d xs) (sub : ∀ x ∈ xs, ∃ t ∈ ts, t c = x) : Covers d (ts.map (· c)) := by
  intro k hk
  obtain ⟨t, ht, e⟩ := sub k (h k hk)
  exact List.mem_map.mpr ⟨t, ht, e⟩

set_option linter.unusedSimpArgs false in
theorem cover_sound {C K : Type} (e : SetExpr C K) (c : C) (ts : List (C → K))
    (premises : e.Premises c) (known : e.cover = some ts) : Covers (e.eval c) (ts.map (· c)) := by
  induction e with
  | source read known' =>
    simp only [Premises, cover] at premises known
    exact premises ts known
  | empty =>
    simp only [cover, Option.some.injEq] at known
    subst known
    exact SetValue.empty_covers
  | literal items =>
    simp only [cover, Option.some.injEq] at known
    subst known
    simp only [eval]
    exact SetValue.literal_covers _
  | insert e x ih =>
    simp only [Premises, cover, eval, Option.map_eq_some_iff] at premises known ⊢
    obtain ⟨ce, he, rfl⟩ := known
    simpa using SetValue.insert_covers (ih c ce premises he) (x c)
  | remove e x ih =>
    simp only [Premises, cover, eval] at premises known ⊢
    exact SetValue.remove_covers (ih c ts premises known) (x c)
  | union a b iha ihb =>
    simp only [Premises, cover, eval] at premises known ⊢
    split at known
    · rename_i ca cb ha hb
      cases known
      simpa using SetValue.union_covers (iha c ca premises.1 ha) (ihb c cb premises.2 hb)
    · cases known
  | inter a b iha ihb =>
    simp only [Premises, cover, eval] at premises known ⊢
    split at known
    · rename_i ca ha
      cases known
      exact SetValue.inter_left_covers (iha c _ premises.1 ha) _
    · exact SetValue.inter_right_covers _ (ihb c ts premises.2 known)
  | diff a b iha _ =>
    simp only [Premises, cover, eval] at premises known ⊢
    exact SetValue.diff_covers (iha c ts premises.1 known) _
  | filter e p ih =>
    simp only [Premises, cover, eval] at premises known ⊢
    exact SetValue.filter_covers (ih c ts premises known) _
  | image e f ih =>
    simp only [Premises, cover, eval, Option.map_eq_some_iff] at premises known ⊢
    obtain ⟨ce, he, rfl⟩ := known
    have h := SetValue.image_covers (ih c ce premises he) (f c)
    simpa [List.map_map, Function.comp_def] using h
  | bind e inner f ih ihInner =>
    simp only [Premises, cover, eval] at premises known ⊢
    split at known
    · rename_i ca ci he hi
      cases known
      apply covers_map (SetValue.bind_covers (ih c ca premises.1 he)
        (fun x => ci.map (· (c, x))) (fun x hx => ihInner (c, x) ci (premises.2 x hx) hi) (f c))
      intro k hk
      obtain ⟨x, hx, hk⟩ := List.mem_flatMap.mp hk
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact ⟨_, List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hu⟩, rfl⟩
    · cases known
  | range lo hi =>
    simp only [cover, eval, Option.some.injEq] at known ⊢
    subst known
    simpa [List.map_map, Function.comp_def] using SetValue.range_covers lo hi
  | row m key slots =>
    simp only [Premises, cover, eval, Option.map_eq_some_iff] at premises known ⊢
    obtain ⟨ss, hs, rfl⟩ := known
    apply covers_map (row_read_any_covers (premises.2 ss hs) premises.1)
    intro x hx
    obtain ⟨s, hs', hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨u, List.mem_flatMap.mpr ⟨t, ht, hu⟩, rfl⟩
  | ite cond a b iha ihb =>
    simp only [Premises, cover, eval] at premises known ⊢
    split at known
    · rename_i ca cb ha hb
      cases known
      cases hc : cond c
      · simp only [hc, Bool.false_eq_true, if_false] at premises ⊢
        intro k hk
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (ihb c cb premises hb k hk)
        exact List.mem_map_of_mem (List.mem_append_right _ ht)
      · simp only [hc, if_true] at premises ⊢
        intro k hk
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (iha c ca premises ha k hk)
        exact List.mem_map_of_mem (List.mem_append_left _ ht)
    · cases known

end SetExpr

def joinCovers {C K : Type} (base : List (C → K)) : List (SetExpr C K) → Option (List (C → K))
  | [] => some base
  | e :: es => match e.cover, joinCovers base es with
    | some ce, some rest => some (ce ++ rest)
    | _, _ => none

theorem joinCovers_base {C K : Type} {base : List (C → K)} {es : List (SetExpr C K)}
    {us : List (C → K)} (h : joinCovers base es = some us) : ∀ t ∈ base, t ∈ us := by
  induction es generalizing us with
  | nil => cases h; exact fun _ ht => ht
  | cons e es ih =>
    simp only [joinCovers] at h
    split at h
    · rename_i ce rest _ hr
      cases h
      exact fun t ht => List.mem_append_right _ (ih hr t ht)
    · cases h

theorem joinCovers_write {C K : Type} {base : List (C → K)} {es : List (SetExpr C K)}
    {us : List (C → K)} (h : joinCovers base es = some us) :
    ∀ e ∈ es, ∃ ce, e.cover = some ce ∧ ∀ t ∈ ce, t ∈ us := by
  induction es generalizing us with
  | nil => intro e he; cases he
  | cons e es ih =>
    simp only [joinCovers] at h
    split at h
    · rename_i ce rest he hr
      cases h
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨ce, he, fun t ht => List.mem_append_left _ ht⟩
      · obtain ⟨cf, hc, sub⟩ := ih hr f hf
        exact ⟨cf, hc, fun t ht => List.mem_append_right _ (sub t ht)⟩
    · cases h

theorem joinCovers_none {C K : Type} (base : List (C → K)) (es : List (SetExpr C K)) (e : SetExpr C K)
    (he : e ∈ es) (unknown : e.cover = none) : joinCovers base es = none := by
  cases h : joinCovers base es with
  | none => rfl
  | some us =>
    obtain ⟨_, hc, _⟩ := joinCovers_write h e he
    rw [unknown] at hc
    cases hc

theorem covers_mono {C K : Type} {d : K → Bool} {ts us : List (C → K)} {c : C}
    (h : Covers d (ts.map (· c))) (sub : ∀ t ∈ ts, t ∈ us) : Covers d (us.map (· c)) := by
  intro k hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (h k hk)
  exact List.mem_map_of_mem (sub t ht)

section Frames

variable {P S Aux K : Type}

def FrameCover (read : S → K → Bool) (i : Nat) (terms : List (SymbolicValuation S Aux → K))
    (v : SymbolicValuation S Aux) : Prop :=
  Covers (read (v.state i)) (terms.map (· v))

theorem source_premises (read : S → K → Bool) (i : Nat) (ts : List (SymbolicValuation S Aux → K))
    (v : SymbolicValuation S Aux) :
    (SetExpr.source (fun w => read (w.state i)) (some ts)).Premises v ↔ FrameCover read i ts v := by
  simp only [SetExpr.Premises, Option.some.injEq, FrameCover]
  exact ⟨fun h => h ts rfl, fun h _ e => e ▸ h⟩

theorem init_cover (p : SymbolicProgram P S) (read : S → K → Bool)
    (inits : List (SetExpr (SymbolicValuation S Aux) K)) {us : List (SymbolicValuation S Aux → K)}
    (joined : joinCovers [] inits = some us) {v : SymbolicValuation S Aux}
    (initial : p.system.init (v.state 0))
    (faithful : ∀ b ∈ p.paths, p.guard b →
      ∃ e ∈ inits, read (p.written b) = e.eval v ∧ e.Premises v) :
    FrameCover read 0 us v := by
  obtain ⟨b, hb, guard, same⟩ := initial
  obtain ⟨e, he, value, premises⟩ := faithful b hb guard
  obtain ⟨ce, hc, sub⟩ := joinCovers_write joined e he
  unfold FrameCover
  rw [same, value]
  exact covers_mono (SetExpr.cover_sound e v ce premises hc) sub

theorem step_cover (p : SymbolicProgram P S) (read : S → K → Bool) (i : Nat)
    (prev : List (SymbolicValuation S Aux → K)) (writes : List (SetExpr (SymbolicValuation S Aux) K))
    {us : List (SymbolicValuation S Aux → K)} (joined : joinCovers prev writes = some us)
    {v : SymbolicValuation S Aux}
    (step : p.stepAssertion (v.selector i) (v.state i) (v.state (i + 1)))
    (covered : FrameCover read i prev v)
    (faithful : ∀ a ∈ p.actions, a.id ≠ 0 → a.guard (v.state i) →
      read (a.next (v.state i)) = read (v.state i) ∨
        ∃ e ∈ writes, read (a.next (v.state i)) = e.eval v ∧ e.Premises v) :
    FrameCover read (i + 1) us v := by
  rcases step with ⟨_, same⟩ | ⟨a, _, ha, nz, guard, next⟩
  · unfold FrameCover
    rw [same]
    exact covers_mono covered (joinCovers_base joined)
  · rcases faithful a ha nz guard with keep | ⟨e, he, value, premises⟩
    · unfold FrameCover at covered ⊢
      rw [next, keep]
      exact covers_mono covered (joinCovers_base joined)
    · obtain ⟨ce, hc, sub⟩ := joinCovers_write joined e he
      unfold FrameCover
      rw [next, value]
      exact covers_mono (SetExpr.cover_sound e v ce premises hc) sub

theorem insert_step (p : SymbolicProgram P S) [DecidableEq K] (read : S → K → Bool) (i : Nat)
    (prev : List (SymbolicValuation S Aux → K)) (x : SymbolicValuation S Aux → K)
    {v : SymbolicValuation S Aux} (step : p.stepAssertion (v.selector i) (v.state i) (v.state (i + 1)))
    (covered : FrameCover read i prev v)
    (writes : ∀ a ∈ p.actions, a.id ≠ 0 → a.guard (v.state i) →
      read (a.next (v.state i)) = read (v.state i) ∨
        read (a.next (v.state i)) = SetValue.insert (read (v.state i)) (x v)) :
    FrameCover read (i + 1) (x :: prev) v := by
  have h := step_cover p read i prev
    [SetExpr.insert (SetExpr.source (fun w : SymbolicValuation S Aux => read (w.state i)) (some prev)) x]
    (us := x :: (prev ++ prev)) (by simp [joinCovers, SetExpr.cover]) step covered (fun a ha nz guard => by
      rcases writes a ha nz guard with keep | grow
      · exact Or.inl keep
      · exact Or.inr ⟨_, List.mem_singleton_self _, grow, (source_premises read i prev v).mpr covered⟩)
  refine covers_mono h fun t ht => ?_
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_cons_self
  · rcases List.mem_append.mp ht with ht | ht <;> exact List.mem_cons_of_mem _ ht

structure SetCoverPlan (S Aux K : Type) where
  read : S → K → Bool
  inits : List (SetExpr (SymbolicValuation S Aux) K)
  writes : Nat → List (SetExpr (SymbolicValuation S Aux) K)
  covers : Nat → List (SymbolicValuation S Aux → K)

def SetCoverPlan.Sound (plan : SetCoverPlan S Aux K) (p : Aux → SymbolicProgram P S) (depth : Nat) :
    Prop :=
  (∃ us, joinCovers [] plan.inits = some us ∧ ∀ t ∈ us, t ∈ plan.covers 0) ∧
  (∀ i < depth, ∃ us, joinCovers (plan.covers i) (plan.writes i) = some us ∧
    ∀ t ∈ us, t ∈ plan.covers (i + 1)) ∧
  (∀ v : SymbolicValuation S Aux, ∀ b ∈ (p v.auxiliary).paths, (p v.auxiliary).guard b →
    ∃ e ∈ plan.inits, plan.read ((p v.auxiliary).written b) = e.eval v ∧ e.Premises v) ∧
  (∀ v : SymbolicValuation S Aux, ∀ i < depth,
    (p v.auxiliary).pathAssertions i v.state v.selector →
    FrameCover plan.read i (plan.covers i) v →
    ∀ a ∈ (p v.auxiliary).actions, a.id ≠ 0 → a.guard (v.state i) →
      plan.read (a.next (v.state i)) = plan.read (v.state i) ∨
        ∃ e ∈ plan.writes i, plan.read (a.next (v.state i)) = e.eval v ∧ e.Premises v)

theorem plan_covers_prefix {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S} {depth : Nat}
    (sound : plan.Sound p depth) :
    ∀ j ≤ depth, ∀ v : SymbolicValuation S Aux, (p v.auxiliary).pathAssertions j v.state v.selector →
      FrameCover plan.read j (plan.covers j) v := by
  obtain ⟨⟨us0, initJoin, initSub⟩, stepJoin, initOk, stepOk⟩ := sound
  intro j
  induction j with
  | zero =>
    intro _ v path
    exact covers_mono (init_cover (p v.auxiliary) plan.read plan.inits initJoin path.1 (initOk v)) initSub
  | succ j ih =>
    intro hj v path
    have before : (p v.auxiliary).pathAssertions j v.state v.selector :=
      ⟨path.1, fun i hi => path.2 i (by omega)⟩
    have covered := ih (by omega) v before
    obtain ⟨us, joined, sub⟩ := stepJoin j (by omega)
    exact covers_mono (step_cover (p v.auxiliary) plan.read j (plan.covers j) (plan.writes j) joined
      (path.2 j (by omega)) covered (stepOk v j (by omega) before covered)) sub

theorem frames_hold {p : Aux → SymbolicProgram P S} {depth : Nat}
    {fact : Nat → SymbolicValuation S Aux → Prop}
    (base : ∀ v, v.OnPath p depth → fact 0 v)
    (step : ∀ v, v.OnPath p depth → ∀ i < depth, fact i v → fact (i + 1) v) :
    ∀ v, v.OnPath p depth → ∀ i ≤ depth, fact i v := by
  intro v path i
  induction i with
  | zero => exact fun _ => base v path
  | succ i ih => exact fun hi => step v path i (by omega) (ih (by omega))

theorem plan_covers {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S} {depth : Nat}
    (sound : plan.Sound p depth) :
    ∀ v, v.OnPath p depth → ∀ i ≤ depth, FrameCover plan.read i (plan.covers i) v :=
  fun v path i hi => plan_covers_prefix sound i hi v ⟨path.1, fun j hj => path.2 j (by omega)⟩

theorem plan_covers_context {plan : SetCoverPlan S Aux K} {p : Aux → SymbolicProgram P S}
    {depth : Nat} (sound : plan.Sound p depth)
    {constraints retained : List (SymbolicValuation S Aux → Prop)} {v : SymbolicValuation S Aux}
    (h : SymbolicContext p depth constraints retained v) :
    ∀ i ≤ depth, FrameCover plan.read i (plan.covers i) v :=
  plan_covers sound v h.1

end Frames

section MapFrames

variable {P S Aux Key K : Type} [DecidableEq Key]

inductive MapWrite (C Key K : Type) : Type 1 where
  | keep : MapWrite C Key K
  | store (grow : Bool) (key : C → Key) (row : SetExpr C K) : MapWrite C Key K
  | whole (value : C → MapValue Key (K → Bool)) (slots : Option (List ((C → Key) × List (C → K)))) :
      MapWrite C Key K
  | after (inner : MapWrite C Key K) (grow : Bool) (key : C → Key) (row : SetExpr C K) : MapWrite C Key K
  | empty : MapWrite C Key K
  | byKeys (keys : SetExpr C Key) (row : SetExpr (C × Key) K) : MapWrite C Key K

namespace MapWrite

variable {C : Type}

noncomputable def eval (old : MapValue Key (K → Bool)) : MapWrite C Key K → C → MapValue Key (K → Bool)
  | .keep, _ => old
  | .store true key row, c => MapValue.insert old (key c) (row.eval c)
  | .store false key row, c => MapValue.replace old (key c) (row.eval c)
  | .whole value _, c => value c
  | .after inner true key row, c => MapValue.insert (inner.eval old c) (key c) (row.eval c)
  | .after inner false key row, c => MapValue.replace (inner.eval old c) (key c) (row.eval c)
  | .empty, _ => emptyMapValue
  | .byKeys keys row, c => ⟨keys.eval c, fun k => row.eval (c, k), 0⟩

def slots (old : List ((C → Key) × List (C → K))) : MapWrite C Key K →
    Option (List ((C → Key) × List (C → K)))
  | .keep => some old
  | .store _ key row => row.cover.map fun cs => (key, cs) :: old
  | .whole _ known => known
  | .after inner _ key row => match inner.slots old, row.cover with
    | some rest, some cs => some ((key, cs) :: rest)
    | _, _ => none
  | .empty => some []
  | .byKeys keys row => match keys.cover, row.cover with
    | some kts, some rcs => some (kts.map fun t => (t, rcs.map fun u c => u (c, t c)))
    | _, _ => none

def Premises : MapWrite C Key K → C → Prop
  | .keep, _ => True
  | .store _ _ row, c => row.Premises c
  | .whole value known, c => ∀ ss, known = some ss → RowCover (value c) id (slotsAt ss c)
  | .after inner _ _ row, c => inner.Premises c ∧ row.Premises c
  | .empty, _ => True
  | .byKeys keys row, c => keys.Premises c ∧ ∀ k, keys.eval c k = true → row.Premises (c, k)

set_option linter.unusedSimpArgs false in
theorem sound (old : MapValue Key (K → Bool)) (oldSlots : List ((C → Key) × List (C → K)))
    (w : MapWrite C Key K) (c : C) (covered : RowCover old id (slotsAt oldSlots c))
    (premises : w.Premises c) {ss : List ((C → Key) × List (C → K))} (known : w.slots oldSlots = some ss) :
    RowCover (w.eval old c) id (slotsAt ss c) := by
  induction w generalizing ss with
  | keep => simp only [slots, Option.some.injEq] at known; subst known; exact covered
  | store grow key row =>
    simp only [slots, Premises, Option.map_eq_some_iff] at known premises
    obtain ⟨cs, hc, rfl⟩ := known
    have hw := SetExpr.cover_sound row c cs premises hc
    have both := row_store_covers covered (key c) (rowSet := id) hw
    cases grow
    · exact both.2
    · exact both.1
  | whole value known' =>
    simp only [slots, Premises] at known premises
    exact premises ss known
  | after inner grow key row ih =>
    simp only [slots, Premises] at known premises
    split at known
    · rename_i rest cs hi hr
      simp only [Option.some.injEq] at known
      subst known
      have inner := ih premises.1 hi
      have hw := SetExpr.cover_sound row c cs premises.2 hr
      have both := row_store_covers inner (key c) (rowSet := id) hw
      cases grow
      · exact both.2
      · exact both.1
    · cases known
  | empty =>
    simp only [slots, Option.some.injEq] at known
    subst known
    exact empty_row_cover
  | byKeys keys row =>
    simp only [slots, Premises] at known premises
    split at known
    · rename_i kts rcs hk hr
      simp only [Option.some.injEq] at known
      subst known
      intro k present
      simp only [eval] at present ⊢
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (SetExpr.cover_sound keys c kts premises.1 hk k present)
      refine ⟨(t c, (rcs.map fun u c' => u (c', t c')).map (· c)), ?_, rfl, ?_⟩
      · exact List.mem_map.mpr ⟨(t, rcs.map fun u c' => u (c', t c')), List.mem_map_of_mem ht, rfl⟩
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (SetExpr.cover_sound row (c, t c) rcs (premises.2 _ present) hr x hx)
        exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hu, rfl⟩
    · cases known

end MapWrite

def FrameRowCover (read : S → MapValue Key (K → Bool)) (i : Nat)
    (slots : List ((SymbolicValuation S Aux → Key) × List (SymbolicValuation S Aux → K)))
    (v : SymbolicValuation S Aux) : Prop :=
  RowCover (read (v.state i)) id (slotsAt slots v)

def joinSlots {C : Type} (old : List ((C → Key) × List (C → K))) :
    List (MapWrite C Key K) → Option (List ((C → Key) × List (C → K)))
  | [] => some old
  | w :: ws => match w.slots old, joinSlots old ws with
    | some s, some rest => some (s ++ rest)
    | _, _ => none

omit [DecidableEq Key] in
theorem rowCover_mono {m : MapValue Key (K → Bool)} {a b : List (Key × List K)}
    (h : RowCover m id a) (sub : ∀ s ∈ a, s ∈ b) : RowCover m id b := by
  intro k hk
  obtain ⟨s, hs, e, c⟩ := h k hk
  exact ⟨s, sub s hs, e, c⟩

omit [DecidableEq Key] in
theorem slotsAt_mono {C : Type} {a b : List ((C → Key) × List (C → K))} (c : C)
    (sub : ∀ s ∈ a, s ∈ b) : ∀ s ∈ slotsAt a c, s ∈ slotsAt b c := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact List.mem_map_of_mem (sub t ht)

omit [DecidableEq Key] in
theorem joinSlots_parts {C : Type} {old : List ((C → Key) × List (C → K))}
    {ws : List (MapWrite C Key K)} {us : List ((C → Key) × List (C → K))}
    (h : joinSlots old ws = some us) :
    (∀ s ∈ old, s ∈ us) ∧ ∀ w ∈ ws, ∃ sw, w.slots old = some sw ∧ ∀ s ∈ sw, s ∈ us := by
  induction ws generalizing us with
  | nil => cases h; exact ⟨fun _ hs => hs, fun _ hw => by cases hw⟩
  | cons w ws ih =>
    simp only [joinSlots] at h
    split at h
    · rename_i sw rest hw hr
      cases h
      obtain ⟨base, each⟩ := ih hr
      refine ⟨fun s hs => List.mem_append_right _ (base s hs), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨sw, hw, fun s hs => List.mem_append_left _ hs⟩
      · obtain ⟨sx, hs, sub⟩ := each x hx
        exact ⟨sx, hs, fun s h => List.mem_append_right _ (sub s h)⟩
    · cases h

theorem map_step_cover (p : SymbolicProgram P S) (read : S → MapValue Key (K → Bool)) (i : Nat)
    (prev : List ((SymbolicValuation S Aux → Key) × List (SymbolicValuation S Aux → K)))
    (writes : List (MapWrite (SymbolicValuation S Aux) Key K))
    {us : List ((SymbolicValuation S Aux → Key) × List (SymbolicValuation S Aux → K))}
    (joined : joinSlots prev writes = some us) {v : SymbolicValuation S Aux}
    (step : p.stepAssertion (v.selector i) (v.state i) (v.state (i + 1)))
    (covered : FrameRowCover read i prev v)
    (faithful : ∀ a ∈ p.actions, a.id ≠ 0 → a.guard (v.state i) →
      ∃ w ∈ writes, read (a.next (v.state i)) = w.eval (read (v.state i)) v ∧ w.Premises v) :
    FrameRowCover read (i + 1) us v := by
  obtain ⟨base, each⟩ := joinSlots_parts joined
  rcases step with ⟨_, same⟩ | ⟨a, _, ha, nz, guard, next⟩
  · unfold FrameRowCover
    rw [same]
    exact rowCover_mono covered (slotsAt_mono v base)
  · obtain ⟨w, hw, value, premises⟩ := faithful a ha nz guard
    obtain ⟨sw, hs, sub⟩ := each w hw
    unfold FrameRowCover
    rw [next, value]
    exact rowCover_mono (MapWrite.sound _ prev w v covered premises hs) (slotsAt_mono v sub)

omit [DecidableEq Key] in
theorem map_init_cover (p : SymbolicProgram P S) (read : S → MapValue Key (K → Bool))
    (slots : List ((SymbolicValuation S Aux → Key) × List (SymbolicValuation S Aux → K)))
    {v : SymbolicValuation S Aux} (initial : p.system.init (v.state 0))
    (written : ∀ b ∈ p.paths, p.guard b → RowCover (read (p.written b)) id (slotsAt slots v)) :
    FrameRowCover read 0 slots v := by
  obtain ⟨b, hb, guard, same⟩ := initial
  unfold FrameRowCover
  rw [same]
  exact written b hb guard

end MapFrames

section FixedFrames

variable {P Raw Built Aux K : Type}

theorem FixedStateRep.built_step_raw (d : FixedStateRep Raw Built) (p : SymbolicProgram P Raw)
    (errors : FixedWriteErrors P Raw) (contract : d.WriteErrorsExact p errors) {selector : Nat}
    {s t : Built} (h : (d.built p errors).stepAssertion selector s t) :
    p.stepAssertion selector (d.decode s) (d.decode t) :=
  ((d.asserted_selector p (d.decode_asserts s)).mp ((d.built_selector p errors contract selector s t).mpr h)).1

theorem FixedStateRep.built_init_raw (d : FixedStateRep Raw Built) (p : SymbolicProgram P Raw)
    (errors : FixedWriteErrors P Raw) (contract : d.WriteErrorsExact p errors) {s : Built}
    (h : (d.built p errors).system.init s) : p.system.init (d.decode s) :=
  ((d.asserted_init p).mp ((d.built_init p errors contract s).mpr h)).1

theorem built_step_cover (d : FixedStateRep Raw Built) (p : SymbolicProgram P Raw)
    (errors : FixedWriteErrors P Raw) (contract : d.WriteErrorsExact p errors)
    (read : Raw → K → Bool) (i : Nat) (prev : List (SymbolicValuation Built Aux → K))
    (writes : List (SetExpr (SymbolicValuation Built Aux) K)) {us : List (SymbolicValuation Built Aux → K)}
    (joined : joinCovers prev writes = some us) {w : SymbolicValuation Built Aux}
    (step : (d.built p errors).stepAssertion (w.selector i) (w.state i) (w.state (i + 1)))
    (covered : FrameCover (fun x => read (d.decode x)) i prev w)
    (faithful : ∀ a ∈ p.actions, a.id ≠ 0 → a.guard (d.decode (w.state i)) →
      read (a.next (d.decode (w.state i))) = read (d.decode (w.state i)) ∨
        ∃ e ∈ writes, read (a.next (d.decode (w.state i))) = e.eval w ∧ e.Premises w) :
    FrameCover (fun x => read (d.decode x)) (i + 1) us w := by
  rcases d.built_step_raw p errors contract step with ⟨_, same⟩ | ⟨a, _, ha, nz, guard, next⟩
  · unfold FrameCover at covered ⊢
    dsimp only at covered ⊢
    rw [same]
    exact covers_mono covered (joinCovers_base joined)
  · rcases faithful a ha nz guard with keep | ⟨e, he, value, premises⟩
    · unfold FrameCover at covered ⊢
      dsimp only at covered ⊢
      rw [next, keep]
      exact covers_mono covered (joinCovers_base joined)
    obtain ⟨ce, hc, sub⟩ := joinCovers_write joined e he
    unfold FrameCover
    simp only
    rw [next, value]
    exact covers_mono (SetExpr.cover_sound e w ce premises hc) sub

theorem built_map_step_cover {Key : Type} [DecidableEq Key] (d : FixedStateRep Raw Built)
    (p : SymbolicProgram P Raw) (errors : FixedWriteErrors P Raw) (contract : d.WriteErrorsExact p errors)
    (read : Raw → MapValue Key (K → Bool)) (i : Nat)
    (prev : List ((SymbolicValuation Built Aux → Key) × List (SymbolicValuation Built Aux → K)))
    (writes : List (MapWrite (SymbolicValuation Built Aux) Key K))
    {us : List ((SymbolicValuation Built Aux → Key) × List (SymbolicValuation Built Aux → K))}
    (joined : joinSlots prev writes = some us) {w : SymbolicValuation Built Aux}
    (step : (d.built p errors).stepAssertion (w.selector i) (w.state i) (w.state (i + 1)))
    (covered : FrameRowCover (fun x => read (d.decode x)) i prev w)
    (faithful : ∀ a ∈ p.actions, a.id ≠ 0 → a.guard (d.decode (w.state i)) →
      ∃ m ∈ writes, read (a.next (d.decode (w.state i))) = m.eval (read (d.decode (w.state i))) w ∧
        m.Premises w) :
    FrameRowCover (fun x => read (d.decode x)) (i + 1) us w := by
  obtain ⟨base, each⟩ := joinSlots_parts joined
  rcases d.built_step_raw p errors contract step with ⟨_, same⟩ | ⟨a, _, ha, nz, guard, next⟩
  · unfold FrameRowCover at covered ⊢
    dsimp only at covered ⊢
    rw [same]
    exact rowCover_mono covered (slotsAt_mono w base)
  · obtain ⟨m, hm, value, premises⟩ := faithful a ha nz guard
    obtain ⟨sw, hs, sub⟩ := each m hm
    unfold FrameRowCover at covered ⊢
    simp only
    rw [next, value]
    exact rowCover_mono (MapWrite.sound _ prev m w covered premises hs) (slotsAt_mono w sub)

theorem fixed_rows_cover_iff {Key : Type} [DecidableEq Key] (keys : List Key) (values : Key → K → Bool)
    (slots : List (Key × List K)) :
    RowCover (MapValue.initialized keys values) id slots ↔
      ∀ k ∈ keys, ∃ s ∈ slots, s.1 = k ∧ Covers (values k) s.2 := by
  constructor
  · intro h k hk
    exact h k ((MapValue.domainArray_mem keys k).mpr hk)
  · intro h k hk
    exact h k ((MapValue.domainArray_mem keys k).mp hk)

theorem decoded_rows_cover_iff {Name Key E : Type} [DecidableEq Name] [DecidableEq Key]
    (decl : FixedMapDecl Name Key) (s : decl.ValueState (K → Bool) E) (slots : List (Key × List K)) :
    RowCover ((decl.decode s).1 decl.name) id slots ↔
      ∀ k ∈ decl.keys, ∃ x ∈ slots, x.1 = k ∧ Covers (s.1 k) x.2 := by
  have h : (decl.decode s).1 decl.name = MapValue.initialized decl.keys s.1 := by
    simp [FixedMapDecl.decode]
  rw [h]
  exact fixed_rows_cover_iff decl.keys s.1 slots

end FixedFrames

end Talia
