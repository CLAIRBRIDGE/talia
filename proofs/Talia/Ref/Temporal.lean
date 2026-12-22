import Talia.Ref.Agree

/-!
# The walk of a temporal property on a term of stage S1

The walk (`tw`, `twProp`, `twInv`) is a pass of `flatten` (`Flatten.lean`, pass 4). When an
instance has a framed step invariant, EACH invariant of the entry goes through the walk of
the owner (`twInv`). This file proves that this walk is the identity on a term of stage S1:
such a term reads only bound names and states, and a state is no framed step invariant and
no formula of the owner (`tw_plain`, `twInv_plain`). The fuel of the walk is the depth of
the term plus `twFuel`, so the lemma needs no hypothesis on the depth. The theorems of
stage S1 on a property of the entry use it (`Props.lean`, `entryProp_s1`).

`badSw` names the six faulty walks for the program (`talia-ref --bad NAME`).
-/

namespace Talia.Ref

/-- The faulty walks by name, for `talia-ref --bad NAME`: the switches that each fault of
2026-11-12 needs to come back (`TemporalBad.lean` has the refutations). -/
def badSw : String → Option TSw
  | "binder" => some { binder := false }
  | "own" => some { own := false }
  | "action" => some { acts := false }
  | "bound" => some { scope := false, binders := false }
  | "capture" => some { binders := false }
  | "framed" => some { angle := false }
  | _ => none

/-- A key that a table does not hold is no first part of an entry. -/
theorem keys_not_of_lookup {α : Type} : ∀ (l : List (String × α)) (x : String),
    l.lookup x = none → (l.map (·.1)).contains x = false
  | [], _, _ => rfl
  | (k, u) :: l, x, h => by
    cases e : (x == k) with
    | true => exact absurd h (by simp [List.lookup_cons, e])
    | false =>
      simp only [List.lookup_cons, e] at h
      have ih := keys_not_of_lookup l x h
      simp only [List.map_cons, List.contains_cons, e, ih, Bool.or_self]

/-- A name that is no framed step invariant of the walk and no formula of the owner is no
name whose reading depends on the sign of its place (`TW.reads`). -/
theorem reads_not (W : TW) (x : String) (hn : W.names.contains x = false)
    (hf : W.formulas.lookup x = none) : W.reads.contains x = false := by
  have h := keys_not_of_lookup W.formulas x hf
  cases hc : W.reads.contains x with
  | false => rfl
  | true =>
    have hm : x ∈ W.formulas.map (·.1) ++ W.names := by simpa [TW.reads] using hc
    rcases List.mem_append.mp hm with h1 | h2
    · have h3 : (W.formulas.map (·.1)).contains x = true := by simpa using h1
      rw [h] at h3
      cases h3
    · have h3 : W.names.contains x = true := by simpa using h2
      rw [hn] at h3
      cases h3

/-- A term of a stage reads no framed step invariant by name, when no name of the stage is
such an invariant. -/
theorem firstRead_plain (names : List String) (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true → names.contains x = false) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → firstRead names bs tm = false := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    simp only [Term.s1, Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with h | h
    · simp only [firstRead, h.2, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [firstRead, hok path x h, Bool.and_false]
  | call path x args => intro bs hs; simp [Term.s1] at hs
  | enabled path x args => intro bs hs; simp [Term.s1] at hs
  | refuse r => intro bs hs; simp [Term.s1] at hs
  | unreachable r => intro bs hs; simp [Term.s1] at hs
  | int v => intro bs _; rfl
  | bool b => intro bs _; rfl
  | setNil => intro bs _; rfl
  | un op a ih =>
    intro bs hs
    simp only [Term.s1] at hs
    simp only [firstRead, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [firstRead, iha bs hs.1, ihb bs hs.2, Bool.or_self]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [firstRead, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2, Bool.or_self]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [firstRead, ihv bs hs.1, ihb (x :: bs) hs.2, Bool.or_self]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [firstRead, iha bs hs.1, ihb bs hs.2, Bool.or_self]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [firstRead, iha bs hs.1, ihb bs hs.2, Bool.or_self]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [firstRead, iha bs hs.1, ihb (x :: bs) hs.2, Bool.or_self]

/-- The walk refuses no read in a term that reads no name of `TW.reads`. -/
theorem noRead_plain (W : TW) (bs : List String) (tm : Term)
    (hf : firstRead W.reads bs tm = false) : W.noRead bs tm = .ok () := by
  simp [TW.noRead, hf]

/-- The owner has no `unchanged` of its own: a step formula stays. -/
theorem stepFormula_plain (W : TW) (hu : W.unch = none) (bs : List String) (ev neg : Bool)
    (tm : Term) : W.stepFormula bs ev neg tm = tm := by
  simp [TW.stepFormula, hu]

/-- The case of the walk for a term that it does not open: for the owner, with no read of a
name of `TW.reads`, the term stays. -/
theorem tw_other (W : TW) (hu : W.unch = none) (bs : List String)
    (ev neg : Bool) (tm : Term) (cnd : Bool) (hf : firstRead W.reads bs tm = false) :
    (do
      W.noRead bs tm
      if cnd then pure (W.stepFormula bs ev neg tm)
      else pure tm : Except String Term) = .ok tm := by
  rw [noRead_plain W bs tm hf, stepFormula_plain W hu]
  cases cnd <;> rfl

/-- THE WALK OF THE OWNER IS THE IDENTITY ON A TERM OF STAGE S1. `ok` holds the names that
the term reads (states); none of them is a framed step invariant of an instance or a formula
of the owner. The fuel is above the depth of the term. The walk is strict (since 2026-11-13
also for an invariant): a term of stage S1 has no read that it refuses. -/
theorem tw_plain (W : TW) (hu : W.unch = none)
    (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true →
      W.names.contains x = false ∧ W.formulas.lookup x = none) :
    ∀ (tm : Term) (n : Nat) (inside bs : List String) (ev neg : Bool),
      tm.s1 ok bs = true → tm.depth < n → tw W n inside bs ev neg tm = .ok tm := by
  have hfr := firstRead_plain W.reads ok (fun path x h => reads_not W x (hok path x h).1 (hok path x h).2)
  intro tm
  induction tm with
  | ref path x primed =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with h | h
      · simp only [tw, h.2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact tw_other W hu bs ev neg _ _ hf
      · obtain ⟨hnm, hfm⟩ := hok path x h
        simp only [tw, hfm, hnm, ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact tw_other W hu bs ev neg _ _ hf
  | call path x args => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | enabled path x args => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | refuse r => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | unreachable r => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | int v =>
    intro n inside bs ev neg _ hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other W hu bs ev neg _ _ rfl
  | bool b =>
    intro n inside bs ev neg _ hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other W hu bs ev neg _ _ rfl
  | setNil =>
    intro n inside bs ev neg _ hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other W hu bs ev neg _ _ rfl
  | range lo hi _ _ =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other W hu bs ev neg _ _ hf
  | setCons e r _ _ =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other W hu bs ev neg _ _ hf
  | un op a ih =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1] at hs
      have hda : a.depth < n := by
        simp only [Term.depth] at hd
        omega
      have ha := fun neg => ih n inside bs ev neg hs hda
      cases op with
      | not =>
        simp only [tw, ha]
        rfl
      | neg => exact tw_other W hu bs ev neg _ _ hf
  | bin op a b iha ihb =>
    intro n inside bs ev neg hs hd
    have hf := hfr _ bs hs
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hda : a.depth < n := by
        simp only [Term.depth] at hd
        omega
      have hdb : b.depth < n := by
        simp only [Term.depth] at hd
        omega
      have ha := fun ev neg => iha n inside bs ev neg hs.1 hda
      have hb := fun ev neg => ihb n inside bs ev neg hs.2 hdb
      have hfa := hfr a bs hs.1
      have hfb := hfr b bs hs.2
      have hsf := stepFormula_plain W hu bs ev neg
      cases op with
      | and =>
        simp only [tw, ha, hb]
        rfl
      | or =>
        simp only [tw, ha, hb]
        rfl
      | imp =>
        simp only [tw, ha, hb]
        rfl
      | iff =>
        simp only [tw, hfa, hfb, hsf, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
        rfl
      | eq =>
        simp only [tw, hfa, hfb, hsf, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
        rfl
      | ne =>
        simp only [tw, hfa, hfb, hsf, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
        rfl
      | _ => exact tw_other W hu bs ev neg _ _ hf
  | ite c0 a b _ iha ihb =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hda : a.depth < n := by
        simp only [Term.depth] at hd
        omega
      have hdb : b.depth < n := by
        simp only [Term.depth] at hd
        omega
      simp only [tw, noRead_plain W bs c0 (hfr c0 bs hs.1.1), hu, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, iha n inside bs ev neg hs.1.2 hda,
        ihb n inside bs ev neg hs.2 hdb]
      rfl
  | letE x v b _ ihb =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hdb : b.depth < n := by
        simp only [Term.depth] at hd
        omega
      simp only [tw, noRead_plain W bs v (hfr v bs hs.1), hu, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, ihb n inside (x :: bs) ev neg hs.2 hdb]
      rfl
  | quant all x dom body _ ihb =>
    intro n inside bs ev neg hs hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hdb : body.depth < n := by
        simp only [Term.depth] at hd
        omega
      simp only [tw, noRead_plain W bs dom (hfr dom bs hs.1), hu, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, ihb n inside (x :: bs) ev neg hs.2 hdb]
      rfl

/-- The walk of the body of an invariant of the owner is the identity on a term of stage S1:
the value of a `let` of the block reads no name of `TW.reads`. -/
theorem twInvBody_plain (W : TW) (hu : W.unch = none)
    (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true →
      W.names.contains x = false ∧ W.formulas.lookup x = none) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → twInvBody W bs tm = .ok tm := by
  have hfr := firstRead_plain W.reads ok (fun path x h => reads_not W x (hok path x h).1 (hok path x h).2)
  have hf : 0 < twFuel := by
    unfold twFuel
    omega
  intro tm
  induction tm with
  | letE x v b _ ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [twInvBody, noRead_plain W bs v (hfr v bs hs.1), ihb (x :: bs) hs.2]
    rfl
  | _ =>
    intro bs hs
    exact tw_plain W hu ok hok _ _ [] bs false false hs (Nat.lt_add_of_pos_left hf)

/-- THE WALK OF AN INVARIANT OF THE OWNER KEEPS AN INVARIANT OF STAGE S1: the flat property
is the property after the rename. -/
theorem twInv_plain (W : TW) (hu : W.unch = none)
    (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true →
      W.names.contains x = false ∧ W.formulas.lookup x = none)
    (p : Property) (hs : p.body.s1 ok [] = true) : twInv W p = p := by
  unfold twInv
  rw [twInvBody_plain W hu ok hok p.body [] hs]

/-- The walk keeps the name of a temporal property. -/
theorem twProp_name (W : TW) (p : Property) : (twProp W p).name = p.name := by
  unfold twProp
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- The walk keeps the name of an invariant. -/
theorem twInv_name (W : TW) (p : Property) : (twInv W p).name = p.name := by
  unfold twInv
  split <;> rfl

end Talia.Ref
