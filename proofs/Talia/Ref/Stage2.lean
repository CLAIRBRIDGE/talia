import Talia.Ref.Jobs
import Talia.Ref.Units
import Talia.Ref.DepthRun

/-!
# Stage S2, first part: a temporal property that reads no step

Limit first. This file covers a temporal property whose body and goal read NO step: terms of
stage S1 with no primed name (`propS2`), in each of the five shapes. For such a property the
walk of `flatten` changes nothing (`tw_state`): it reads no framed step invariant and no
action, so no read gets a frame. The theorem of stage S2 for a step formula (a primed name,
a test of an action, a read of a step invariant by name, a formula of the owner) is NOT here:
`tw_reading` (`WalkTerm.lean`) covers a primed name; the other three are open.

This file holds the walk on a formula that reads no step (`tw_state`, `twProp_state`). The
walk on a formula that reads a primed value is in `Walk.lean` and `WalkTerm.lean`
(`tw_reading`); the properties, the verdict and the theorem on `check` are in
`Stage2Jobs.lean`.
-/

namespace Talia.Ref

/-! ## The walk on a formula that reads no step -/

/-- A bound name is bound after the binder pass. -/
theorem contains_map_of_contains (β : String → String) (bs : List String) (x : String)
    (h : bs.contains x = true) : (bs.map β).contains (β x) = true := by
  have hm : x ∈ bs := by simpa using h
  have hm' : β x ∈ bs.map β := List.mem_map.mpr ⟨x, hm, rfl⟩
  simpa using hm'

/-- A term of a stage reads, after the binder pass, no framed step invariant by name, when no
name of the stage is such an invariant. -/
theorem firstRead_bp (names : List String) (β : String → String) (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true → path = [] ∧ names.contains x = false) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true →
      firstRead names (bs.map β) (tm.bp β bs) = false := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    by_cases hc : (path.isEmpty && !primed && bs.contains x) = true
    · have hb : bs.contains x = true := by
        simp only [Bool.and_eq_true] at hc
        exact hc.2
      simp only [Term.bp, if_pos hc, firstRead, contains_map_of_contains β bs x hb, Bool.not_true,
        Bool.and_false, Bool.false_and]
    · have hok' : ok path x = true := by
        simp only [Term.s1, Bool.or_eq_true] at hs
        rcases hs with h | h
        · exact absurd h hc
        · exact h
      obtain ⟨hp, hnm⟩ := hok path x hok'
      subst hp
      simp only [Term.bp, if_neg hc, firstRead, hnm, Bool.and_false]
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
    simp only [Term.bp, firstRead, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, firstRead, iha bs hs.1, ihb bs hs.2, Bool.or_self]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, firstRead, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2, Bool.or_self]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hb := ihb (x :: bs) hs.2
    rw [List.map_cons] at hb
    simp only [Term.bp, firstRead, ihv bs hs.1, hb, Bool.or_self]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, firstRead, iha bs hs.1, ihb bs hs.2, Bool.or_self]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.bp, firstRead, iha bs hs.1, ihb bs hs.2, Bool.or_self]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    have hb := ihb (x :: bs) hs.2
    rw [List.map_cons] at hb
    simp only [Term.bp, firstRead, iha bs hs.1, hb, Bool.or_self]

/-- No `let` of a formula that reads no step binds a step value. -/
theorem letChain_bp (W : TW) (β : String → String) (ok : Path → String → Bool)
    (hrs : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → tm.hasPrime = false →
      W.readsStep (bs.map β) (tm.bp β bs) = false) :
    ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → tm.hasPrime = false →
      letChain W (bs.map β) (tm.bp β bs) = false := by
  intro tm
  induction tm with
  | letE x v b _ ihb =>
    intro bs hs hp
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
    have hb := ihb (x :: bs) hs.2 hp.2
    rw [List.map_cons] at hb
    simp only [Term.bp, letChain, hrs v bs hs.1 hp.1, hb, Bool.false_and, Bool.or_self]
  | ref path x primed =>
    intro bs _ _
    simp only [Term.bp]
    split <;> rfl
  | _ => intro bs _ _; rfl

/-- The walk refuses no read of a term that reads no framed step invariant. -/
theorem noRead_first (W : TW) (bs : List String) (tm : Term)
    (hf : firstRead W.reads bs tm = false) : W.noRead bs tm = .ok () := by
  simp [TW.noRead, hf]

/-- The case of the walk for a term that it does not open: a term that reads no framed step
invariant and no step stays. -/
theorem tw_other2 (W : TW) (bs : List String) (ev neg : Bool) (tm : Term)
    (hf : firstRead W.reads bs tm = false) (hr : W.readsStep bs tm = false) :
    (do
      W.noRead bs tm
      if !firstRead W.reads bs tm && W.readsStep bs tm then pure (W.stepFormula bs ev neg tm)
      else pure tm : Except String Term) = .ok tm := by
  rw [noRead_first W bs tm hf, hf, hr]
  rfl

/-- THE WALK IS THE IDENTITY ON A FORMULA THAT READS NO STEP, for the template of an instance
(after the binder pass `β`) and for the owner (`β` is the identity). `ok` holds the names
that the formula reads (states): none is a framed step invariant, a formula of the owner or
an action (`hrs`). The fuel is above the depth of the term. -/
theorem tw_state (W : TW) (β : String → String) (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true →
      path = [] ∧ W.names.contains x = false ∧ W.formulas.lookup x = none)
    (hrs : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → tm.hasPrime = false →
      W.readsStep (bs.map β) (tm.bp β bs) = false) :
    ∀ (tm : Term) (n : Nat) (inside bs : List String) (ev neg : Bool),
      tm.s1 ok bs = true → tm.hasPrime = false → (tm.bp β bs).depth < n →
      tw W n inside (bs.map β) ev neg (tm.bp β bs) = .ok (tm.bp β bs) := by
  have hfr := firstRead_bp W.reads β ok (fun path x h => ⟨(hok path x h).1, reads_not W x (hok path x h).2.1 (hok path x h).2.2⟩)
  have hlc := letChain_bp W β ok hrs
  intro tm
  induction tm with
  | ref path x primed =>
    intro n inside bs ev neg hs hp hd
    have hf := hfr _ bs hs
    have hr := hrs _ bs hs hp
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      by_cases hc : (path.isEmpty && !primed && bs.contains x) = true
      · have hb : bs.contains x = true := by
          simp only [Bool.and_eq_true] at hc
          exact hc.2
        simp only [Term.bp, if_pos hc] at hf hr ⊢
        simp only [tw, contains_map_of_contains β bs x hb, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        exact tw_other2 W _ ev neg _ hf hr
      · have hok' : ok path x = true := by
          simp only [Term.s1, Bool.or_eq_true] at hs
          rcases hs with h | h
          · exact absurd h hc
          · exact h
        obtain ⟨hpth, hnm, hfm⟩ := hok path x hok'
        subst hpth
        simp only [Term.hasPrime] at hp
        subst hp
        simp only [Term.bp, if_neg hc, List.map_nil] at hf hr ⊢
        simp only [tw, hfm, hnm, ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact tw_other2 W _ ev neg _ hf hr
  | call path x args => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | enabled path x args => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | refuse r => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | unreachable r => intro n inside bs ev neg hs; simp [Term.s1] at hs
  | int v =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other2 W _ ev neg _ (hfr _ bs hs) (hrs _ bs hs hp)
  | bool b =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other2 W _ ev neg _ (hfr _ bs hs) (hrs _ bs hs hp)
  | setNil =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other2 W _ ev neg _ (hfr _ bs hs) (hrs _ bs hs hp)
  | range lo hi _ _ =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other2 W _ ev neg _ (hfr _ bs hs) (hrs _ bs hs hp)
  | setCons e r _ _ =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n => exact tw_other2 W _ ev neg _ (hfr _ bs hs) (hrs _ bs hs hp)
  | un op a ih =>
    intro n inside bs ev neg hs hp hd
    have hf := hfr _ bs hs
    have hr := hrs _ bs hs hp
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1] at hs
      simp only [Term.hasPrime] at hp
      have hda : (a.bp β bs).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      have ha := fun neg => ih n inside bs ev neg hs hp hda
      cases op with
      | not =>
        simp only [Term.bp, tw, ha]
        rfl
      | neg => exact tw_other2 W _ ev neg _ hf hr
  | bin op a b iha ihb =>
    intro n inside bs ev neg hs hp hd
    have hf := hfr _ bs hs
    have hr := hrs _ bs hs hp
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
      have hda : (a.bp β bs).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      have hdb : (b.bp β bs).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      have ha := fun ev neg => iha n inside bs ev neg hs.1 hp.1 hda
      have hb := fun ev neg => ihb n inside bs ev neg hs.2 hp.2 hdb
      have hfa := hfr a bs hs.1
      have hfb := hfr b bs hs.2
      cases op with
      | and =>
        simp only [Term.bp, tw, ha, hb]
        rfl
      | or =>
        simp only [Term.bp, tw, ha, hb]
        rfl
      | imp =>
        simp only [Term.bp, tw, ha, hb]
        rfl
      | iff =>
        simp only [Term.bp] at hr ⊢
        simp only [tw, hfa, hfb, hr, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      | eq =>
        simp only [Term.bp] at hr ⊢
        simp only [tw, hfa, hfb, hr, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      | ne =>
        simp only [Term.bp] at hr ⊢
        simp only [tw, hfa, hfb, hr, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      | _ => exact tw_other2 W _ ev neg _ hf hr
  | ite c0 a b _ iha ihb =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
      have hda : (a.bp β bs).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      have hdb : (b.bp β bs).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      simp only [Term.bp, tw, noRead_first W _ _ (hfr c0 bs hs.1.1), hrs c0 bs hs.1.1 hp.1.1,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, iha n inside bs ev neg hs.1.2 hp.1.2 hda,
        ihb n inside bs ev neg hs.2 hp.2 hdb]
      rfl
  | letE x v b _ ihb =>
    intro n inside bs ev neg hs hp hd
    have hl := hlc _ bs hs hp
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
      have hdb : (b.bp β (x :: bs)).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      have hb := ihb n inside (x :: bs) ev neg hs.2 hp.2 hdb
      rw [List.map_cons] at hb
      simp only [Term.bp] at hl ⊢
      simp only [tw, hl, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        noRead_first W _ _ (hfr v bs hs.1), hb]
      rfl
  | quant all x dom body _ ihb =>
    intro n inside bs ev neg hs hp hd
    cases n with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ n =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [Term.hasPrime, Bool.or_eq_false_iff] at hp
      have hdb : (body.bp β (x :: bs)).depth < n := by
        simp only [Term.bp, Term.depth] at hd
        omega
      have hb := ihb n inside (x :: bs) ev neg hs.2 hp.2 hdb
      rw [List.map_cons] at hb
      simp only [Term.bp, tw, noRead_first W _ _ (hfr dom bs hs.1), hrs dom bs hs.1 hp.1,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb]
      rfl

/-- THE WALK KEEPS A TEMPORAL PROPERTY THAT READS NO STEP. -/
theorem twProp_state (W : TW) (β : String → String) (ok : Path → String → Bool)
    (hok : ∀ path x, ok path x = true →
      path = [] ∧ W.names.contains x = false ∧ W.formulas.lookup x = none)
    (hrs : ∀ (tm : Term) (bs : List String), tm.s1 ok bs = true → tm.hasPrime = false →
      W.readsStep (bs.map β) (tm.bp β bs) = false)
    (pr : Property) (hs : pr.body.s1 ok [] = true) (hp : pr.body.hasPrime = false)
    (hgs : pr.goal.s1 ok [] = true) (hgp : pr.goal.hasPrime = false) :
    twProp W (bpProp β pr) = bpProp β pr := by
  have hf : 0 < twFuel := by
    unfold twFuel
    omega
  unfold twProp
  split
  · rename_i sh _
    dsimp only
    have hb : tw W (twFuel + (bpProp β pr).body.depth) [] [] (shapePlace sh).1.1
        (shapePlace sh).1.2 (bpProp β pr).body = .ok (bpProp β pr).body :=
      tw_state W β ok hok hrs pr.body _ [] [] _ _ hs hp (Nat.lt_add_of_pos_left hf)
    have hg : tw W (twFuel + (bpProp β pr).goal.depth) [] [] (shapePlace sh).2.1
        (shapePlace sh).2.2 (bpProp β pr).goal = .ok (bpProp β pr).goal :=
      tw_state W β ok hok hrs pr.goal _ [] [] _ _ hgs hgp (Nat.lt_add_of_pos_left hf)
    rw [hb, hg]
  · rfl

end Talia.Ref
