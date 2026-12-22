import Talia.Ref.Reading

/-!
# The frame of a step invariant after the rewrite

The rewrite puts the frame of a copy into the text: a step invariant `P` of the copy `a`
becomes `unchanged || P`, where `unchanged` is `a__n' == a__n` for each state of the copy
(`frameProp`, `Flatten.lean`). `Reading.lean` holds the reading of a formula of the stage
(`reading_sim`). This file proves:

1. `unch_rd`: the flat formula `unchanged` is true exactly when the frame of the copy is
   unchanged;
2. `step_invariant_copy`: the framed reading of a step invariant of a copy (its declaration:
   "the copy is unchanged, or P") is the framed reading of the flat `unchanged || P`;
3. `declared_same_frame`: the same for a context whose frame is the frame of the flat module
   (the entry).
-/

namespace Talia.Ref

/-! ## The flat formula `unchanged` -/

/-- The value of `n' == n` for a declared name, in two reads. -/
theorem eval_eqT (D : Decls) (s t : St) (y : String) :
    eval .scopeFirst D termFuel [] s t (.bin .eq (.ref [] y true) (.ref [] y false)) =
      (do let x ← D.read [] y true s t; let z ← D.read [] y false s t; op2 .eq x z) := by
  rw [show termFuel = 99998 + 1 + 1 from rfl]
  simp [eval, evalRef, bound, resolvePath]

/-- A state of the flat module with a place in the two states of a step. -/
def FlatSlot (w' : World) (fs : List File) (s t : St) (y : String) : Prop :=
  ∃ d' i, (flatCtx fs).find y = .state d' ∧
    w'.lay.findIdx? (· == (([] : IPath), y)) = some i ∧ i < s.size ∧ i < t.size ∧
    d'.kind ≠ .bool

/-- A read of a state of the flat module that is no Boolean is the value at its place. -/
theorem flat_readName (w' : World) (fs : List File) (y : String) (d' : StateDecl) (i : Nat)
    (hf : (flatCtx fs).find y = .state d') (hk : d'.kind ≠ .bool)
    (hi : w'.lay.findIdx? (· == (([] : IPath), y)) = some i) (s t : St) (hs : i < s.size)
    (ht : i < t.size) (primed : Bool) :
    ∀ k, DeepOr (readName w' k (flatCtx fs) [] y primed s t)
      (.int (slotGet w'.lay ([], y) (if primed then t else s)))
  | 0 => Or.inr ⟨_, deep_names, rfl⟩
  | 1 => Or.inr ⟨_, deep_insts, by simp only [readName, hf, curState]; rfl⟩
  | k + 2 => by
    left
    have hu : i < (if primed then t else s).size := by cases primed <;> simpa
    simp only [readName, hf]
    rw [curState_slot w' k (flatCtx fs) y _ i rfl hi hu]
    have hd : ∀ v, decodeVal d'.kind v = pure (.int v) := by
      intro v
      cases hkd : d'.kind with
      | int => rfl
      | bool => exact absurd hkd hk
      | enum _ => rfl
    simp only [pure_bind, hd]
    rfl

/-- One step formula of the flat module on a step that changes the state: its truth. -/
theorem atom_flat_changed (w' : World) (fs : List File) (k : Nat) (s t : St)
    (hst : t.toList ≠ s.toList) (F : St → St → Res Bool) (v : Bool) (hF : DeepOr (F s t) v) :
    DeepOr ((RF.atom (frame w' k (flatCtx fs)) F).rd .framed s t) v := by
  cases k with
  | zero => exact Or.inr ⟨_, deep_insts, rfl⟩
  | succ k =>
    simp only [RF.rd, frame_flat, pure_bind, readStep, if_neg hst]
    exact DeepOr.bind hF (Or.inl (by rw [rd_changed _ _ _ _ hst]; rfl))

/-- `a__n' == a__n` in the flat module, on a step that changes the state: the value at the
place of the state is the same before and after. -/
theorem eqT_rd (w' : World) (fs : List File) (s t : St) (y : String)
    (hy : FlatSlot w' fs s t y) (hst : t.toList ≠ s.toList) :
    ∀ k, DeepOr ((reading w' k (flatCtx fs) []
        (.bin .eq (.ref [] y true) (.ref [] y false))).rd .framed s t)
      (slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s)
  | 0 => Or.inr ⟨_, deep_formula, refuse_deep _ _ _⟩
  | k + 1 => by
    obtain ⟨d', i, hf, hi, hs, ht, hkb⟩ := hy
    have hok : okS (flatCtx fs) [] y = true := by simp [okS, hf]
    have hs1 : (Term.bin .eq (.ref [] y true) (.ref [] y false)).s1 (okS (flatCtx fs)) [] = true := by
      simp [Term.s1, hok]
    have h1 := primT_s1 w'.proj (flatCtx fs) _ [] hs1
    have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ [] hs1
    rw [show (Term.bin .eq (.ref [] y true) (.ref [] y false)).hasPrime = true from rfl] at h1
    rw [reading_atomic w' k (flatCtx fs) [] _ h1 h2 rfl]
    refine atom_flat_changed w' fs k s t hst _ _ ?_
    rw [eval_eqT]
    cases k with
    | zero => exact Or.inr ⟨_, deep_names, rfl⟩
    | succ k =>
      have hR1 := flat_readName w' fs y d' i hf hkb hi s t hs ht true k
      have hR2 := flat_readName w' fs y d' i hf hkb hi s t hs ht false k
      exact DeepOr.bind (DeepOr.bind hR1 (DeepOr.bind hR2 (Or.inl rfl))) (Or.inl rfl)

/-- `unchanged` of two states or more is a conjunction. -/
theorem unchOf_cons (y y2 : String) (rest : List String) :
    unchOf (y :: y2 :: rest) =
      .bin .and (.bin .eq (.ref [] y true) (.ref [] y false)) (unchOf (y2 :: rest)) := rfl

/-- `unchanged` is a term of stage S1 when each name is a state. -/
theorem unch_s1 (ok : Path → String → Bool) : ∀ ys : List String,
    (∀ y, y ∈ ys → ok [] y = true) → (unchOf ys).s1 ok [] = true
  | [], _ => rfl
  | [y], h => by simp [unchOf, Term.s1, h y]
  | y :: y2 :: rest, h => by
    have ih := unch_s1 ok (y2 :: rest) (fun z hz => h z (by simp [hz]))
    rw [unchOf_cons]
    simp [Term.s1, h y, ih]

/-- `unchanged` of one state or more reads a primed name. -/
theorem unch_prime : ∀ ys : List String, ys ≠ [] → (unchOf ys).hasPrime = true
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: _ :: _, _ => rfl

/-- The reading of a conjunction that reads a step. -/
theorem reading_and (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h1 : primT w.proj c.files (keys sc) (.bin .and a b) = true)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin .and a b) = false) :
    reading w (n + 1) c sc (.bin .and a b) = .and (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The reading of a disjunction that reads a step. -/
theorem reading_or (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h1 : primT w.proj c.files (keys sc) (.bin .or a b) = true)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin .or a b) = false) :
    reading w (n + 1) c sc (.bin .or a b) = .or (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h1, h2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `DeepOr` passes through a conjunction of two readings. -/
theorem DeepOr.and {x y : Res Bool} {a b : Bool} (hx : DeepOr x a) (hy : DeepOr y b) :
    DeepOr (do if ← x then y else pure false) (a && b) := by
  rcases hx with rfl | ⟨e, he, rfl⟩
  · cases a
    · exact Or.inl rfl
    · exact hy
  · exact Or.inr ⟨e, he, rfl⟩

/-- THE FLAT FORMULA `unchanged`, on a step that changes the state, is true exactly when each
of its states has one value before and after the step. -/
theorem unch_rd (w' : World) (fs : List File) (s t : St) (hst : t.toList ≠ s.toList) :
    ∀ (ys : List String), ys ≠ [] → (∀ y, y ∈ ys → FlatSlot w' fs s t y) → ∀ k,
      DeepOr ((reading w' k (flatCtx fs) [] (unchOf ys)).rd .framed s t)
        (ys.all (fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s))
  | [], h, _, _ => absurd rfl h
  | [y], _, hy, k => by
    have h := eqT_rd w' fs s t y (hy y (by simp)) hst k
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact h
  | y :: y2 :: rest, _, hy, k => by
    cases k with
    | zero => exact Or.inr ⟨_, deep_formula, refuse_deep _ _ _⟩
    | succ k =>
      have hok : ∀ z, z ∈ y :: y2 :: rest → okS (flatCtx fs) [] z = true := fun z hz => by
        obtain ⟨d', _, hf, _⟩ := hy z hz
        simp [okS, hf]
      have hs1 := unch_s1 (okS (flatCtx fs)) (y :: y2 :: rest) hok
      have h1 := primT_s1 w'.proj (flatCtx fs) _ [] hs1
      have h2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ [] hs1
      rw [unch_prime _ (by simp)] at h1
      rw [unchOf_cons] at h1 h2 ⊢
      rw [reading_and w' k (flatCtx fs) [] _ _ h1 h2]
      have ha := eqT_rd w' fs s t y (hy y (by simp)) hst k
      have hb := unch_rd w' fs s t hst (y2 :: rest) (by simp) (fun z hz => hy z (by simp [hz])) k
      exact DeepOr.and ha hb

/-- `all` of two tests that agree on each entry of the list. -/
theorem all_congr_mem {α : Type} (f g : α → Bool) : ∀ l : List α,
    (∀ a, a ∈ l → f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a (by simp), all_congr_mem f g l (fun x hx => h x (by simp [hx]))]

/-- `all` over two lists of values is the equality of the lists. -/
theorem all_eq_map {α : Type} (g h : α → Int) : ∀ l : List α,
    l.all (fun d => g d == h d) = decide (l.map g = l.map h)
  | [] => by simp
  | d :: l => by
    have ih := all_eq_map g h l
    simp only [List.all_cons, ih, List.map_cons, List.cons.injEq, Bool.decide_and]
    rfl

/-! ## The frame of a step invariant -/

/-- A read with the frame unchanged, framed: true, and the formula is not read. -/
theorem readStep_unchanged (a b : Frame) (F : Res Bool) (h : b = a) :
    readStep .framed a b F = (pure true : Res Bool) := by
  subst h
  simp [readStep, Mode.rd]

/-- A read on a step that changes the frame, of a formula with a value. -/
theorem readStep_changed_ok (m : Mode) {a b : Frame} (h : b ≠ a) {F : Res Bool} {v : Bool}
    (hF : F = .ok v) : readStep m a b F = pure v := by
  simp only [readStep, if_neg h, hF]
  show (pure (decide (m.rd (fun _ _ => v = true) a b)) : Res Bool) = pure v
  rw [rd_changed m a b v h]

/-- A read on a step that changes the frame, of a formula with no value. -/
theorem readStep_changed_err (m : Mode) {a b : Frame} (h : b ≠ a) {F : Res Bool} {e : String}
    (hF : F = .error e) : readStep m a b F = .error e := by
  simp only [readStep, if_neg h, hF]
  rfl

/-- THE FRAME OF A STEP INVARIANT OF A COPY. The reference reads the step invariant `P` of a
plain copy as its declaration: "the copy is unchanged, or P", with the frame of the copy
(`declared`). The flat module holds `unchanged || P'`, where `unchanged` is `a__n' == a__n`
for each state of the copy and `P'` is `P` after the two passes, and it reads the property
with the frame of the whole model. The two framed readings agree on each step: when the
whole state is unchanged both are true; when the copy is unchanged the reference is true
and `unchanged` is true; when the copy changed both read `P`, and the readings of `P` agree
(`reading_sim`). -/
theorem step_invariant_copy {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) (a : String) (hpath : c.path = [(a, none)])
    (hi : c.insts = []) (hne : c.states ≠ [])
    (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true) (pr pr' : Property)
    (hb : ∀ z, z ∈ pr.body.binders → π.B z) (hs : pr.body.s1 (okW c π.oki) [] = true)
    (hp : pr.body.hasPrime = true)
    (hpr' : pr'.body = .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
      ((pr.body.bp π.β []).fl π.r []))
    (s t : St) (hss : SlotsOk w c s) (hst : SlotsOk w c t) :
    ∀ n n', Agree ((declared w n c pr).rd .framed s t)
      ((declared w' n' (flatCtx fs) pr').rd .framed s t) := by
  intro n n'
  cases n with
  | zero => exact AgreeR.deepL deep_formula _
  | succ n =>
  cases n' with
  | zero => exact AgreeR.deepR deep_formula _
  | succ n' =>
    have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
    have ht : ((pr.body.bp π.β []).fl π.r []).s1 (okS (flatCtx fs)) [] = true ∧
        ((pr.body.bp π.β []).fl π.r []).hasPrime = pr.body.hasPrime :=
      tr_s1 hc pr.body [] hnil hb hs
    have hstepR : isStep w.proj c.files pr.body = true := by
      simp only [isStep, primT_g w.proj c.files _ (static_copy hc) pr.body [] hs, hp, Bool.true_or]
    have hpB : primT w'.proj (flatCtx fs).files [] ((pr.body.bp π.β []).fl π.r []) = true := by
      have h := primT_s1 w'.proj (flatCtx fs) ((pr.body.bp π.β []).fl π.r []) [] ht.1
      rw [ht.2, hp] at h
      exact h
    have hstepF : isStep w'.proj (flatCtx fs).files pr'.body = true := by
      rw [hpr']
      simp only [isStep, primT, hpB, Bool.or_true, Bool.true_or]
    have hfl0 : ∀ x, fl2 c.path x = flatName a x := fun x => by rw [hpath]; rfl
    have hsU0 : (unchOf (c.states.map (fun d => flatName a d.name))).s1
        (okS (flatCtx fs)) [] = true :=
      unch_s1 _ _ (fun y hy => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
        obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
        rw [hfl0] at hd'
        simp [okS, hd'])
    have hoR : formulaT w.proj c.files pr.body = false := by
      simp only [formulaT, namedT_g w.proj c.files _ (static_copy hc) deepFuel pr.body [] hs,
        Bool.false_and]
    have hoF : formulaT w'.proj (flatCtx fs).files pr'.body = false := by
      rw [hpr']
      have hsF0 : (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
          ((pr.body.bp π.β []).fl π.r [])).s1 (okS (flatCtx fs)) [] = true := by
        have h := ht.1
        simp only [Term.s1, hsU0, Bool.true_and]
        exact h
      simp only [formulaT, namedT_s1 w'.proj (flatCtx fs) deepFuel _ [] hsF0, Bool.false_and]
    rw [declared_step w n c pr hstepR hoR, declared_step w' n' (flatCtx fs) pr' hstepF hoF, hpr']
    simp only [RF.rd]
    have hp0 : c.path ≠ [] := by rw [hpath]; simp
    rcases frame_copy w c s hp0 hc.nomaps hi hss n with h1 | ⟨e, he, h1⟩
    · rcases frame_copy w c t hp0 hc.nomaps hi hst n with h2 | ⟨e, he, h2⟩
      · cases n' with
        | zero =>
          rw [h1, h2]
          exact AgreeR.deepR deep_insts _
        | succ n' =>
          rw [h1, h2]
          simp only [frame_flat]
          show Agree (readStep .framed (fv w c s) (fv w c t) _)
            (readStep .framed s.toList t.toList _)
          by_cases hts : t.toList = s.toList
          · have hfv : fv w c t = fv w c s := by rw [Array.toList_inj.mp hts]
            rw [readStep_unchanged _ _ _ hfv, readStep_unchanged _ _ _ hts]
            exact Agree.rfl
          · -- the flat names of the states, and their places
            have hfl : ∀ x, fl2 c.path x = flatName a x := fun x => by rw [hpath]; rfl
            have hflat : ∀ y, y ∈ c.states.map (fun d => flatName a d.name) →
                FlatSlot w' fs s t y := fun y hy => by
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
              obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
              obtain ⟨i, hi1, hi2⟩ := hss d hd
              obtain ⟨j, hj1, hj2⟩ := hst d hd
              have hij : j = i := by
                rw [hi1] at hj1
                exact (Option.some.inj hj1).symm
              subst hij
              have hsl := hc.slot d.name (hstates d hd)
              rw [hfl] at hd' hsl
              exact ⟨d', j, hd', hsl.trans hi1, hi2, hj2,
                (by obtain ⟨d0, hd0⟩ := okS_state (hstates d hd)
                    rw [hdk d0 hd0]
                    exact hc.nobool hp0 _ _ hd0)⟩
            have hys : c.states.map (fun d => flatName a d.name) ≠ [] := by
              intro h
              exact hne (List.map_eq_nil_iff.mp h)
            have hall : (c.states.map (fun d => flatName a d.name)).all
                (fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s) =
                decide (fv w c t = fv w c s) := by
              have hg : ∀ (u : St) (d : StateDecl), d ∈ c.states →
                  slotGet w'.lay ([], flatName a d.name) u = slotGet w.lay (c.path, d.name) u :=
                fun u d hd => by
                  have hsl := hc.slot d.name (hstates d hd)
                  rw [hfl] at hsl
                  simp only [slotGet, hsl]
              rw [List.all_map]
              have e1 : c.states.all ((fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s) ∘
                  fun d => flatName a d.name) =
                  c.states.all (fun d => slotGet w.lay (c.path, d.name) t ==
                    slotGet w.lay (c.path, d.name) s) :=
                all_congr_mem _ _ _ (fun d hd => by
                  simp only [Function.comp, hg t d hd, hg s d hd])
              rw [e1, all_eq_map]
              rfl
            have hsU : (unchOf (c.states.map (fun d => flatName a d.name))).s1
                (okS (flatCtx fs)) [] = true :=
              unch_s1 _ _ (fun y hy => by
                obtain ⟨d', _, hf, _⟩ := hflat y hy
                simp [okS, hf])
            have hsF : (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
                ((pr.body.bp π.β []).fl π.r [])).s1 (okS (flatCtx fs)) [] = true := by
              have h := ht.1
              simp only [Term.s1, hsU, Bool.true_and]
              exact h
            have g1 := primT_s1 w'.proj (flatCtx fs) _ [] hsF
            have g2 := namedT_s1 w'.proj (flatCtx fs) deepFuel _ [] hsF
            rw [show (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
                ((pr.body.bp π.β []).fl π.r [])).hasPrime = true from by
              simp only [Term.hasPrime, unch_prime _ hys, Bool.true_or]] at g1
            rw [reading_or w' n' (flatCtx fs) [] _ _ g1 g2]
            simp only [RF.rd]
            have hU := unch_rd w' fs s t hts _ hys hflat n'
            rw [hall] at hU
            by_cases hfv : fv w c t = fv w c s
            · rw [readStep_unchanged _ _ _ hfv]
              rw [decide_eq_true hfv] at hU
              rcases hU with hU | ⟨e, he, hU⟩
              · rw [readStep_changed_ok .framed hts (v := true) (by rw [hU]; rfl)]
                exact Agree.rfl
              · rw [readStep_changed_err .framed hts (e := e) (by rw [hU]; rfl)]
                exact AgreeR.deepR he _
            · rw [decide_eq_false hfv] at hU
              rcases hU with hU | ⟨e, he, hU⟩
              · rw [hU]
                exact readStep_changed .framed hfv hts
                  (reading_sim hc s t (atomOk_copy w w' fs c s t hp0 hc.nomaps hi hss hst hfv)
                    n n' pr.body [] .framed hnil hb hs)
              · rw [readStep_changed_err .framed hts (e := e) (by rw [hU]; rfl)]
                exact AgreeR.deepR he _
      · rw [h1, h2]
        exact AgreeR.deepL he _
    · rw [h1]
      exact AgreeR.deepL he _

/-- AN INVARIANT OF A CONTEXT WITH THE FRAME OF THE FLAT MODULE (the entry): its declaration
has after the rename the same reading on each step where one read agrees. A step invariant
is one step formula on the two sides, with one frame. -/
theorem declared_same_frame {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) (s t : St) (hat : AtomOk w w' fs c s t)
    (pr pr' : Property) (hb : ∀ z, z ∈ pr.body.binders → π.B z)
    (hs : pr.body.s1 (okW c π.oki) [] = true) (hpr' : pr'.body = (pr.body.bp π.β []).fl π.r [])
    (m : Mode) :
    ∀ n n', Agree ((declared w n c pr).rd m s t) ((declared w' n' (flatCtx fs) pr').rd m s t) := by
  intro n n'
  cases n with
  | zero => exact AgreeR.deepL deep_formula _
  | succ n =>
  cases n' with
  | zero => exact AgreeR.deepR deep_formula _
  | succ n' =>
    have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
    have ht : ((pr.body.bp π.β []).fl π.r []).s1 (okS (flatCtx fs)) [] = true ∧
        ((pr.body.bp π.β []).fl π.r []).hasPrime = pr.body.hasPrime :=
      tr_s1 hc pr.body [] hnil hb hs
    have h1 := primT_g w.proj c.files _ (static_copy hc) pr.body [] hs
    have h2 := namedT_g w.proj c.files _ (static_copy hc) deepFuel pr.body [] hs
    have h1' := primT_s1 w'.proj (flatCtx fs) ((pr.body.bp π.β []).fl π.r []) [] ht.1
    have h2' := namedT_s1 w'.proj (flatCtx fs) deepFuel ((pr.body.bp π.β []).fl π.r []) [] ht.1
    rw [ht.2] at h1'
    have hsim := reading_sim hc s t hat n n' pr.body []
    cases hp : pr.body.hasPrime with
    | false =>
      rw [hp] at h1 h1'
      simp only [declared, isStep, hpr', h1, h2, h1', h2', Bool.or_self, Bool.false_eq_true,
        ↓reduceIte]
      exact hsim m hnil hb hs
    | true =>
      rw [hp] at h1 h1'
      simp only [declared, isStep, formulaT, hpr', h1, h1', h2, h2', Bool.true_or, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, RF.rd]
      exact hat n n' m _ _ (hsim .framed hnil hb hs)

end Talia.Ref
