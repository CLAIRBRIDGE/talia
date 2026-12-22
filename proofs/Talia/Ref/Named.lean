import Talia.Ref.Stage2Props
import Talia.Ref.ActDepth
import Talia.Ref.EntryAct

/-!
# Stage S2: a read of a step invariant of the own template by name (`tw_named`)

The reference reads the name `P` of a step invariant as its declaration (`declared`): ONE step
formula with the frame of the copy around the framed reading of the body. The walk leaves `P`
at a framed place and writes `!unchanged && P` at an angle place; after the rename the name is
`a__P`, and the flat module reads `a__P` as its declaration `unchanged || P'` with the frame of
the whole model.

1. `reading_inv`: the reading of such a name is `declared`, from the depth 2 on.
2. `atom_mode`: one step formula on a step that changes its frame has one value in the two
   modes.
3. `name_rd`: the leaf. Framed: `step_invariant_copy`. Angle: on a step that leaves the copy
   unchanged both sides are false; on a step that changes the copy both are the framed
   readings.
4. `tw_named`: by induction over `Term.s2w` (`!`, `&&`, `||`, `=>` over the terms of the
   second and the third part and over such names).
5. `names_copy`: the walk of the checker on the template of a plain instance has what the
   lemma needs of the names (`NameS`).
-/

namespace Talia.Ref

/-! ## The shapes of `reading` and of `namedT` for a formula that reads a name -/

/-- The reading of a negation that reads a step invariant by name. -/
theorem reading_notN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a : Term)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.un .not a) = true) :
    reading w (n + 1) c sc (.un .not a) = .not (reading w n c sc a) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The reading of a conjunction that reads a step invariant by name. -/
theorem reading_andN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin .and a b) = true) :
    reading w (n + 1) c sc (.bin .and a b) = .and (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The reading of a disjunction that reads a step invariant by name. -/
theorem reading_orN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin .or a b) = true) :
    reading w (n + 1) c sc (.bin .or a b) = .or (reading w n c sc a) (reading w n c sc b) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The reading of an implication that reads a step invariant by name. -/
theorem reading_impN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a b : Term)
    (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin .imp a b) = true) :
    reading w (n + 1) c sc (.bin .imp a b) =
      .or (.not (reading w n c sc a)) (reading w n c sc b) := by
  simp only [reading, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- "Reads a step invariant by name" under one operator with one operand. -/
theorem namedT_un (p : Project) (j : Nat) (files : List File) (bs : List String) (op : Op1)
    (a : Term) : namedT p (j + 1) files bs (.un op a) = namedT p j files bs a := rfl

/-- "Reads a step invariant by name" under one operator with two operands. -/
theorem namedT_bin (p : Project) (j : Nat) (files : List File) (bs : List String) (op : Op2)
    (a b : Term) :
    namedT p (j + 1) files bs (.bin op a b) =
      (namedT p j files bs a || namedT p j files bs b) := rfl

/-- A name with no path is read in the template itself. -/
theorem lookup_own (p : Project) (files : List File) (x : String) :
    lookupStatic p files [] x = findDecl files x := by
  simp [lookupStatic, tmplAt]

/-- THE NAME OF A STEP INVARIANT READS A STEP INVARIANT BY NAME, at each depth above 0. -/
theorem namedT_inv (p : Project) (c : Ctx) (x : String) (pr : Property)
    (hf : c.find x = .prop pr) (hk : pr.kind = .invariant)
    (hp : primT p c.files [] pr.body = true) :
    ∀ j, 0 < j → namedT p j c.files [] (.ref [] x false) = true := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hl : lookupStatic p c.files [] x = .prop pr := (lookup_own p c.files x).trans hf
  simp [namedT, hl, hk, tmplAt, hp]

/-- THE READING OF THE NAME OF A STEP INVARIANT IS ITS DECLARATION, from the depth 2 on (at the
depth 1 `descend` ends at its bound and the reading is a refusal). -/
theorem reading_inv (w : World) (n : Nat) (c : Ctx) (x : String) (pr : Property)
    (hf : c.find x = .prop pr) (hk : pr.kind = .invariant)
    (hp : primT w.proj c.files [] pr.body = true) :
    reading w (n + 1 + 1) c [] (.ref [] x false) = declared w (n + 1) c pr := by
  have hl : lookupStatic w.proj c.files [] x = .prop pr := (lookup_own w.proj c.files x).trans hf
  have h1 : primT w.proj c.files (keys ([] : Scope)) (.ref [] x false) = false := by
    simp [primT, hl]
  have h2 : namedT w.proj deepFuel c.files (keys ([] : Scope)) (.ref [] x false) = true :=
    namedT_inv w.proj c x pr hf hk hp deepFuel (by unfold deepFuel; omega)
  simp only [reading, h1, h2, hl, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- THE READING OF THE NAME OF AN INVARIANT IS ITS DECLARATION, from the depth 2 on, when the
name reads a step invariant by name. -/
theorem reading_name (w : World) (n : Nat) (c : Ctx) (x : String) (pr : Property)
    (hf : c.find x = .prop pr)
    (h2 : namedT w.proj deepFuel c.files (keys ([] : Scope)) (.ref [] x false) = true) :
    reading w (n + 1 + 1) c [] (.ref [] x false) = declared w (n + 1) c pr := by
  have hl : lookupStatic w.proj c.files [] x = .prop pr := (lookup_own w.proj c.files x).trans hf
  have h1 : primT w.proj c.files (keys ([] : Scope)) (.ref [] x false) = false := by
    simp [primT, hl]
  simp only [reading, h1, h2, hl, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- ONE STEP FORMULA ON A STEP THAT CHANGES ITS FRAME HAS ONE VALUE IN THE TWO MODES: angle is
"the frame changed, and F", framed is "the frame is unchanged, or F". -/
theorem atom_mode (fr : St → Res Frame) (F : St → St → Res Bool) (s t : St)
    (h : ∀ a b, fr s = .ok a → fr t = .ok b → b ≠ a) :
    (RF.atom fr F).rd .angle s t = (RF.atom fr F).rd .framed s t := by
  simp only [RF.rd]
  cases ha : fr s with
  | error e => rfl
  | ok a =>
    cases hb : fr t with
    | error e => rfl
    | ok b =>
      have hne := h a b ha hb
      show readStep .angle a b (F s t) = readStep .framed a b (F s t)
      generalize F s t = R
      cases R with
      | ok v =>
        rw [readStep_changed_ok .angle hne rfl, readStep_changed_ok .framed hne rfl]
      | error e =>
        rw [readStep_changed_err .angle hne rfl, readStep_changed_err .framed hne rfl]

/-! ## The leaf: the name of a step invariant -/

/-- THE NAME OF A STEP INVARIANT OF A COPY AFTER THE WALK. The reference reads the name `P` as
its declaration, with the frame of the copy. At a framed place the walk leaves the name, and
the flat `a__P` is `unchanged || P'` (`step_invariant_copy`). At an angle place the walk
writes `!unchanged && P`: on a step that leaves the copy unchanged the reference gives false,
`unchanged` is true, and the flat side gives false and does not read `a__P`; on a step that
changes the copy each side is one step formula whose frame changed, so its angle reading is
its framed reading (`atom_mode`). A body that tests an action is a term
of the wider stage that reads a step (`Term.stepC`). -/
theorem name_rd {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hA : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)])
    (hi : c.insts = []) (hne : c.states ≠ [])
    (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true) (x : String) (pr pr' : Property)
    (hf : c.find x = .prop pr) (hk : pr.kind = .invariant)
    (hb : ∀ z, z ∈ pr.body.binders → π.B z) (hs : pr.body.s1 (okX c π.oki) [] = true)
    (hp : pr.body.stepC c [] = true)
    (hf' : (flatCtx fs).find (flatName a x) = .prop pr') (hk' : pr'.kind = .invariant)
    (hpr' : pr'.body = .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
      ((pr.body.bp π.β []).fl π.r []))
    (s t : St) (hss : SlotsOk w c s) (hst : SlotsOk w c t) :
    (∀ n n', 2 ≤ n → 2 ≤ n' →
      Agree ((reading w n c [] (.ref [] x false)).rd .framed s t)
        ((reading w' n' (flatCtx fs) [] (.ref [] (flatName a x) false)).rd .framed s t)) ∧
    (∀ n n', 2 ≤ n → 3 ≤ n' →
      Agree ((reading w n c [] (.ref [] x false)).rd .angle s t)
        ((reading w' n' (flatCtx fs) []
          (.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
            (.ref [] (flatName a x) false))).rd .angle s t)) := by
  have hc := hA.base
  have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
  have ht : ((pr.body.bp π.β []).fl π.r []).s1 (okF fs) [] = true ∧
      ((pr.body.bp π.β []).fl π.r []).stepC (flatCtx fs) [] = pr.body.stepC c [] :=
    tr_x hA pr.body [] hnil hb hs
  have hprimR : primT w.proj c.files [] pr.body = true := by
    rw [primT_xp w.proj c _ (xpath_copy hc) pr.body [] hs, hp]
  have hstepR : isStep w.proj c.files pr.body = true := by
    simp only [isStep, hprimR, Bool.true_or]
  have hpB : primT w'.proj (flatCtx fs).files [] ((pr.body.bp π.β []).fl π.r []) = true := by
    have h := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] ht.1
    rw [ht.2, hp] at h
    exact h
  have hprimF : primT w'.proj (flatCtx fs).files [] pr'.body = true := by
    rw [hpr']
    simp only [primT, hpB, Bool.or_true]
  have hstepF : isStep w'.proj (flatCtx fs).files pr'.body = true := by
    simp only [isStep, hprimF, Bool.true_or]
  have hfl0 : ∀ y, fl2 c.path y = flatName a y := fun y => by rw [hpath]; rfl
  have hsU0 : (unchOf (c.states.map (fun d => flatName a d.name))).s1
      (okS (flatCtx fs)) [] = true :=
    unch_s1 _ _ (fun y hy => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
      rw [hfl0] at hd'
      simp [okS, hd'])
  have hsUx : (unchOf (c.states.map (fun d => flatName a d.name))).s1 (okF fs) [] = true :=
    s1_wideX (s1_wide hsU0)
  have hoR : formulaT w.proj c.files pr.body = false := by
    simp only [formulaT, namedT_g2 w.proj c.files _ (static2_copy hc) deepFuel pr.body [] hs,
      Bool.false_and]
  have hoF : formulaT w'.proj (flatCtx fs).files pr'.body = false := by
    rw [hpr']
    have hsF0 : (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        ((pr.body.bp π.β []).fl π.r [])).s1 (okF fs) [] = true := by
      simp only [Term.s1, hsUx, ht.1, Bool.and_self]
    simp only [formulaT, namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
      [] hsF0, Bool.false_and]
  have hp0 : c.path ≠ [] := by rw [hpath]; simp
  have hSIC := fun n n' => step_invariant_copyA hA a hpath hi hne hstates pr pr' hb hs hp hpr'
    s t hss hst n n'
  refine ⟨fun n n' hn hn' => ?_, fun n n' hn hn' => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', n' = j' + 1 + 1 := ⟨n' - 2, by omega⟩
    rw [reading_inv w j c x pr hf hk hprimR,
      reading_inv w' j' (flatCtx fs) (flatName a x) pr' hf' hk' hprimF]
    exact hSIC (j + 1) (j' + 1)
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, n' = i + 1 + 1 + 1 := ⟨n' - 3, by omega⟩
    have hys : c.states.map (fun d => flatName a d.name) ≠ [] := fun h =>
      hne (List.map_eq_nil_iff.mp h)
    have hpU : (unchOf (c.states.map (fun d => flatName a d.name))).stepC (flatCtx fs) [] =
        true := unch_stepC _ _ _ hys
    have hsN : (Term.un .not (unchOf (c.states.map (fun d => flatName a d.name)))).s1
        (okF fs) [] = true := by
      simp only [Term.s1]
      exact hsUx
    have g3 := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] hsN
    have g4 := namedT_g2 w'.proj (flatCtx fs).files (okF fs)
      (static2_own w'.proj (flatCtx fs)) deepFuel _ [] hsN
    rw [show (Term.un Op1.not (unchOf (c.states.map (fun d => flatName a d.name)))).stepC
        (flatCtx fs) [] = true from hpU] at g3
    have hnamedF : namedT w'.proj deepFuel (flatCtx fs).files []
        (.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
          (.ref [] (flatName a x) false)) = true := by
      rw [show deepFuel = 99998 + 1 + 1 from rfl, namedT_bin,
        namedT_inv w'.proj (flatCtx fs) (flatName a x) pr' hf' hk' hprimF (99998 + 1)
          (by omega), Bool.or_true]
    rw [reading_inv w j c x pr hf hk hprimR,
      reading_andN w' (i + 1 + 1) (flatCtx fs) [] _ _ hnamedF,
      reading_not w' (i + 1) (flatCtx fs) [] _ g3 g4,
      reading_inv w' i (flatCtx fs) (flatName a x) pr' hf' hk' hprimF]
    have hU := unch_copy_rd hc a hpath hne hstates ([] : Scope) (fun d _ => by simp [keys]) s t
      hss hst (i + 1)
    by_cases hfv : fv w c t = fv w c s
    · rw [decide_eq_true hfv] at hU
      rcases hU with hU | ⟨e, he, hU⟩
      · rw [rd_and_not_true _ _ .angle s t hU, declared_step w j c pr hstepR hoR]
        exact DeepOr.agree (atom_copy_same_angle w c s t hp0 hc.nomaps hi hss hst hfv _ j)
          (Or.inl rfl)
      · rw [rd_and_not_err _ _ .angle s t e hU]
        exact AgreeR.deepR he _
    · rw [decide_eq_false hfv] at hU
      rcases hU with hU | ⟨e, he, hU⟩
      · rw [rd_and_not_false _ _ .angle s t hU]
        have e1 : (declared w (j + 1) c pr).rd .angle s t =
            (declared w (j + 1) c pr).rd .framed s t := by
          rw [declared_step w j c pr hstepR hoR]
          refine atom_mode _ _ s t (fun fa fb ha hb' => ?_)
          rcases frame_copy w c s hp0 hc.nomaps hi hss j with h1 | ⟨e, _, h1⟩
          · rcases frame_copy w c t hp0 hc.nomaps hi hst j with h2 | ⟨e, _, h2⟩
            · rw [h1] at ha
              rw [h2] at hb'
              cases ha
              cases hb'
              exact hfv
            · rw [h2] at hb'
              cases hb'
          · rw [h1] at ha
            cases ha
        have e2 : (declared w' (i + 1) (flatCtx fs) pr').rd .angle s t =
            (declared w' (i + 1) (flatCtx fs) pr').rd .framed s t := by
          rw [declared_step w' i (flatCtx fs) pr' hstepF hoF]
          refine atom_mode _ _ s t (fun fa fb ha hb' => ?_)
          cases i with
          | zero =>
            have h0 : frame w' 0 (flatCtx fs) s = .error "depth: the instances are too deep" :=
              rfl
            rw [h0] at ha
            cases ha
          | succ i =>
            rw [frame_flat] at ha hb'
            cases ha
            cases hb'
            exact fun hts => hfv (by rw [Array.toList_inj.mp hts])
        rw [e1, e2]
        exact hSIC (j + 1) (i + 1)
      · rw [rd_and_not_err _ _ .angle s t e hU]
        exact AgreeR.deepR he _

/-! ## The leaf: the name of an invariant that reads another by name (K2) -/

/-- A term whose names are states and actions reads no step invariant of an instance
(`ownerT`). -/
theorem ownerT_g2 (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk2 p files ok) : ∀ (n : Nat) (tm : Term) (bs : List String),
    tm.s1 ok bs = true → ownerT p n files bs tm = false := by
  intro n
  induction n with
  | zero => intro tm bs _; rfl
  | succ n ih =>
    intro tm bs hs
    cases tm with
    | ref path x primed =>
      simp only [Term.s1] at hs
      cases hok : ok path x with
      | true =>
        rcases hst path x hok with ⟨d, hl⟩ | ⟨d, hl⟩ <;> simp [ownerT, hl]
      | false =>
        simp only [hok, Bool.or_false, Bool.and_eq_true] at hs
        obtain ⟨⟨hp, _⟩, hc⟩ := hs
        have hm : x ∈ bs := by simpa using hc
        simp [ownerT, hp, hm]
    | call path x args => simp [Term.s1] at hs
    | enabled path x args => simp [Term.s1] at hs
    | refuse r => simp [Term.s1] at hs
    | unreachable r => simp [Term.s1] at hs
    | int v => rfl
    | bool b => rfl
    | setNil => rfl
    | un op a =>
      simp only [Term.s1] at hs
      simp only [ownerT, ih a bs hs]
    | bin op a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih a bs hs.1, ih b bs hs.2, Bool.or_self]
    | ite c0 a b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih c0 bs hs.1.1, ih a bs hs.1.2, ih b bs hs.2, Bool.or_self]
    | letE x v b =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih v bs hs.1, ih b (x :: bs) hs.2, Bool.or_self]
    | range lo hi =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih lo bs hs.1, ih hi bs hs.2, Bool.or_self]
    | setCons e r =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih e bs hs.1, ih r bs hs.2, Bool.or_self]
    | quant all x dom body =>
      simp only [Term.s1, Bool.and_eq_true] at hs
      simp only [ownerT, ih dom bs hs.1, ih body (x :: bs) hs.2, Bool.or_self]

/-- A read of an invariant of the own template by name reads a step invariant of an instance
when its body does, one level below. -/
theorem ownerT_own (p : Project) (files : List File) (y : String) (pr : Property)
    (hl : lookupStatic p files [] y = .prop pr) (hk : pr.kind = .invariant) (j : Nat) :
    ownerT p (j + 1) files [] (.ref [] y false) = ownerT p j files [] pr.body := by
  simp [ownerT, hl, hk, tmplAt, instAt]

/-- THE NAME OF AN INVARIANT OF A COPY THAT READS ANOTHER BY NAME (K2 with one link: `upn { up }`,
where `up` is an invariant of `invS`). The reference reads `upn` as its declaration: one step
formula with the frame of the copy around the framed reading of `up`, which is the declaration
of `up`. The flat module declares `a__upn` as `unchanged || a__up` and `a__up` as
`unchanged || P'`. Framed: on a step that leaves the whole state unchanged both are true; on a
step that leaves the copy unchanged the reference is true and the flat `unchanged` is true; on a
step that changes the copy the two sides are the framed declarations of `up` and of `a__up`,
which agree (`step_invariant_copyA`). Angle: as in `name_rd` (`atom_mode`). The floors (the
depth 4 on the side of the reference, 5 and 6 on the flat side) are the two declared levels of
the chain; below them the inner read of `up` meets the wart of the reference (a refusal that is
no failure for depth). -/
theorem name_rd2 {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hA : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)])
    (hi : c.insts = []) (hne : c.states ≠ [])
    (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true) (x y : String)
    (prx pry prx' pry' : Property)
    (hfx : c.find x = .prop prx) (hkx : prx.kind = .invariant) (hbx : prx.body = .ref [] y false)
    (hfy : c.find y = .prop pry) (hky : pry.kind = .invariant)
    (hby : ∀ z, z ∈ pry.body.binders → π.B z) (hsy : pry.body.s1 (okX c π.oki) [] = true)
    (hpy : pry.body.stepC c [] = true)
    (hf'x : (flatCtx fs).find (flatName a x) = .prop prx') (hk'x : prx'.kind = .invariant)
    (hpr'x : prx'.body = .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
      (.ref [] (flatName a y) false))
    (hf'y : (flatCtx fs).find (flatName a y) = .prop pry') (hk'y : pry'.kind = .invariant)
    (hpr'y : pry'.body = .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
      ((pry.body.bp π.β []).fl π.r []))
    (s t : St) (hss : SlotsOk w c s) (hst : SlotsOk w c t) :
    (∀ n n', 4 ≤ n → 5 ≤ n' →
      Agree ((reading w n c [] (.ref [] x false)).rd .framed s t)
        ((reading w' n' (flatCtx fs) [] (.ref [] (flatName a x) false)).rd .framed s t)) ∧
    (∀ n n', 4 ≤ n → 6 ≤ n' →
      Agree ((reading w n c [] (.ref [] x false)).rd .angle s t)
        ((reading w' n' (flatCtx fs) []
          (.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
            (.ref [] (flatName a x) false))).rd .angle s t)) := by
  have hc := hA.base
  have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
  have ht : ((pry.body.bp π.β []).fl π.r []).s1 (okF fs) [] = true ∧
      ((pry.body.bp π.β []).fl π.r []).stepC (flatCtx fs) [] = pry.body.stepC c [] :=
    tr_x hA pry.body [] hnil hby hsy
  have hnilF : ∀ path z, okF fs path z = true → path = [] := fun _ _ h => okX_nil h
  have hly : lookupStatic w.proj c.files [] y = .prop pry := (lookup_own w.proj c.files y).trans hfy
  have hlx : lookupStatic w.proj c.files [] x = .prop prx := (lookup_own w.proj c.files x).trans hfx
  have hprimRy : primT w.proj c.files [] pry.body = true := by
    rw [primT_xp w.proj c _ (xpath_copy hc) pry.body [] hsy, hpy]
  have hpB : primT w'.proj (flatCtx fs).files [] ((pry.body.bp π.β []).fl π.r []) = true := by
    have h := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ [] ht.1
    rw [ht.2, hpy] at h
    exact h
  have hprimFy : primT w'.proj (flatCtx fs).files [] pry'.body = true := by
    rw [hpr'y]
    simp only [primT, hpB, Bool.or_true]
  have hfl0 : ∀ z, fl2 c.path z = flatName a z := fun z => by rw [hpath]; rfl
  have hsU0 : (unchOf (c.states.map (fun d => flatName a d.name))).s1
      (okS (flatCtx fs)) [] = true :=
    unch_s1 _ _ (fun z hz => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
      obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
      rw [hfl0] at hd'
      simp [okS, hd'])
  have hsUx : (unchOf (c.states.map (fun d => flatName a d.name))).s1 (okF fs) [] = true :=
    s1_wideX (s1_wide hsU0)
  have hys : c.states.map (fun d => flatName a d.name) ≠ [] := fun h =>
    hne (List.map_eq_nil_iff.mp h)
  have hsP'y : pry'.body.s1 (okF fs) [] = true := by
    rw [hpr'y]
    simp only [Term.s1, hsUx, ht.1, Bool.and_self]
  -- the reference: `x` is one step formula around the reading of `y`
  have hnRy := namedT_inv w.proj c y pry hfy hky hprimRy
  have hnRx' : ∀ i, 0 < i → namedT w.proj (i + 1) c.files [] (.ref [] x false) = true := by
    intro i hi
    have h1 : primT w.proj c.files [] (.ref [] y false) = false := by simp [primT, hly]
    simp [namedT, hlx, hkx, tmplAt, hbx, h1, hnRy i hi]
  have hnRx : namedT w.proj deepFuel c.files (keys ([] : Scope)) (.ref [] x false) = true :=
    hnRx' 99999 (by omega)
  have hstepR : isStep w.proj c.files prx.body = true := by
    rw [hbx]
    simp only [isStep, hnRy deepFuel (by unfold deepFuel; omega), Bool.or_true]
  have hoR : formulaT w.proj c.files prx.body = false := by
    rw [hbx]
    have hown : ownerT w.proj deepFuel c.files [] (.ref [] y false) = false := by
      rw [show deepFuel = 99999 + 1 from rfl, ownerT_own _ _ _ _ hly hky,
        ownerT_g2 w.proj c.files _ (static2_copy hc) 99999 pry.body [] hsy]
    simp only [formulaT, hown, Bool.and_false]
  -- the flat module: `a__x` is `unchanged || a__y`
  have hlFy : lookupStatic w'.proj (flatCtx fs).files [] (flatName a y) = .prop pry' :=
    (lookup_own _ _ _).trans hf'y
  have hnFy := namedT_inv w'.proj (flatCtx fs) (flatName a y) pry' hf'y hk'y hprimFy
  have g1 := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ [] hsUx
  rw [unch_stepC _ _ _ hys] at g1
  have hprimFx : primT w'.proj (flatCtx fs).files [] prx'.body = true := by
    rw [hpr'x]
    simp only [primT, g1, Bool.true_or]
  have hstepF : isStep w'.proj (flatCtx fs).files prx'.body = true := by
    simp only [isStep, hprimFx, Bool.true_or]
  have hoF : formulaT w'.proj (flatCtx fs).files prx'.body = false := by
    rw [hpr'x]
    have hownU := ownerT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) 99999 _ [] hsUx
    have hownY : ownerT w'.proj 99999 (flatCtx fs).files [] (.ref [] (flatName a y) false) =
        false := by
      rw [show (99999 : Nat) = 99998 + 1 from rfl, ownerT_own _ _ _ _ hlFy hk'y,
        ownerT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) 99998 pry'.body [] hsP'y]
    have e : ownerT w'.proj deepFuel (flatCtx fs).files []
        (.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
          (.ref [] (flatName a y) false)) =
        (ownerT w'.proj 99999 (flatCtx fs).files []
          (unchOf (c.states.map (fun d => flatName a d.name))) ||
         ownerT w'.proj 99999 (flatCtx fs).files [] (.ref [] (flatName a y) false)) := rfl
    simp only [formulaT, e, hownU, hownY, Bool.or_self, Bool.and_false]
  have hnamed : namedT w'.proj deepFuel (flatCtx fs).files []
      (.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        (.ref [] (flatName a y) false)) = true := by
    rw [show deepFuel = 99999 + 1 from rfl, namedT_bin, hnFy 99999 (by omega), Bool.or_true]
  have hp0 : c.path ≠ [] := by rw [hpath]; simp
  -- the framed declarations agree
  have hSIC : ∀ k i, Agree ((declared w (k + 1 + 1 + 1) c prx).rd .framed s t)
      ((declared w' (i + 1 + 1 + 1 + 1) (flatCtx fs) prx').rd .framed s t) := by
    intro k i
    rw [declared_step w (k + 1 + 1) c prx hstepR hoR,
      declared_step w' (i + 1 + 1 + 1) (flatCtx fs) prx' hstepF hoF, hbx, hpr'x,
      reading_inv w k c y pry hfy hky hprimRy,
      reading_orN w' (i + 1 + 1) (flatCtx fs) [] _ _ hnamed,
      reading_inv w' i (flatCtx fs) (flatName a y) pry' hf'y hk'y hprimFy]
    simp only [RF.rd]
    rcases frame_copy w c s hp0 hc.nomaps hi hss (k + 1 + 1) with h1 | ⟨e, he, h1⟩
    · rcases frame_copy w c t hp0 hc.nomaps hi hst (k + 1 + 1) with h2 | ⟨e, he, h2⟩
      · rw [h1, h2]
        simp only [frame_flat]
        show Agree (readStep .framed (fv w c s) (fv w c t) _)
          (readStep .framed s.toList t.toList _)
        by_cases hts : t.toList = s.toList
        · have hfv : fv w c t = fv w c s := by rw [Array.toList_inj.mp hts]
          rw [readStep_unchanged _ _ _ hfv, readStep_unchanged _ _ _ hts]
          exact Agree.rfl
        · have hflat : ∀ z, z ∈ c.states.map (fun d => flatName a d.name) →
              FlatSlot w' fs s t z := fun z hz => by
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
            obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
            obtain ⟨i0, hi1, hi2⟩ := hss d hd
            obtain ⟨j0, hj1, hj2⟩ := hst d hd
            have hij : j0 = i0 := by
              rw [hi1] at hj1
              exact (Option.some.inj hj1).symm
            subst hij
            have hsl := hc.slot d.name (hstates d hd)
            rw [hfl0] at hd' hsl
            exact ⟨d', j0, hd', hsl.trans hi1, hi2, hj2,
              (by obtain ⟨d0, hd0⟩ := okS_state (hstates d hd)
                  rw [hdk d0 hd0]
                  exact hc.nobool hp0 _ _ hd0)⟩
          have hall : (c.states.map (fun d => flatName a d.name)).all
              (fun z => slotGet w'.lay ([], z) t == slotGet w'.lay ([], z) s) =
              decide (fv w c t = fv w c s) := by
            have hg : ∀ (u : St) (d : StateDecl), d ∈ c.states →
                slotGet w'.lay ([], flatName a d.name) u = slotGet w.lay (c.path, d.name) u :=
              fun u d hd => by
                have hsl := hc.slot d.name (hstates d hd)
                rw [hfl0] at hsl
                simp only [slotGet, hsl]
            rw [List.all_map]
            have e1 : c.states.all
                ((fun z => slotGet w'.lay ([], z) t == slotGet w'.lay ([], z) s) ∘
                fun d => flatName a d.name) =
                c.states.all (fun d => slotGet w.lay (c.path, d.name) t ==
                  slotGet w.lay (c.path, d.name) s) :=
              all_congr_mem _ _ _ (fun d hd => by
                simp only [Function.comp, hg t d hd, hg s d hd])
            rw [e1, all_eq_map]
            rfl
          have hU := unch_rd w' fs s t hts _ hys hflat (i + 1 + 1)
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
                (step_invariant_copyA hA a hpath hi hne hstates pry pry' hby hsy hpy hpr'y s t
                  hss hst (k + 1) (i + 1))
            · rw [readStep_changed_err .framed hts (e := e) (by rw [hU]; rfl)]
              exact AgreeR.deepR he _
      · rw [h1, h2]
        exact AgreeR.deepL he _
    · rw [h1]
      exact AgreeR.deepL he _
  refine ⟨fun n n' hn hn' => ?_, fun n n' hn hn' => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, n' = i + 1 + 1 + 1 + 1 + 1 := ⟨n' - 5, by omega⟩
    rw [reading_name w (k + 1 + 1) c x prx hfx hnRx,
      reading_inv w' (i + 1 + 1 + 1) (flatCtx fs) (flatName a x) prx' hf'x hk'x hprimFx]
    exact hSIC k i
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, n' = i + 1 + 1 + 1 + 1 + 1 + 1 := ⟨n' - 6, by omega⟩
    have hsN : (Term.un .not (unchOf (c.states.map (fun d => flatName a d.name)))).s1
        (okF fs) [] = true := by
      simp only [Term.s1]
      exact hsUx
    have g3 := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ [] hsN
    have g4 := namedT_g2 w'.proj (flatCtx fs).files (okF fs)
      (static2_own w'.proj (flatCtx fs)) deepFuel _ [] hsN
    rw [show (Term.un Op1.not (unchOf (c.states.map (fun d => flatName a d.name)))).stepC
        (flatCtx fs) [] = true from unch_stepC _ _ _ hys] at g3
    have hnamedF : namedT w'.proj deepFuel (flatCtx fs).files []
        (.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
          (.ref [] (flatName a x) false)) = true := by
      rw [show deepFuel = 99998 + 1 + 1 from rfl, namedT_bin,
        namedT_inv w'.proj (flatCtx fs) (flatName a x) prx' hf'x hk'x hprimFx (99998 + 1)
          (by omega), Bool.or_true]
    rw [reading_name w (k + 1 + 1) c x prx hfx hnRx,
      reading_andN w' (i + 1 + 1 + 1 + 1 + 1) (flatCtx fs) [] _ _ hnamedF,
      reading_not w' (i + 1 + 1 + 1 + 1) (flatCtx fs) [] _ g3 g4,
      reading_inv w' (i + 1 + 1 + 1) (flatCtx fs) (flatName a x) prx' hf'x hk'x hprimFx]
    have hU := unch_copy_rd hc a hpath hne hstates ([] : Scope) (fun d _ => by simp [keys]) s t
      hss hst (i + 1 + 1 + 1 + 1)
    by_cases hfv : fv w c t = fv w c s
    · rw [decide_eq_true hfv] at hU
      rcases hU with hU | ⟨e, he, hU⟩
      · rw [rd_and_not_true _ _ .angle s t hU, declared_step w (k + 1 + 1) c prx hstepR hoR]
        exact DeepOr.agree (atom_copy_same_angle w c s t hp0 hc.nomaps hi hss hst hfv _ _)
          (Or.inl rfl)
      · rw [rd_and_not_err _ _ .angle s t e hU]
        exact AgreeR.deepR he _
    · rw [decide_eq_false hfv] at hU
      rcases hU with hU | ⟨e, he, hU⟩
      · rw [rd_and_not_false _ _ .angle s t hU]
        have e1 : (declared w (k + 1 + 1 + 1) c prx).rd .angle s t =
            (declared w (k + 1 + 1 + 1) c prx).rd .framed s t := by
          rw [declared_step w (k + 1 + 1) c prx hstepR hoR]
          refine atom_mode _ _ s t (fun fa fb ha hb' => ?_)
          rcases frame_copy w c s hp0 hc.nomaps hi hss (k + 1 + 1) with h1 | ⟨e, _, h1⟩
          · rcases frame_copy w c t hp0 hc.nomaps hi hst (k + 1 + 1) with h2 | ⟨e, _, h2⟩
            · rw [h1] at ha
              rw [h2] at hb'
              cases ha
              cases hb'
              exact hfv
            · rw [h2] at hb'
              cases hb'
          · rw [h1] at ha
            cases ha
        have e2 : (declared w' (i + 1 + 1 + 1 + 1) (flatCtx fs) prx').rd .angle s t =
            (declared w' (i + 1 + 1 + 1 + 1) (flatCtx fs) prx').rd .framed s t := by
          rw [declared_step w' (i + 1 + 1 + 1) (flatCtx fs) prx' hstepF hoF]
          refine atom_mode _ _ s t (fun fa fb ha hb' => ?_)
          rw [frame_flat] at ha hb'
          cases ha
          cases hb'
          exact fun hts => hfv (by rw [Array.toList_inj.mp hts])
        rw [e1, e2]
        exact hSIC k i
      · rw [rd_and_not_err _ _ .angle s t e hU]
        exact AgreeR.deepR he _

/-! ## The walk at the name of a step invariant -/

/-- The walk at a framed step invariant read by name: the name at a framed place,
`!unchanged && name` at an angle place (`sw.angle`; fault 9 without it). -/
theorem tw_name (W : TW) (k : Nat) (inside : List String) (ev neg : Bool) (x : String)
    (u : Term) (hfm : W.formulas.lookup x = none) (hnm : W.names.contains x = true)
    (hang : W.sw.angle = true) (hfr : W.frameOf x = some u) (hbnd : W.sw.binders = true) :
    tw W (k + 1) inside [] ev neg (.ref [] x false) =
      .ok (if ev != neg then .bin .and (.un .not u) (.ref [] x false) else .ref [] x false) := by
  have hnm' : x ∈ W.names := by simpa using hnm
  cases ev <;> cases neg <;> simp [tw, hfm, hnm', hang, hfr, TW.frameAt, hbnd] <;> rfl

/-- WHAT THE PROOF NEEDS OF THE WALK FOR THE NAMES OF STEP INVARIANTS (the walk of the checker
on the template of a plain instance has each part, `names_copy`): a read by name at an angle
place gets the angle reading (`angle`; fault 9 without it); the name is a framed step
invariant of the walk and no formula of the owner; its frame is `unchanged` of the copy; the
rename gives it the flat name; and the flat module declares under that name the invariant
`unchanged || P'`. -/
structure NameS (W : TW) (fs : List File) (c : Ctx) (π : Pass) (a : String) : Prop where
  angle : W.sw.angle = true
  names : ∀ x, (invS c π.oki x || invS2 c π.oki x) = true → W.names.contains x = true
  forms : ∀ x, W.formulas.lookup x = none
  frame : ∀ x, W.frameOf x = W.unch
  ren : ∀ x, (invS c π.oki x || invS2 c π.oki x) = true →
    π.r.ref [] x false = .ref [] (flatName a x) false
  flat : ∀ x pr, c.find x = .prop pr → pr.kind = .invariant →
    (invS c π.oki x || invS2 c π.oki x) = true →
    (∀ z, z ∈ pr.body.binders → π.B z) ∧
    ∃ pr', (flatCtx fs).find (flatName a x) = .prop pr' ∧ pr'.kind = .invariant ∧
      pr'.body = .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        ((pr.body.bp π.β []).fl π.r [])

/-- The readings of a formula and of its walked term agree, from the depth of each plus 2 on. -/
abbrev RdN (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (tm : Term) (ev neg : Bool)
    (T : Term) : Prop :=
  ∀ s t, SlotsOk w c s → SlotsOk w c t → ∀ n n', tm.depth + 4 ≤ n → T.depth + 5 ≤ n' →
    Agree ((reading w n c [] tm).rd (modeOf ev neg) s t)
      ((reading w' n' (flatCtx fs) [] (T.fl π.r [])).rd (modeOf ev neg) s t)

/-- A formula and its walked term read a step invariant by name, at each depth above their
own. -/
abbrev NamedN (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (tm T : Term) : Prop :=
  (∀ j, tm.depth + 1 < j → namedT w.proj j c.files [] tm = true) ∧
  (∀ j, T.depth < j → namedT w'.proj j (flatCtx fs).files [] (T.fl π.r []) = true)

/-- A formula with two operands reads a step invariant by name when one operand does. -/
theorem named_bin {w w' : World} {fs : List File} {c : Ctx} {π : Pass} (op : Op2)
    (a b Ta Tb : Term) (h : NamedN w w' fs c π a Ta ∨ NamedN w w' fs c π b Tb) :
    NamedN w w' fs c π (.bin op a b) (.bin op Ta Tb) := by
  constructor
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op a b).depth = max a.depth b.depth + 1 := rfl
    rw [namedT_bin]
    rcases h with h | h
    · rw [h.1 i (by omega), Bool.true_or]
    · rw [h.1 i (by omega), Bool.or_true]
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.bin op Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
    show namedT w'.proj (i + 1) (flatCtx fs).files []
      (.bin op (Ta.fl π.r []) (Tb.fl π.r [])) = true
    rw [namedT_bin]
    rcases h with h | h
    · rw [h.2 i (by omega), Bool.true_or]
    · rw [h.2 i (by omega), Bool.or_true]

/-- A negation reads a step invariant by name when its operand does. -/
theorem named_not {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (a Ta : Term) (h : NamedN w w' fs c π a Ta) :
    NamedN w w' fs c π (.un .not a) (.un .not Ta) := by
  constructor
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not a).depth = a.depth + 1 := rfl
    rw [namedT_un]
    exact h.1 i (by omega)
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : (Term.un Op1.not Ta).depth = Ta.depth + 1 := rfl
    show namedT w'.proj (i + 1) (flatCtx fs).files [] (.un .not (Ta.fl π.r [])) = true
    rw [namedT_un]
    exact h.2 i (by omega)

/-- A formula and its walked term have no read with no sign: the static refusal of the
reference is none in the copy, and none for the walked term after the rename in the flat
module. -/
abbrev SgN (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (tm T : Term) : Prop :=
  signErr w.proj c.files [] tm = none ∧
    signErr w'.proj (flatCtx fs).files [] (T.fl π.r []) = none

/-- A negation has no read with no sign when its operand has none. -/
theorem sgN_not {w w' : World} {fs : List File} {c : Ctx} {π : Pass} (a Ta : Term)
    (h : SgN w w' fs c π a Ta) : SgN w w' fs c π (.un .not a) (.un .not Ta) :=
  ⟨(signErr_not _ _ _ _).trans h.1,
    (signErr_not w'.proj (flatCtx fs).files [] (Ta.fl π.r [])).trans h.2⟩

/-- `&&`, `||` and `=>` have no read with no sign when their operands have none. -/
theorem sgN_bin {w w' : World} {fs : List File} {c : Ctx} {π : Pass} (op : Op2)
    (hop : op = .and ∨ op = .or ∨ op = .imp) (a b Ta Tb : Term)
    (ha : SgN w w' fs c π a Ta) (hb : SgN w w' fs c π b Tb) :
    SgN w w' fs c π (.bin op a b) (.bin op Ta Tb) :=
  ⟨signErr_conn _ _ _ op hop a b ha.1 hb.1,
    signErr_conn w'.proj (flatCtx fs).files [] op hop (Ta.fl π.r []) (Tb.fl π.r []) ha.2 hb.2⟩

/-! ## The theorem -/

/-- The readings of a formula and of its walked term do not end at the depth bound, from a
depth on: the depth of the formula, the bound `N` on the reads, the bound `M` on the bodies of
the step invariants, and for the walked term `unchanged`. -/
abbrev NdN (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (N M : Nat) (u tm T : Term) :
    Prop :=
  (∀ n, tm.depth + N + M + 2 ≤ n → (reading w (n + 1) c [] tm).nd) ∧
  (∀ n, T.depth + N + M + u.depth + 3 ≤ n →
    (reading w' (n + 1) (flatCtx fs) [] (T.fl π.r [])).nd)

/-- The depth twin of `tw_named`, with what it needs: the two contexts are safe with the bound
`N` on their reads, and the body of each invariant of the template is at most `M` deep. -/
abbrev NdP (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (N M : Nat) (u tm T : Term) :
    Prop :=
  SafeN w c (okX c π.oki) N → SafeN w' (flatCtx fs) (okF fs) N →
  (∀ x pr, c.find x = .prop pr → pr.kind = .invariant → pr.body.depth + 3 ≤ M) →
  M + u.depth + 2 < 100000 → NdN w w' fs c π N M u tm T

/-! ## The reading of both signs: `==`, `!=`, `<=>` with a read by name on a side -/

/-- The reading of a negation that reads a step. -/
theorem reading_notS (w : World) (n : Nat) (c : Ctx) (sc : Scope) (a : Term)
    (h1 : primT w.proj c.files (keys sc) a = true) :
    reading w (n + 1) c sc (.un .not a) = .not (reading w n c sc a) := by
  have h1' : primT w.proj c.files (keys sc) (.un .not a) = true := h1
  simp only [reading, h1', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- A Boolean literal is read in one state as its value, from the depth 1 on. -/
theorem reading_boolV (w : World) (n : Nat) (c : Ctx) (b : Bool) (m : Mode) (s t : St) :
    (reading w (n + 1) c [] (.bool b)).rd m s t = .ok b := by
  rw [reading_st w n c [] (.bool b) rfl rfl]
  rfl

/-- The negation of a Boolean literal is read in one state as the negated value, from the
depth 1 on. -/
theorem reading_notBoolV (w : World) (n : Nat) (c : Ctx) (b : Bool) (m : Mode) (s t : St) :
    (reading w (n + 1) c [] (.un .not (.bool b))).rd m s t = .ok (!b) := by
  rw [reading_st w n c [] _ rfl rfl]
  rfl

/-- The walk leaves a Boolean literal. -/
theorem tw_bool (W : TW) (k : Nat) (inside bs : List String) (ev neg b : Bool) :
    tw W (k + 1) inside bs ev neg (.bool b) = .ok (.bool b) := by
  simp only [tw]
  exact tw_other2 W bs ev neg (.bool b) rfl rfl

/-- THE WALKED TERM OF `==`, `<=>` (`d` false) AND `!=` (`d` true) with a read on a side
(`sides` of the walk): the two sides at the sign of the place (`l`, `r`) and at the other sign
(`ln`, `rn`). -/
def sidesT (d : Bool) (l r ln rn : Term) : Term :=
  if d then .bin .or (.bin .and l (.un .not rn)) (.bin .and (.un .not ln) r)
  else .bin .or (.bin .and l r) (.bin .and (.un .not ln) (.un .not rn))

/-- The depth of the walked term of both signs. -/
theorem sidesT_depth (d : Bool) (l r ln rn : Term) :
    (sidesT d l r ln rn).depth = max (max l.depth r.depth) (max ln.depth rn.depth + 1) + 2 := by
  cases d <;> simp only [sidesT, Term.depth, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The rename passes through the walked term of both signs. -/
theorem sidesT_fl (r : Ren) (d : Bool) (l rr ln rn : Term) :
    (sidesT d l rr ln rn).fl r [] =
      sidesT d (l.fl r []) (rr.fl r []) (ln.fl r []) (rn.fl r []) := by
  cases d <;> rfl

/-- THE WALK AT `==`, `!=`, `<=>` WITH A READ ON A SIDE: the reading of both signs (`sides`). -/
theorem tw_sides (W : TW) (k : Nat) (inside bs : List String) (ev neg : Bool) (op : Op2)
    (d : Bool) (hop : (op = .eq ∧ d = false) ∨ (op = .iff ∧ d = false) ∨ (op = .ne ∧ d = true))
    (a b l r ln rn : Term)
    (hfr : (firstRead W.reads bs a || firstRead W.reads bs b) = true)
    (hl : tw W k inside bs ev neg a = .ok l) (hr : tw W k inside bs ev neg b = .ok r)
    (hln : tw W k inside bs ev (!neg) a = .ok ln) (hrn : tw W k inside bs ev (!neg) b = .ok rn) :
    tw W (k + 1) inside bs ev neg (.bin op a b) = .ok (sidesT d l r ln rn) := by
  have hc : (!firstRead W.reads bs a && !firstRead W.reads bs b) = false := by
    cases h1 : firstRead W.reads bs a <;> cases h2 : firstRead W.reads bs b <;> simp_all
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [tw, hc, hl, hr, hln, hrn, sidesT, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The reading of `==`, `<=>`, `!=` with a side that reads an invariant by name is `RF.sides`. -/
theorem reading_sidesN (w : World) (n : Nat) (c : Ctx) (sc : Scope) (op : Op2) (d : Bool)
    (hop : (op = .eq ∧ d = false) ∨ (op = .iff ∧ d = false) ∨ (op = .ne ∧ d = true))
    (a b : Term) (h2 : namedT w.proj deepFuel c.files (keys sc) (.bin op a b) = true) :
    reading w (n + 1) c sc (.bin op a b) =
      RF.sides d (reading w n c sc a) (reading w n c sc b) := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reading_eqN w n c sc a b h2
  · exact reading_iffN w n c sc a b h2
  · exact reading_neN w n c sc a b h2

/-- The reading of the walked term of both signs, when one side reads an invariant by name at
the two signs. -/
theorem reading_sidesT (w : World) (n : Nat) (c : Ctx) (d : Bool) (l r ln rn : Term)
    (h : ((∀ j, 99998 ≤ j → namedT w.proj j c.files [] l = true) ∧
        (∀ j, 99997 ≤ j → namedT w.proj j c.files [] ln = true)) ∨
      ((∀ j, 99998 ≤ j → namedT w.proj j c.files [] r = true) ∧
        (∀ j, 99997 ≤ j → namedT w.proj j c.files [] rn = true))) :
    reading w (n + 2) c [] (sidesT d l r ln rn) =
      if d then
        .or (.and (reading w n c [] l) (reading w n c [] (.un .not rn)))
          (.and (reading w n c [] (.un .not ln)) (reading w n c [] r))
      else
        .or (.and (reading w n c [] l) (reading w n c [] r))
          (.and (reading w n c [] (.un .not ln)) (reading w n c [] (.un .not rn))) := by
  have hF : deepFuel = 99997 + 1 + 1 + 1 := rfl
  have hk : keys ([] : Scope) = [] := rfl
  cases d with
  | false =>
    simp only [sidesT, Bool.false_eq_true, ↓reduceIte]
    have h1 : namedT w.proj deepFuel c.files (keys ([] : Scope))
        (.bin .and l r) = true := by
      rw [hF, hk, namedT_bin]
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1 (99997 + 1 + 1) (by omega), Bool.true_or]
      · rw [h1 (99997 + 1 + 1) (by omega), Bool.or_true]
    have h2 : namedT w.proj deepFuel c.files (keys ([] : Scope))
        (.bin .and (.un .not ln) (.un .not rn)) = true := by
      rw [hF, hk, namedT_bin, namedT_un, namedT_un]
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2 (99997 + 1) (by omega), Bool.true_or]
      · rw [h2 (99997 + 1) (by omega), Bool.or_true]
    have h3 : namedT w.proj deepFuel c.files (keys ([] : Scope))
        (.bin .or (.bin .and l r) (.bin .and (.un .not ln) (.un .not rn))) = true := by
      rw [hF, hk, namedT_bin, namedT_bin]
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1 (99997 + 1) (by omega), Bool.true_or, Bool.true_or]
      · rw [h1 (99997 + 1) (by omega), Bool.or_true, Bool.true_or]
    rw [reading_orN w (n + 1) c [] _ _ h3, reading_andN w n c [] _ _ h1,
      reading_andN w n c [] _ _ h2]
  | true =>
    simp only [sidesT, ↓reduceIte]
    have h1 : namedT w.proj deepFuel c.files (keys ([] : Scope))
        (.bin .and l (.un .not rn)) = true := by
      rw [hF, hk, namedT_bin, namedT_un]
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [h1 (99997 + 1 + 1) (by omega), Bool.true_or]
      · rw [h1 (99997 + 1) (by omega), Bool.or_true]
    have h2 : namedT w.proj deepFuel c.files (keys ([] : Scope))
        (.bin .and (.un .not ln) r) = true := by
      rw [hF, hk, namedT_bin, namedT_un]
      rcases h with ⟨_, h2⟩ | ⟨h2, _⟩
      · rw [h2 (99997 + 1) (by omega), Bool.true_or]
      · rw [h2 (99997 + 1 + 1) (by omega), Bool.or_true]
    have h3 : namedT w.proj deepFuel c.files (keys ([] : Scope))
        (.bin .or (.bin .and l (.un .not rn)) (.bin .and (.un .not ln) r)) = true := by
      rw [hF, hk, namedT_bin, namedT_bin, namedT_un]
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [h1 (99997 + 1) (by omega), Bool.true_or, Bool.true_or]
      · rw [h1 99997 (by omega), Bool.or_true, Bool.true_or]
    rw [reading_orN w (n + 1) c [] _ _ h3, reading_andN w n c [] _ _ h1,
      reading_andN w n c [] _ _ h2]

/-- THE READING OF BOTH SIGNS AGREES when each side agrees at the sign of the place and its
negation agrees: `(A && B) || (!A && !B)` and `(A && !B) || (!A && B)`. -/
theorem sides_agree (d : Bool) (A B L R NL NR : RF) (m : Mode) (s t : St)
    (hA : Agree (A.rd m s t) (L.rd m s t)) (hB : Agree (B.rd m s t) (R.rd m s t))
    (hNA : Agree ((RF.not A).rd m s t) (NL.rd m s t))
    (hNB : Agree ((RF.not B).rd m s t) (NR.rd m s t)) :
    Agree ((RF.sides d A B).rd m s t)
      ((if d then RF.or (.and L NR) (.and NL R) else RF.or (.and L R) (.and NL NR)).rd m s t) := by
  simp only [RF.rd] at hNA hNB
  cases d with
  | false =>
    simp only [RF.sides, RF.rd, Bool.false_eq_true, ↓reduceIte]
    exact Agree.bind (Agree.bind hA (fun x => AgreeR.cond x hB Agree.rfl))
      (fun x => AgreeR.cond x Agree.rfl
        (Agree.bind hNA (fun y => AgreeR.cond y hNB Agree.rfl)))
  | true =>
    simp only [RF.sides, RF.rd, ↓reduceIte]
    exact Agree.bind (Agree.bind hA (fun x => AgreeR.cond x hNB Agree.rfl))
      (fun x => AgreeR.cond x Agree.rfl
        (Agree.bind hNA (fun y => AgreeR.cond y hB Agree.rfl)))

/-- The reading of both signs ends at no depth bound when the readings of its sides do not. -/
theorem sides_nd (d : Bool) (A B : RF) (ha : A.nd) (hb : B.nd) : (RF.sides d A B).nd := by
  cases d <;> simp only [RF.sides, RF.nd, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩

/-- The result of the walk for a formula of `Term.s2w` (`tw_named`), as one proposition: the
walked term, its depth (at most three times the depth of the formula with `unchanged` and 2:
the reading of both signs makes the walked term up to three times deeper), the readings, the
depth twin, the formula is a term of the wider stage or reads a step invariant by name, no read
with no sign. -/
abbrev TwRes (w w' : World) (fs : List File) (c : Ctx) (π : Pass) (W : TW) (N M k : Nat)
    (inside : List String) (tm : Term) (ev neg : Bool) : Prop :=
  ∃ T, tw W k inside [] ev neg (tm.bp π.β []) = .ok T ∧
    T.depth ≤ 3 * tm.depth + (unchOf (c.states.map (·.name))).depth + 2 ∧
    RdN w w' fs c π tm ev neg T ∧
    NdP w w' fs c π N M (unchOf (c.states.map (·.name))) tm T ∧
    ((tm.s1 (okX c π.oki) [] && tm.letHeadC c []) = true ∨ NamedN w w' fs c π tm T) ∧
    SgN w w' fs c π tm T

/-- THE NEGATED SIDE ON THE FLAT SIDE: the negation of the walked side is read as the negation
of its reading (the side reads a step or a name), or the side is a Boolean literal. -/
abbrev NegF (w' : World) (fs : List File) (π : Pass) (X Tn : Term) : Prop :=
  (∃ b, X = .bool b ∧ Tn = .bool b) ∨
    ∀ n', reading w' (n' + 1) (flatCtx fs) [] (.un .not (Tn.fl π.r [])) =
      .not (reading w' n' (flatCtx fs) [] (Tn.fl π.r []))

/-- The negation of a side agrees on the two sides: the reference negates the reading of the
side (`RF.not`, the other mode), the flat side reads the walked negation. -/
theorem negAgree {w w' : World} {fs : List File} {c : Ctx} {π : Pass} (X Tn : Term)
    (ev neg : Bool) (hF : NegF w' fs π X Tn) (hAn : RdN w w' fs c π X ev (!neg) Tn)
    (s t : St) (hss : SlotsOk w c s) (hst : SlotsOk w c t) (n n' : Nat)
    (hn : X.depth + 4 ≤ n) (hn' : Tn.depth + 6 ≤ n') :
    Agree ((RF.not (reading w n c [] X)).rd (modeOf ev neg) s t)
      ((reading w' n' (flatCtx fs) [] (.un .not (Tn.fl π.r []))).rd (modeOf ev neg) s t) := by
  obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
  rcases hF with ⟨b, rfl, rfl⟩ | hF
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 := reading_notBoolV w' n' (flatCtx fs) b (modeOf ev neg) s t
    have h2 := reading_boolV w n c b (swapMode (modeOf ev neg)) s t
    have hfl : (Term.bool b).fl π.r [] = .bool b := rfl
    rw [hfl, h1]
    simp only [RF.rd, h2]
    exact Agree.rfl
  · rw [hF n']
    simp only [RF.rd]
    have h := hAn s t hss hst n n' hn (by omega)
    rw [modeOf_not] at h
    exact Agree.bind h (fun _ => Agree.rfl)

/-- The depth twin of the negated side on the flat side. -/
theorem negNd {w' : World} {fs : List File} {π : Pass} {N : Nat} (X Tn : Term)
    (hF : NegF w' fs π X Tn) (hSF : SafeN w' (flatCtx fs) (okF fs) N) (K : Nat) (hK : N + 1 ≤ K)
    (hD : ∀ n, Tn.depth + K ≤ n → (reading w' (n + 1) (flatCtx fs) [] (Tn.fl π.r [])).nd)
    (n : Nat) (hn : Tn.depth + K + 1 ≤ n) :
    (reading w' (n + 1) (flatCtx fs) [] (.un .not (Tn.fl π.r []))).nd := by
  rcases hF with ⟨b, rfl, rfl⟩ | hF
  · exact reading_ndN hSF n (.un .not (.bool b)) [] (by simp only [Term.depth]; omega)
      (by simp only [Term.depth]; decide) rfl
  · rw [hF n]
    simp only [RF.nd]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact hD j (by omega)

/-- Two Boolean facts for the cases of `firstRead_s2w`. -/
theorem band_split (x1 y1 x2 y2 : Bool) (h : ((x1 && y1) && (x2 && y2)) = false) :
    (x1 && x2) = false ∨ (y1 && y2) = false := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> simp_all

/-- Two Boolean facts for the cases of `firstRead_s2w`. -/
theorem band_split2 (x1 y1 x2 y2 : Bool) (h : ((x1 && y1) && true) = false) :
    (x1 && x2) = false ∨ (y1 && y2) = false := by
  cases x1 <;> cases y1 <;> simp_all

/-- A formula of `Term.s2w` that is no term of the wider stage reads a name of the walk: the walk
opens `==`, `!=`, `<=>` over it (`first_read`). -/
theorem firstRead_s2w {c : Ctx} {π : Pass} (W : TW)
    (hnm : ∀ x, (invS c π.oki x || invS2 c π.oki x) = true → W.names.contains x = true) :
    ∀ tm : Term, tm.s2w c π.oki = true → (tm.s1 (okX c π.oki) [] && tm.letHeadC c []) = false →
      firstRead W.reads [] (tm.bp π.β []) = true := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro hw hB
    have hw' : (((Term.ref path x primed).s1 (okX c π.oki) [] &&
        (Term.ref path x primed).letHeadC c []) ||
        (path.isEmpty && !primed && (invS c π.oki x || invS2 c π.oki x))) = true := hw
    rw [hB, Bool.false_or] at hw'
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hw'
    obtain ⟨⟨rfl, rfl⟩, hi⟩ := hw'
    have hc : x ∈ W.names := by simpa using hnm x hi
    simp [Term.bp, firstRead, TW.reads, hc]
  | un op a ih =>
    intro hw hB
    have hB' : ¬ (((Term.un op a).s1 (okX c π.oki) [] && (Term.un op a).letHeadC c []) = true) := by
      rw [hB]; exact Bool.false_ne_true
    cases op with
    | neg => exact absurd hw hB'
    | not =>
      have hw' : (((Term.un .not a).s1 (okX c π.oki) [] && (Term.un .not a).letHeadC c []) ||
          a.s2w c π.oki) = true := hw
      rw [hB, Bool.false_or] at hw'
      exact ih hw' hB
  | bin op a b iha ihb =>
    intro hw hB
    have hB' : ¬ (((Term.bin op a b).s1 (okX c π.oki) [] &&
        (Term.bin op a b).letHeadC c []) = true) := by
      rw [hB]; exact Bool.false_ne_true
    have key : a.s2w c π.oki = true → b.s2w c π.oki = true →
        ((a.s1 (okX c π.oki) [] && a.letHeadC c []) = false ∨
          (b.s1 (okX c π.oki) [] && b.letHeadC c []) = false) →
        firstRead W.reads [] ((Term.bin op a b).bp π.β []) = true := by
      intro ha hb h
      show (firstRead W.reads [] (a.bp π.β []) || firstRead W.reads [] (b.bp π.β [])) = true
      rcases h with h | h
      · rw [iha ha h, Bool.true_or]
      · rw [ihb hb h, Bool.or_true]
    have h4 : ((a.s1 (okX c π.oki) [] && b.s1 (okX c π.oki) []) &&
        (a.letHeadC c [] && b.letHeadC c [])) = false → _ :=
      band_split _ _ _ _
    have h2 : ((a.s1 (okX c π.oki) [] && b.s1 (okX c π.oki) []) && true) = false → _ :=
      band_split2 (a.s1 (okX c π.oki) []) (b.s1 (okX c π.oki) []) (a.letHeadC c [])
        (b.letHeadC c [])
    cases op with
    | and =>
      have hw' : (((Term.bin .and a b).s1 (okX c π.oki) [] && (Term.bin .and a b).letHeadC c []) ||
          (a.s2w c π.oki && b.s2w c π.oki)) = true := hw
      rw [hB, Bool.false_or, Bool.and_eq_true] at hw'
      exact key hw'.1 hw'.2 (h4 hB)
    | or =>
      have hw' : (((Term.bin .or a b).s1 (okX c π.oki) [] && (Term.bin .or a b).letHeadC c []) ||
          (a.s2w c π.oki && b.s2w c π.oki)) = true := hw
      rw [hB, Bool.false_or, Bool.and_eq_true] at hw'
      exact key hw'.1 hw'.2 (h4 hB)
    | imp =>
      have hw' : (((Term.bin .imp a b).s1 (okX c π.oki) [] && (Term.bin .imp a b).letHeadC c []) ||
          (a.s2w c π.oki && b.s2w c π.oki)) = true := hw
      rw [hB, Bool.false_or, Bool.and_eq_true] at hw'
      exact key hw'.1 hw'.2 (h4 hB)
    | eq =>
      have hw' : (((Term.bin .eq a b).s1 (okX c π.oki) [] && (Term.bin .eq a b).letHeadC c []) ||
          (a.s2w c π.oki && b.s2w c π.oki && a.sideC c π.oki && b.sideC c π.oki)) = true := hw
      rw [hB, Bool.false_or] at hw'
      simp only [Bool.and_eq_true] at hw'
      exact key hw'.1.1.1 hw'.1.1.2 (h2 hB)
    | ne =>
      have hw' : (((Term.bin .ne a b).s1 (okX c π.oki) [] && (Term.bin .ne a b).letHeadC c []) ||
          (a.s2w c π.oki && b.s2w c π.oki && a.sideC c π.oki && b.sideC c π.oki)) = true := hw
      rw [hB, Bool.false_or] at hw'
      simp only [Bool.and_eq_true] at hw'
      exact key hw'.1.1.1 hw'.1.1.2 (h2 hB)
    | iff =>
      have hw' : (((Term.bin .iff a b).s1 (okX c π.oki) [] && (Term.bin .iff a b).letHeadC c []) ||
          (a.s2w c π.oki && b.s2w c π.oki && a.sideC c π.oki && b.sideC c π.oki)) = true := hw
      rw [hB, Bool.false_or] at hw'
      simp only [Bool.and_eq_true] at hw'
      exact key hw'.1.1.1 hw'.1.1.2 (h2 hB)
    | _ => exact absurd hw hB'
  | _ =>
    intro hw hB
    exact Bool.noConfusion (hw.symm.trans hB)

/-- THE LEAF OF THE READING OF BOTH SIGNS (`==`, `<=>`, `!=` with a read by name on a side), for
`tw_named`: from the results of the walk for the two sides at the two signs, and the negated
sides on the flat side (`NegF`), the result for the comparison. The walk gives `(l && r) ||
(!ln && !rn)` (`!=`: `(l && !rn) || (!ln && r)`), the reference `RF.sides` over the readings of
the sides; each side agrees at the sign of the place, and its negation agrees at the other sign. -/
theorem tw_sidesN {w w' : World} {fs : List File} {c : Ctx} {π : Pass} (W : TW) (N M : Nat)
    (hr : ∀ path x primed, (π.r.ref path x primed).depth = 0)
    (op : Op2) (d : Bool)
    (hop : (op = .eq ∧ d = false) ∨ (op = .iff ∧ d = false) ∨ (op = .ne ∧ d = true))
    (a0 b0 : Term) (k : Nat) (inside : List String) (ev neg : Bool)
    (hfr : (firstRead W.reads [] (a0.bp π.β []) || firstRead W.reads [] (b0.bp π.β [])) = true)
    (hnb : (a0.s1 (okX c π.oki) [] && b0.s1 (okX c π.oki) []) = false)
    (hdd : 3 * (Term.bin op a0 b0).depth + (unchOf (c.states.map (·.name))).depth + 2 < 100000)
    (ha : TwRes w w' fs c π W N M k inside a0 ev neg)
    (han : TwRes w w' fs c π W N M k inside a0 ev (!neg))
    (hb : TwRes w w' fs c π W N M k inside b0 ev neg)
    (hbn : TwRes w w' fs c π W N M k inside b0 ev (!neg))
    (hfa : ∀ Tn, tw W k inside [] ev (!neg) (a0.bp π.β []) = .ok Tn → NegF w' fs π a0 Tn)
    (hfb : ∀ Tn, tw W k inside [] ev (!neg) (b0.bp π.β []) = .ok Tn → NegF w' fs π b0 Tn) :
    TwRes w w' fs c π W N M (k + 1) inside (.bin op a0 b0) ev neg := by
  have hF : deepFuel = 100000 := rfl
  obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ := ha
  obtain ⟨Tan, hTan, hdan, hAan, hDan, hnan, hgan⟩ := han
  obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb', hgb⟩ := hb
  obtain ⟨Tbn, hTbn, hdbn, hAbn, hDbn, hnbn, hgbn⟩ := hbn
  have hFa := hfa Tan hTan
  have hFb := hfb Tbn hTbn
  have e1 : (Term.bin op a0 b0).depth = max a0.depth b0.depth + 1 := rfl
  have hside : (NamedN w w' fs c π a0 Ta ∧ NamedN w w' fs c π a0 Tan) ∨
      (NamedN w w' fs c π b0 Tb ∧ NamedN w w' fs c π b0 Tbn) := by
    cases hs : a0.s1 (okX c π.oki) [] with
    | false =>
      have hx : ¬ ((a0.s1 (okX c π.oki) [] && a0.letHeadC c []) = true) := by
        rw [hs, Bool.false_and]; exact Bool.false_ne_true
      exact Or.inl ⟨hna.resolve_left hx, hnan.resolve_left hx⟩
    | true =>
      have hs2 : b0.s1 (okX c π.oki) [] = false := by
        rw [hs, Bool.true_and] at hnb; exact hnb
      have hx : ¬ ((b0.s1 (okX c π.oki) [] && b0.letHeadC c []) = true) := by
        rw [hs2, Bool.false_and]; exact Bool.false_ne_true
      exact Or.inr ⟨hnb'.resolve_left hx, hnbn.resolve_left hx⟩
  have hdT := sidesT_depth d Ta Tb Tan Tbn
  have hflT := sidesT_fl π.r d Ta Tb Tan Tbn
  have hdfl : ∀ X : Term, (X.fl π.r []).depth = X.depth := fun X => depth_fl π.r hr X []
  have hNN : NamedN w w' fs c π (.bin op a0 b0) (sidesT d Ta Tb Tan Tbn) := by
    constructor
    · intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [namedT_bin]
      rcases hside with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h.1 i (by omega), Bool.true_or]
      · rw [h.1 i (by omega), Bool.or_true]
    · intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 + 1 := ⟨j - 3, by omega⟩
      rw [hflT]
      cases d <;>
        simp only [sidesT, Bool.false_eq_true, ↓reduceIte, namedT_bin, namedT_un] <;>
        rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1.2 (i + 1) (by omega)]
        simp
      · rw [h1.2 (i + 1) (by omega)]
        simp
      · rw [h1.2 (i + 1) (by omega)]
        simp
      · rw [h2.2 i (by omega)]
        simp
  have hnR := hNN.1 deepFuel (by rw [hF]; omega)
  have hnamF : ((∀ j, 99998 ≤ j → namedT w'.proj j (flatCtx fs).files [] (Ta.fl π.r []) = true) ∧
        (∀ j, 99997 ≤ j → namedT w'.proj j (flatCtx fs).files [] (Tan.fl π.r []) = true)) ∨
      ((∀ j, 99998 ≤ j → namedT w'.proj j (flatCtx fs).files [] (Tb.fl π.r []) = true) ∧
        (∀ j, 99997 ≤ j → namedT w'.proj j (flatCtx fs).files [] (Tbn.fl π.r []) = true)) := by
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨fun j hj => h1.2 j (by omega), fun j hj => h2.2 j (by omega)⟩
    · exact Or.inr ⟨fun j hj => h1.2 j (by omega), fun j hj => h2.2 j (by omega)⟩
  refine ⟨sidesT d Ta Tb Tan Tbn, ?_, by rw [hdT, e1]; omega, ?_,
    fun hSR hSF hM hMb => ⟨fun n hn => ?_, fun n hn => ?_⟩, Or.inr hNN, ⟨?_, ?_⟩⟩
  · exact tw_sides W k inside [] ev neg op d hop _ _ Ta Tb Tan Tbn hfr hTa hTb hTan hTbn
  · intro s t hss hst n n' hn hn'
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ j, n' = j + 2 := ⟨n' - 2, by omega⟩
    rw [reading_sidesN w n c [] op d hop a0 b0 hnR, hflT,
      reading_sidesT w' n' (flatCtx fs) d _ _ _ _ hnamF]
    have hm := sides_agree d (reading w n c [] a0) (reading w n c [] b0) _ _ _ _ (modeOf ev neg) s t
      (hAa s t hss hst n n' (by omega) (by omega)) (hAb s t hss hst n n' (by omega) (by omega))
      (negAgree a0 Tan ev neg hFa hAan s t hss hst n n' (by omega) (by omega))
      (negAgree b0 Tbn ev neg hFb hAbn s t hss hst n n' (by omega) (by omega))
    cases d <;> exact hm
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [reading_sidesN w (n + 1) c [] op d hop a0 b0 hnR]
    exact sides_nd d _ _ ((hDa hSR hSF hM hMb).1 n (by omega))
      ((hDb hSR hSF hM hMb).1 n (by omega))
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
    show (reading w' (n + 1 + 2) (flatCtx fs) [] ((sidesT d Ta Tb Tan Tbn).fl π.r [])).nd
    rw [hflT, reading_sidesT w' (n + 1) (flatCtx fs) d _ _ _ _ hnamF]
    have hK : N + 1 ≤ N + M + (unchOf (c.states.map (·.name))).depth + 3 := by omega
    have nA := negNd a0 Tan hFa hSF _ hK (fun j hj => (hDan hSR hSF hM hMb).2 j (by omega)) n
      (by omega)
    have nB := negNd b0 Tbn hFb hSF _ hK (fun j hj => (hDbn hSR hSF hM hMb).2 j (by omega)) n
      (by omega)
    have lA := (hDa hSR hSF hM hMb).2 n (by omega)
    have lB := (hDb hSR hSF hM hMb).2 n (by omega)
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, RF.nd] <;>
      exact ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩
  · rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [signErr_sides _ _ _ _ a0 b0 (by simp) hnR, hga.1, hgb.1] <;> rfl
  · rw [hflT]
    have hl := hga.2
    have hr' := hgb.2
    have hln := (signErr_not _ _ _ _).trans hgan.2
    have hrn := (signErr_not _ _ _ _).trans hgbn.2
    cases d
    · exact signErr_conn _ _ _ .or (Or.inr (Or.inl rfl)) _ _
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hl hr')
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hln hrn)
    · exact signErr_conn _ _ _ .or (Or.inr (Or.inl rfl)) _ _
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hl hrn)
        (signErr_conn _ _ _ .and (Or.inl rfl) _ _ hln hr')

/-- THE READING OF A WALKED FORMULA THAT READS STEP INVARIANTS BY NAME (`tw_named`), for a
formula of `Term.s2w` of a plain copy: a term of the wider stage (`tw_reading`), the name of a
step invariant of the own template, and `!`, `&&`, `||`, `=>` over them. The walk of the
checker gives a term `T`, at most `unchanged` and two levels deeper; on each step the reading
of the reference at the place `(ev, neg)` agrees with the reading of `T` after the rename in
the flat module, from the depth of each formula plus 2 on (`RdN`); in two safe contexts the
two readings do not end at the depth bound (`NdN`, the depth twin); and the formula is a term
of the wider stage, or the two sides read a step invariant by name (`NamedN`). The bound on
the depth is needed: "reads a step invariant by name" (`namedT`) loses one level of its depth
bound at each operator. -/
theorem tw_named {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hA : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)]) (hi : c.insts = [])
    (hne : c.states ≠ []) (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true)
    (W : TW) (hW : WalkS1 W c π a) (hN : NameS W fs c π a) (N M : Nat)
    (hr : ∀ path x primed, (π.r.ref path x primed).depth = 0) :
    ∀ (tm : Term) (ev neg : Bool) (k : Nat) (inside : List String),
      (∀ z, z ∈ tm.binders → π.B z) → tm.s2w c π.oki = true → tm.depth < k →
      3 * tm.depth + (unchOf (c.states.map (·.name))).depth + 2 < 100000 →
      ∃ T, tw W k inside [] ev neg (tm.bp π.β []) = .ok T ∧
        T.depth ≤ 3 * tm.depth + (unchOf (c.states.map (·.name))).depth + 2 ∧
        RdN w w' fs c π tm ev neg T ∧
        NdP w w' fs c π N M (unchOf (c.states.map (·.name))) tm T ∧
        ((tm.s1 (okX c π.oki) [] && tm.letHeadC c []) = true ∨ NamedN w w' fs c π tm T) ∧
        SgN w w' fs c π tm T := by
  have hc := hA.base
  have hF : deepFuel = 100000 := rfl
  have hTF : termFuel = 100000 := rfl
  have hbase : ∀ (tm : Term) (ev neg : Bool) (k : Nat) (inside : List String),
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okX c π.oki) [] = true →
      tm.letHeadC c [] = true → tm.depth < k →
      3 * tm.depth + (unchOf (c.states.map (·.name))).depth + 2 < 100000 →
      ∃ T, tw W k inside [] ev neg (tm.bp π.β []) = .ok T ∧
        T.depth ≤ 3 * tm.depth + (unchOf (c.states.map (·.name))).depth + 2 ∧
        RdN w w' fs c π tm ev neg T ∧
        NdP w w' fs c π N M (unchOf (c.states.map (·.name))) tm T ∧
        ((tm.s1 (okX c π.oki) [] && tm.letHeadC c []) = true ∨ NamedN w w' fs c π tm T) ∧
        SgN w w' fs c π tm T := by
    intro tm ev neg k inside hb hs hl hd hdd
    obtain ⟨T, hT, ⟨hsT, _, hdT, hAg⟩, _⟩ := tw_reading hA a hpath hi hne hstates W hW tm
      ([] : Scope) ev neg k inside (fun z hz => by simp [keys] at hz) hb hs hd
    exact ⟨T, hT, by omega, fun s t hss hst n n' _ _ => hAg s t hss hst n n',
      fun hSR hSF _ _ =>
        ⟨fun n hn => reading_ndN hSR n tm [] (by omega) (by rw [hTF]; omega) hs,
          fun n hn => reading_ndN hSF n (T.fl π.r []) []
            (by rw [depth_fl π.r hr]; omega) (by rw [depth_fl π.r hr, hTF]; omega) hsT⟩,
      Or.inl (by simp [hs, hl]),
      signErr_s1 _ _ _ (static2_copy hc) tm [] hs,
      signErr_s1 _ _ _ (static2_own w'.proj (flatCtx fs)) (T.fl π.r []) [] hsT⟩
  have hfl0 : ∀ y, fl2 c.path y = flatName a y := fun y => by rw [hpath]; rfl
  have hUfl : (unchOf (c.states.map (·.name))).fl π.r [] =
      unchOf (c.states.map (fun d => flatName a d.name)) := by
    have h := unch_fl_g π.r (flatName a) [] (c.states.map (·.name))
      (fun y hy => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
        refine ⟨by simp, fun primed => ?_⟩
        exact (hc.renok.ren [] d.name primed (okW_of_own (hstates d hd))).trans
          (congrArg (fun y => Term.ref [] y primed) (hfl0 d.name)))
    rw [List.map_map] at h
    exact h
  have hdU' : (unchOf (c.states.map (fun d => flatName a d.name))).depth =
      (unchOf (c.states.map (·.name))).depth := by
    rw [← hUfl, depth_fl π.r hr]
  have hsU0 : (unchOf (c.states.map (fun d => flatName a d.name))).s1
      (okS (flatCtx fs)) [] = true :=
    unch_s1 _ _ (fun y hy => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
      obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (hstates d hd)
      rw [hfl0] at hd'
      simp [okS, hd'])
  have hsUx : (unchOf (c.states.map (fun d => flatName a d.name))).s1 (okF fs) [] = true :=
    s1_wideX (s1_wide hsU0)
  have hneg : ∀ (X : Term) (ev neg : Bool) (k : Nat) (inside : List String),
      (∀ z, z ∈ X.binders → π.B z) → X.sideC c π.oki = true → X.depth < k →
      3 * X.depth + (unchOf (c.states.map (·.name))).depth + 2 + 3 < 100000 →
      TwRes w w' fs c π W N M k inside X ev neg →
      ∀ Tn, tw W k inside [] ev neg (X.bp π.β []) = .ok Tn → NegF w' fs π X Tn := by
    intro X ev neg k inside hbX hcX hdX hddX hIH Tn hTn
    obtain ⟨T', hT', hdT', _, _, hn', _⟩ := hIH
    have hTT : T' = Tn := by
      rw [hT'] at hTn
      cases hTn
      rfl
    subst hTT
    have hnamed : (X.s1 (okX c π.oki) [] && X.letHeadC c []) = false → NegF w' fs π X T' := by
      intro hnb
      have hNX := hn'.resolve_left (by rw [hnb]; exact Bool.false_ne_true)
      refine Or.inr (fun n' => reading_notN w' n' (flatCtx fs) [] _ ?_)
      rw [show deepFuel = 99999 + 1 from rfl, namedT_un]
      exact hNX.2 99999 (by omega)
    by_cases hbl : X.isBoolLit = true
    · cases X with
      | bool b0 =>
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp only [Term.depth] at hdX; omega⟩
        have h := tw_bool W j inside [] ev neg b0
        have hb0 : (Term.bool b0).bp π.β [] = .bool b0 := rfl
        rw [hb0, h] at hT'
        cases hT'
        exact Or.inl ⟨b0, rfl, rfl⟩
      | _ => exact absurd hbl (by simp [Term.isBoolLit])
    · have hbl' : X.isBoolLit = false := by
        cases h : X.isBoolLit
        · rfl
        · exact absurd h hbl
      simp only [Term.sideC, hbl', Bool.false_or, Bool.or_eq_true] at hcX
      by_cases hbase : (X.s1 (okX c π.oki) [] && X.letHeadC c []) = true
      · rcases hcX with hcs | hcn
        · simp only [Bool.and_eq_true] at hbase
          obtain ⟨T'', hT'', hWk, _⟩ := tw_reading hA a hpath hi hne hstates W hW X [] ev neg k inside
            (fun z hz => by simp [keys] at hz) hbX hbase.1 hdX
          have hT2 : tw W k inside [] ev neg (X.bp π.β []) = .ok T'' := hT''
          have hT3 : T'' = T' := by
            rw [hT2] at hT'
            cases hT'
            rfl
          subst hT3
          have hs1 : (T''.fl π.r []).s1 (okF fs) [] = true := hWk.1
          have hst : (T''.fl π.r []).stepC (flatCtx fs) [] = X.stepC c [] := hWk.2.1
          have hp := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] hs1
          refine Or.inr (fun n' => reading_notS w' n' (flatCtx fs) [] _ ?_)
          show primT w'.proj (flatCtx fs).files [] (T''.fl π.r []) = true
          rw [hp, hst, hcs]
        · simp only [Bool.not_eq_true'] at hcn
          rw [hcn] at hbase
          exact absurd hbase Bool.false_ne_true
      · have hnb : (X.s1 (okX c π.oki) [] && X.letHeadC c []) = false := by
          cases h : (X.s1 (okX c π.oki) [] && X.letHeadC c [])
          · rfl
          · exact absurd h hbase
        exact hnamed hnb
  intro tm
  induction tm with
  | ref path x primed =>
    intro ev neg k inside hb hw hd hdd
    by_cases hB : ((Term.ref path x primed).s1 (okX c π.oki) [] &&
        (Term.ref path x primed).letHeadC c []) = true
    · simp only [Bool.and_eq_true] at hB
      exact hbase _ ev neg k inside hb hB.1 hB.2 hd hdd
    · have hw' : (((Term.ref path x primed).s1 (okX c π.oki) [] &&
          (Term.ref path x primed).letHeadC c []) ||
          (path.isEmpty && !primed && (invS c π.oki x || invS2 c π.oki x))) = true := hw
      have hw2 : (path.isEmpty && !primed && (invS c π.oki x || invS2 c π.oki x)) = true := by
        rcases (Bool.or_eq_true _ _).mp hw' with h | h
        · exact absurd h hB
        · exact h
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hw2
      obtain ⟨⟨hpth, hprm⟩, hinvN⟩ := hw2
      subst hpth
      subst hprm
      rcases (Bool.or_eq_true _ _).mp hinvN with hinv | hinv2
      · obtain ⟨pr, hf, hk, hs, hp⟩ := invS_parts hinv
        obtain ⟨hbb, pr', hf', hk', hpr'⟩ := hN.flat x pr hf hk hinvN
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hbp : (Term.ref [] x false).bp π.β [] = .ref [] x false := by
          simp [Term.bp]
        have hren := hN.ren x hinvN
        have hflR : (Term.ref [] x false).fl π.r [] = .ref [] (flatName a x) false := by
          simp [Term.fl, hren]
        have htw := tw_name W k inside ev neg x (unchOf (c.states.map (·.name))) (hN.forms x)
          (hN.names x hinvN) hN.angle ((hN.frame x).trans hW.unch) hW.binders
        have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
        have ht : ((pr.body.bp π.β []).fl π.r []).s1 (okF fs) [] = true ∧
            ((pr.body.bp π.β []).fl π.r []).stepC (flatCtx fs) [] = pr.body.stepC c [] :=
          tr_x hA pr.body [] hnil hbb hs
        have hprimR : primT w.proj c.files [] pr.body = true := by
          rw [primT_xp w.proj c _ (xpath_copy hc) pr.body [] hs, hp]
        have hprimF : primT w'.proj (flatCtx fs).files [] pr'.body = true := by
          have h := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] ht.1
          rw [ht.2, hp] at h
          rw [hpr']
          simp only [primT, h, Bool.or_true]
        have hnR := namedT_inv w.proj c x pr hf hk hprimR
        have hnF := namedT_inv w'.proj (flatCtx fs) (flatName a x) pr' hf' hk' hprimF
        have e0 : (Term.ref [] x false).depth = 0 := rfl
        have hdB' : ((pr.body.bp π.β []).fl π.r []).depth = pr.body.depth := by
          rw [depth_fl π.r hr, depth_bp]
        have hsP' : pr'.body.s1 (okF fs) [] = true := by
          rw [hpr']
          simp only [Term.s1, hsUx, ht.1, Bool.and_self]
        rw [hbp]
        cases hm : (ev != neg) with
        | false =>
          have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at htw
          refine ⟨.ref [] x false, htw, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩, rfl, by rw [hflR]; rfl⟩
          · omega
          · intro s t hss hst n n' hn hn'
            rw [hmode, hflR]
            exact (name_rd hA a hpath hi hne hstates x pr pr' hf hk hbb hs hp hf' hk' hpr' s t
              hss hst).1 n n' (by omega) (by omega)
          · intro hSR hSF hM hMb
            have hMx : pr.body.depth ≤ M := by have := hM x pr hf hk; omega
            have hdP' : pr'.body.depth ≤ (unchOf (c.states.map (·.name))).depth + M + 1 := by
              rw [hpr']
              simp only [Term.depth]
              omega
            have hndR : ∀ n, (Term.ref [] x false).depth + N + M + 2 ≤ n →
                (reading w (n + 1) c [] (.ref [] x false)).nd := by
              intro n hn
              obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
              rw [reading_inv w j c x pr hf hk hprimR]
              exact declared_ndN hSR pr j (by omega) (by rw [hTF]; omega) hs
            refine ⟨hndR, ?_⟩
            intro n hn
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
            rw [hflR, reading_inv w' j (flatCtx fs) (flatName a x) pr' hf' hk' hprimF]
            exact declared_ndN hSF pr' j (by omega) (by rw [hTF]; omega) hsP'
          · intro j hj
            exact hnR j (by omega)
          · intro j hj
            rw [hflR]
            exact hnF j (by omega)
        | true =>
          have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
          simp only [hm, ↓reduceIte] at htw
          have hflA : (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
              (.ref [] x false)).fl π.r [] =
              .bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
                (.ref [] (flatName a x) false) := by
            show Term.bin .and (.un .not ((unchOf (c.states.map (·.name))).fl π.r []))
              ((Term.ref [] x false).fl π.r []) = _
            rw [hUfl, hflR]
          have e1 : (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
              (.ref [] x false)).depth = (unchOf (c.states.map (·.name))).depth + 2 := by
            simp only [Term.depth]
            omega
          have eN : (Term.un Op1.not (unchOf (c.states.map (fun d => flatName a d.name)))).depth =
              (unchOf (c.states.map (·.name))).depth + 1 := by
            simp only [Term.depth, hdU']
          have hsN : (Term.un .not (unchOf (c.states.map (fun d => flatName a d.name)))).s1
              (okF fs) [] = true := by
            simp only [Term.s1]
            exact hsUx
          have hnmF : ∀ j, (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
              (.ref [] x false)).depth < j →
              namedT w'.proj j (flatCtx fs).files []
                (.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
                  (.ref [] (flatName a x) false)) = true := by
            intro j hj
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [namedT_bin, hnF i (by omega), Bool.or_true]
          refine ⟨_, htw, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩, rfl, by
            rw [hflA]
            exact signErr_conn _ _ _ .and (Or.inl rfl) _ _
              ((signErr_not _ _ _ _).trans (signErr_s1 _ _ _ (static2_own w'.proj (flatCtx fs)) _ [] hsUx)) rfl⟩
          · omega
          · intro s t hss hst n n' hn hn'
            rw [hmode, hflA]
            exact (name_rd hA a hpath hi hne hstates x pr pr' hf hk hbb hs hp hf' hk' hpr' s t
              hss hst).2 n n' (by omega) (by omega)
          · intro hSR hSF hM hMb
            have hMx : pr.body.depth ≤ M := by have := hM x pr hf hk; omega
            have hdP' : pr'.body.depth ≤ (unchOf (c.states.map (·.name))).depth + M + 1 := by
              rw [hpr']
              simp only [Term.depth]
              omega
            have hndR : ∀ n, (Term.ref [] x false).depth + N + M + 2 ≤ n →
                (reading w (n + 1) c [] (.ref [] x false)).nd := by
              intro n hn
              obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
              rw [reading_inv w j c x pr hf hk hprimR]
              exact declared_ndN hSR pr j (by omega) (by rw [hTF]; omega) hs
            refine ⟨hndR, ?_⟩
            intro n hn
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
            rw [hflA, reading_andN w' (j + 1 + 1) (flatCtx fs) [] _ _
              (hnmF deepFuel (by rw [hF]; omega))]
            simp only [RF.nd]
            refine ⟨reading_ndN hSF (j + 1) _ [] (by omega) (by rw [hTF]; omega) hsN, ?_⟩
            rw [reading_inv w' j (flatCtx fs) (flatName a x) pr' hf' hk' hprimF]
            exact declared_ndN hSF pr' j (by omega) (by rw [hTF]; omega) hsP'
          · intro j hj
            exact hnR j (by omega)
          · intro j hj
            rw [hflA]
            exact hnmF j hj
      · -- K2: the name of an invariant whose body is the name of an invariant of `invS`
        obtain ⟨prx, y, hf, hk, hbx, hy⟩ := invS2_parts hinv2
        obtain ⟨pry, hfy, hky, hsy, hpy⟩ := invS_parts hy
        have hyN : (invS c π.oki y || invS2 c π.oki y) = true := by rw [hy]; rfl
        obtain ⟨_, prx', hf'x, hk'x, hpr'x⟩ := hN.flat x prx hf hk hinvN
        obtain ⟨hbby, pry', hf'y, hk'y, hpr'y⟩ := hN.flat y pry hfy hky hyN
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hbp : (Term.ref [] x false).bp π.β [] = .ref [] x false := by
          simp [Term.bp]
        have hren := hN.ren x hinvN
        have hreny := hN.ren y hyN
        have hflR : (Term.ref [] x false).fl π.r [] = .ref [] (flatName a x) false := by
          simp [Term.fl, hren]
        have hpr'x2 : prx'.body = .bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
            (.ref [] (flatName a y) false) := by
          rw [hpr'x, hbx]
          simp [Term.bp, Term.fl, hreny]
        have htw := tw_name W k inside ev neg x (unchOf (c.states.map (·.name))) (hN.forms x)
          (hN.names x hinvN) hN.angle ((hN.frame x).trans hW.unch) hW.binders
        have hNR := name_rd2 hA a hpath hi hne hstates x y prx pry prx' pry' hf hk hbx hfy hky
          hbby hsy hpy hf'x hk'x hpr'x2 hf'y hk'y hpr'y
        have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
        have ht : ((pry.body.bp π.β []).fl π.r []).s1 (okF fs) [] = true ∧
            ((pry.body.bp π.β []).fl π.r []).stepC (flatCtx fs) [] = pry.body.stepC c [] :=
          tr_x hA pry.body [] hnil hbby hsy
        have hly : lookupStatic w.proj c.files [] y = .prop pry :=
          (lookup_own w.proj c.files y).trans hfy
        have hlx : lookupStatic w.proj c.files [] x = .prop prx :=
          (lookup_own w.proj c.files x).trans hf
        have hprimRy : primT w.proj c.files [] pry.body = true := by
          rw [primT_xp w.proj c _ (xpath_copy hc) pry.body [] hsy, hpy]
        have hprimFy : primT w'.proj (flatCtx fs).files [] pry'.body = true := by
          have h := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] ht.1
          rw [ht.2, hpy] at h
          rw [hpr'y]
          simp only [primT, h, Bool.or_true]
        have hys : c.states.map (fun d => flatName a d.name) ≠ [] := fun h =>
          hne (List.map_eq_nil_iff.mp h)
        have g1 := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] hsUx
        rw [unch_stepC _ _ _ hys] at g1
        have hprimFx : primT w'.proj (flatCtx fs).files [] prx'.body = true := by
          rw [hpr'x2]
          simp only [primT, g1, Bool.true_or]
        have hnRy := namedT_inv w.proj c y pry hfy hky hprimRy
        have hnRx : ∀ j, 1 < j → namedT w.proj j c.files [] (.ref [] x false) = true := by
          intro j hj
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have h1 : primT w.proj c.files [] (.ref [] y false) = false := by simp [primT, hly]
          simp [namedT, hlx, hk, tmplAt, hbx, h1, hnRy i (by omega)]
        have hnFx := namedT_inv w'.proj (flatCtx fs) (flatName a x) prx' hf'x hk'x hprimFx
        have hnFy := namedT_inv w'.proj (flatCtx fs) (flatName a y) pry' hf'y hk'y hprimFy
        have e0 : (Term.ref [] x false).depth = 0 := rfl
        have hdB' : ((pry.body.bp π.β []).fl π.r []).depth = pry.body.depth := by
          rw [depth_fl π.r hr, depth_bp]
        have hsP'y : pry'.body.s1 (okF fs) [] = true := by
          rw [hpr'y]
          simp only [Term.s1, hsUx, ht.1, Bool.and_self]
        -- the reference does not end at the depth bound from the depth N + M + 2 on
        have hstepR : isStep w.proj c.files prx.body = true := by
          rw [hbx]
          simp only [isStep, hnRy deepFuel (by rw [hF]; omega), Bool.or_true]
        have hoR : formulaT w.proj c.files prx.body = false := by
          rw [hbx]
          have hown : ownerT w.proj deepFuel c.files [] (.ref [] y false) = false := by
            rw [show deepFuel = 99999 + 1 from rfl, ownerT_own _ _ _ _ hly hky,
              ownerT_g2 w.proj c.files _ (static2_copy hc) 99999 pry.body [] hsy]
          simp only [formulaT, hown, Bool.and_false]
        have hstepF : isStep w'.proj (flatCtx fs).files prx'.body = true := by
          simp only [isStep, hprimFx, Bool.true_or]
        have hlFy : lookupStatic w'.proj (flatCtx fs).files [] (flatName a y) = .prop pry' :=
          (lookup_own _ _ _).trans hf'y
        have hoF : formulaT w'.proj (flatCtx fs).files prx'.body = false := by
          rw [hpr'x2]
          have hownU := ownerT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) 99999 _
            [] hsUx
          have hownY : ownerT w'.proj 99999 (flatCtx fs).files []
              (.ref [] (flatName a y) false) = false := by
            rw [show (99999 : Nat) = 99998 + 1 from rfl, ownerT_own _ _ _ _ hlFy hk'y,
              ownerT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) 99998 pry'.body []
                hsP'y]
          have e : ownerT w'.proj deepFuel (flatCtx fs).files []
              (.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
                (.ref [] (flatName a y) false)) =
              (ownerT w'.proj 99999 (flatCtx fs).files []
                (unchOf (c.states.map (fun d => flatName a d.name))) ||
               ownerT w'.proj 99999 (flatCtx fs).files [] (.ref [] (flatName a y) false)) := rfl
          simp only [formulaT, e, hownU, hownY, Bool.or_self, Bool.and_false]
        have hnamedOr : namedT w'.proj deepFuel (flatCtx fs).files []
            (.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
              (.ref [] (flatName a y) false)) = true := by
          rw [show deepFuel = 99999 + 1 from rfl, namedT_bin, hnFy 99999 (by omega), Bool.or_true]
        have hndR : ∀ (hSR : SafeN w c (okX c π.oki) N)
            (hM : ∀ x pr, c.find x = .prop pr → pr.kind = .invariant → pr.body.depth + 3 ≤ M)
            (hMb : M + (unchOf (c.states.map (·.name))).depth + 2 < 100000) (n : Nat),
            (Term.ref [] x false).depth + N + M + 2 ≤ n →
            (reading w (n + 1) c [] (.ref [] x false)).nd := by
          intro hSR hM hMb n hn
          have hMy := hM y pry hfy hky
          obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 := ⟨n - 3, by omega⟩
          rw [reading_name w (i + 1 + 1) c x prx hf (hnRx deepFuel (by rw [hF]; omega)),
            declared_step w (i + 1 + 1) c prx hstepR hoR]
          simp only [RF.nd]
          refine ⟨fun s => frame_nd w c hSR.nomaps hSR.noinst (i + 1 + 1) (by omega) s,
            fun s t => RF.rd_nd _ ?_ .framed s t⟩
          rw [hbx, reading_inv w i c y pry hfy hky hprimRy]
          exact declared_ndN hSR pry i (by omega) (by rw [hTF]; omega) hsy
        have hndF : ∀ (hSF : SafeN w' (flatCtx fs) (okF fs) N)
            (hM : ∀ x pr, c.find x = .prop pr → pr.kind = .invariant → pr.body.depth + 3 ≤ M)
            (hMb : M + (unchOf (c.states.map (·.name))).depth + 2 < 100000) (n : Nat),
            N + M + (unchOf (c.states.map (·.name))).depth + 3 ≤ n →
            (reading w' (n + 1) (flatCtx fs) [] (.ref [] (flatName a x) false)).nd := by
          intro hSF hM hMb n hn
          have hMy := hM y pry hfy hky
          obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 + 1 + 1 := ⟨n - 4, by omega⟩
          rw [reading_inv w' (i + 1 + 1 + 1) (flatCtx fs) (flatName a x) prx' hf'x hk'x hprimFx,
            declared_step w' (i + 1 + 1 + 1) (flatCtx fs) prx' hstepF hoF]
          simp only [RF.nd]
          refine ⟨fun s => frame_nd w' (flatCtx fs) hSF.nomaps hSF.noinst (i + 1 + 1 + 1)
            (by omega) s, fun s t => RF.rd_nd _ ?_ .framed s t⟩
          rw [hpr'x2, reading_orN w' (i + 1 + 1) (flatCtx fs) [] _ _ hnamedOr]
          simp only [RF.nd]
          refine ⟨reading_ndN hSF (i + 1) _ [] (by rw [hdU']; omega) (by rw [hdU', hTF]; omega)
            hsUx, ?_⟩
          rw [reading_inv w' i (flatCtx fs) (flatName a y) pry' hf'y hk'y hprimFy]
          have hdP : pry'.body.depth ≤ max (unchOf (c.states.map (·.name))).depth pry.body.depth + 1 := by
            rw [hpr'y]
            simp only [Term.depth, hdU', hdB']
            omega
          exact declared_ndN hSF pry' i (by omega) (by rw [hTF]; omega) hsP'y
        rw [hbp]
        cases hm : (ev != neg) with
        | false =>
          have hmode : modeOf ev neg = .framed := by simp [modeOf, hm]
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at htw
          refine ⟨.ref [] x false, htw, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩, rfl, by rw [hflR]; rfl⟩
          · omega
          · intro s t hss hst n n' hn hn'
            rw [hmode, hflR]
            exact (hNR s t hss hst).1 n n' (by omega) (by omega)
          · intro hSR hSF hM hMb
            refine ⟨hndR hSR hM hMb, fun n hn => ?_⟩
            rw [hflR]
            exact hndF hSF hM hMb n (by simp only [Term.depth] at hn; omega)
          · intro j hj
            exact hnRx j (by omega)
          · intro j hj
            rw [hflR]
            exact hnFx j (by omega)
        | true =>
          have hmode : modeOf ev neg = .angle := by simp [modeOf, hm]
          simp only [hm, ↓reduceIte] at htw
          have hflA : (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
              (.ref [] x false)).fl π.r [] =
              .bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
                (.ref [] (flatName a x) false) := by
            show Term.bin .and (.un .not ((unchOf (c.states.map (·.name))).fl π.r []))
              ((Term.ref [] x false).fl π.r []) = _
            rw [hUfl, hflR]
          have e1 : (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
              (.ref [] x false)).depth = (unchOf (c.states.map (·.name))).depth + 2 := by
            simp only [Term.depth]
            omega
          have hsN : (Term.un .not (unchOf (c.states.map (fun d => flatName a d.name)))).s1
              (okF fs) [] = true := by
            simp only [Term.s1]
            exact hsUx
          have hnmF : ∀ j, (Term.bin .and (.un .not (unchOf (c.states.map (·.name))))
              (.ref [] x false)).depth < j →
              namedT w'.proj j (flatCtx fs).files []
                (.bin .and (.un .not (unchOf (c.states.map (fun d => flatName a d.name))))
                  (.ref [] (flatName a x) false)) = true := by
            intro j hj
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [namedT_bin, hnFx i (by omega), Bool.or_true]
          refine ⟨_, htw, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩, rfl, by
            rw [hflA]
            exact signErr_conn _ _ _ .and (Or.inl rfl) _ _
              ((signErr_not _ _ _ _).trans (signErr_s1 _ _ _ (static2_own w'.proj (flatCtx fs))
                _ [] hsUx)) rfl⟩
          · omega
          · intro s t hss hst n n' hn hn'
            rw [hmode, hflA]
            exact (hNR s t hss hst).2 n n' (by omega) (by omega)
          · intro hSR hSF hM hMb
            refine ⟨hndR hSR hM hMb, ?_⟩
            intro n hn
            obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
            rw [hflA, reading_andN w' (j + 1 + 1) (flatCtx fs) [] _ _
              (hnmF deepFuel (by rw [hF]; omega))]
            simp only [RF.nd]
            exact ⟨reading_ndN hSF (j + 1) _ [] (by simp only [Term.depth]; rw [hdU']; omega)
              (by simp only [Term.depth]; rw [hdU', hTF]; omega) hsN,
              hndF hSF hM hMb (j + 1) (by omega)⟩
          · intro j hj
            exact hnRx j (by omega)
          · intro j hj
            rw [hflA]
            exact hnmF j hj
  | un op a0 ih =>
    intro ev neg k inside hb hw hd hdd
    cases op with
    | neg =>
      have hw' : ((Term.un .neg a0).s1 (okX c π.oki) [] &&
          (Term.un .neg a0).letHeadC c []) = true := hw
      simp only [Bool.and_eq_true] at hw'
      exact hbase _ ev neg k inside hb hw'.1 hw'.2 hd hdd
    | not =>
      by_cases hB : ((Term.un .not a0).s1 (okX c π.oki) [] &&
          (Term.un .not a0).letHeadC c []) = true
      · simp only [Bool.and_eq_true] at hB
        exact hbase _ ev neg k inside hb hB.1 hB.2 hd hdd
      · have hw' : (((Term.un .not a0).s1 (okX c π.oki) [] &&
            (Term.un .not a0).letHeadC c []) || a0.s2w c π.oki) = true := hw
        have hwa : a0.s2w c π.oki = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e1 : (Term.un Op1.not a0).depth = a0.depth + 1 := rfl
        have hba : ∀ z, z ∈ a0.binders → π.B z :=
          fun z hz => hb z (by simpa [Term.binders] using hz)
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          ih ev (!neg) k inside hba hwa (by omega) (by omega)
        have e2 : (Term.un Op1.not Ta).depth = Ta.depth + 1 := rfl
        have hNa : NamedN w w' fs c π a0 Ta := by
          rcases hna with h | h
          · exact absurd h hB
          · exact h
        have hNN := named_not a0 Ta hNa
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2 deepFuel (by rw [hF]; omega)
        refine ⟨.un .not Ta, ?_, ?_, ?_, fun hSR hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgN_not a0 Ta hga⟩
        · simp only [Term.bp, tw, hTa]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.un .not a0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) [] (.un .not (Ta.fl π.r []))).rd
              (modeOf ev neg) s t)
          rw [reading_notN w n c [] a0 hnR, reading_notN w' n' (flatCtx fs) [] _ hnF]
          simp only [RF.rd]
          have h := hAa s t hss hst n n' (by omega) (by omega)
          rw [modeOf_not] at h
          exact Agree.bind h (fun _ => Agree.rfl)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_notN w (n + 1) c [] a0 hnR]
          simp only [RF.nd]
          exact (hDa hSR hSF hM hMb).1 n (by omega)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          show (reading w' (n + 1 + 1) (flatCtx fs) [] (.un .not (Ta.fl π.r []))).nd
          rw [reading_notN w' (n + 1) (flatCtx fs) [] _ hnF]
          simp only [RF.nd]
          exact (hDa hSR hSF hM hMb).2 n (by omega)
  | bin op a0 b0 iha ihb =>
    intro ev neg k inside hb hw hd hdd
    have hba : ∀ z, z ∈ a0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have hbb : ∀ z, z ∈ b0.binders → π.B z :=
      fun z hz => hb z (by simp [Term.binders, hz])
    have e1 : (Term.bin op a0 b0).depth = max a0.depth b0.depth + 1 := rfl
    by_cases hB : ((Term.bin op a0 b0).s1 (okX c π.oki) [] &&
        (Term.bin op a0 b0).letHeadC c []) = true
    · simp only [Bool.and_eq_true] at hB
      exact hbase _ ev neg k inside hb hB.1 hB.2 hd hdd
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hsd : ∀ d : Bool,
          ((op = .eq ∧ d = false) ∨ (op = .iff ∧ d = false) ∨ (op = .ne ∧ d = true)) →
          (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki && b0.sideC c π.oki) = true →
          (a0.s1 (okX c π.oki) [] && b0.s1 (okX c π.oki) []) = false →
          TwRes w w' fs c π W N M (k + 1) inside (.bin op a0 b0) ev neg := by
        intro d hop hw2 hnb
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨⟨⟨hwa, hwb⟩, hca⟩, hcb⟩ := hw2
        have hfr : (firstRead W.reads [] (a0.bp π.β []) ||
            firstRead W.reads [] (b0.bp π.β [])) = true := by
          cases hs : a0.s1 (okX c π.oki) [] with
          | false =>
            rw [firstRead_s2w W hN.names a0 hwa (by rw [hs, Bool.false_and]), Bool.true_or]
          | true =>
            rw [hs, Bool.true_and] at hnb
            rw [firstRead_s2w W hN.names b0 hwb (by rw [hnb, Bool.false_and]), Bool.or_true]
        exact tw_sidesN W N M hr op d hop a0 b0 k inside ev neg hfr hnb hdd
          (iha ev neg k inside hba hwa (by omega) (by omega))
          (iha ev (!neg) k inside hba hwa (by omega) (by omega))
          (ihb ev neg k inside hbb hwb (by omega) (by omega))
          (ihb ev (!neg) k inside hbb hwb (by omega) (by omega))
          (hneg a0 ev (!neg) k inside hba hca (by omega) (by omega)
            (iha ev (!neg) k inside hba hwa (by omega) (by omega)))
          (hneg b0 ev (!neg) k inside hbb hcb (by omega) (by omega)
            (ihb ev (!neg) k inside hbb hwb (by omega) (by omega)))
      have hnb3 : ((Term.bin op a0 b0).s1 (okX c π.oki) [] = true → False) →
          (a0.s1 (okX c π.oki) [] && b0.s1 (okX c π.oki) []) = false := by
        intro h
        cases h2 : (a0.s1 (okX c π.oki) [] && b0.s1 (okX c π.oki) [])
        · rfl
        · exact absurd h2 h
      cases op with
      | eq =>
        have hw' : (((Term.bin .eq a0 b0).s1 (okX c π.oki) [] &&
            (Term.bin .eq a0 b0).letHeadC c []) ||
            (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki && b0.sideC c π.oki)) = true := hw
        have hw2 : (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki &&
            b0.sideC c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        exact hsd false (Or.inl ⟨rfl, rfl⟩) hw2 (hnb3 (fun h => hB (by
          show ((Term.bin .eq a0 b0).s1 (okX c π.oki) [] && true) = true
          rw [h]; rfl)))
      | iff =>
        have hw' : (((Term.bin .iff a0 b0).s1 (okX c π.oki) [] &&
            (Term.bin .iff a0 b0).letHeadC c []) ||
            (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki && b0.sideC c π.oki)) = true := hw
        have hw2 : (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki &&
            b0.sideC c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        exact hsd false (Or.inr (Or.inl ⟨rfl, rfl⟩)) hw2 (hnb3 (fun h => hB (by
          show ((Term.bin .iff a0 b0).s1 (okX c π.oki) [] && true) = true
          rw [h]; rfl)))
      | ne =>
        have hw' : (((Term.bin .ne a0 b0).s1 (okX c π.oki) [] &&
            (Term.bin .ne a0 b0).letHeadC c []) ||
            (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki && b0.sideC c π.oki)) = true := hw
        have hw2 : (a0.s2w c π.oki && b0.s2w c π.oki && a0.sideC c π.oki &&
            b0.sideC c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        exact hsd true (Or.inr (Or.inr ⟨rfl, rfl⟩)) hw2 (hnb3 (fun h => hB (by
          show ((Term.bin .ne a0 b0).s1 (okX c π.oki) [] && true) = true
          rw [h]; rfl)))
      | and =>
        have hw' : (((Term.bin .and a0 b0).s1 (okX c π.oki) [] &&
            (Term.bin .and a0 b0).letHeadC c []) ||
            (a0.s2w c π.oki && b0.s2w c π.oki)) = true := hw
        have hw2 : (a0.s2w c π.oki && b0.s2w c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          iha ev neg k inside hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb⟩ :=
          ihb ev neg k inside hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.and Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedN w w' fs c π (.bin .and a0 b0) (.bin .and Ta Tb) := by
          refine named_bin .and a0 b0 Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Bool.and_eq_true] at h1 h2
              simp only [Term.s1, Term.letHeadC, h1.1, h1.2, h2.1, h2.2, Bool.and_self]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .and Ta Tb, ?_, ?_, ?_, fun hSR hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgN_bin .and (Or.inl rfl) a0 b0 Ta Tb hga hgb⟩
        · simp only [Term.bp, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .and a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) []
              (.bin .and (Ta.fl π.r []) (Tb.fl π.r []))).rd (modeOf ev neg) s t)
          rw [reading_andN w n c [] a0 b0 hnR, reading_andN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          exact Agree.bind (hAa s t hss hst n n' (by omega) (by omega))
            (fun x => AgreeR.cond x (hAb s t hss hst n n' (by omega) (by omega)) Agree.rfl)
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_andN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSF hM hMb).1 n (by omega),
            (hDb hSR hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          show (reading w' (n + 1 + 1) (flatCtx fs) []
            (.bin .and (Ta.fl π.r []) (Tb.fl π.r []))).nd
          rw [reading_andN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSF hM hMb).2 n (by omega),
            (hDb hSR hSF hM hMb).2 n (by omega)⟩
      | or =>
        have hw' : (((Term.bin .or a0 b0).s1 (okX c π.oki) [] &&
            (Term.bin .or a0 b0).letHeadC c []) ||
            (a0.s2w c π.oki && b0.s2w c π.oki)) = true := hw
        have hw2 : (a0.s2w c π.oki && b0.s2w c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          iha ev neg k inside hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb⟩ :=
          ihb ev neg k inside hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.or Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedN w w' fs c π (.bin .or a0 b0) (.bin .or Ta Tb) := by
          refine named_bin .or a0 b0 Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Bool.and_eq_true] at h1 h2
              simp only [Term.s1, Term.letHeadC, h1.1, h1.2, h2.1, h2.2, Bool.and_self]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .or Ta Tb, ?_, ?_, ?_, fun hSR hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgN_bin .or (Or.inr (Or.inl rfl)) a0 b0 Ta Tb hga hgb⟩
        · simp only [Term.bp, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .or a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) []
              (.bin .or (Ta.fl π.r []) (Tb.fl π.r []))).rd (modeOf ev neg) s t)
          rw [reading_orN w n c [] a0 b0 hnR, reading_orN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          exact Agree.bind (hAa s t hss hst n n' (by omega) (by omega))
            (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n' (by omega) (by omega)))
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_orN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSF hM hMb).1 n (by omega),
            (hDb hSR hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          show (reading w' (n + 1 + 1) (flatCtx fs) []
            (.bin .or (Ta.fl π.r []) (Tb.fl π.r []))).nd
          rw [reading_orN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSF hM hMb).2 n (by omega),
            (hDb hSR hSF hM hMb).2 n (by omega)⟩
      | imp =>
        have hw' : (((Term.bin .imp a0 b0).s1 (okX c π.oki) [] &&
            (Term.bin .imp a0 b0).letHeadC c []) ||
            (a0.s2w c π.oki && b0.s2w c π.oki)) = true := hw
        have hw2 : (a0.s2w c π.oki && b0.s2w c π.oki) = true := by
          rcases (Bool.or_eq_true _ _).mp hw' with h | h
          · exact absurd h hB
          · exact h
        simp only [Bool.and_eq_true] at hw2
        obtain ⟨Ta, hTa, hda, hAa, hDa, hna, hga⟩ :=
          iha ev (!neg) k inside hba hw2.1 (by omega) (by omega)
        obtain ⟨Tb, hTb, hdb, hAb, hDb, hnb, hgb⟩ :=
          ihb ev neg k inside hbb hw2.2 (by omega) (by omega)
        have e2 : (Term.bin Op2.imp Ta Tb).depth = max Ta.depth Tb.depth + 1 := rfl
        have hNN : NamedN w w' fs c π (.bin .imp a0 b0) (.bin .imp Ta Tb) := by
          refine named_bin .imp a0 b0 Ta Tb ?_
          rcases hna with h1 | h1
          · rcases hnb with h2 | h2
            · exfalso
              apply hB
              simp only [Bool.and_eq_true] at h1 h2
              simp only [Term.s1, Term.letHeadC, h1.1, h1.2, h2.1, h2.2, Bool.and_self]
            · exact Or.inr h2
          · exact Or.inl h1
        have hnR := hNN.1 deepFuel (by rw [hF]; omega)
        have hnF := hNN.2 deepFuel (by rw [hF]; omega)
        refine ⟨.bin .imp Ta Tb, ?_, ?_, ?_, fun hSR hSF hM hMb => ⟨?_, ?_⟩, Or.inr hNN,
          sgN_bin .imp (Or.inr (Or.inr rfl)) a0 b0 Ta Tb hga hgb⟩
        · simp only [Term.bp, tw, hTa, hTb]
          rfl
        · omega
        · intro s t hss hst n n' hn hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ j, n' = j + 1 := ⟨n' - 1, by omega⟩
          show Agree ((reading w (n + 1) c [] (.bin .imp a0 b0)).rd (modeOf ev neg) s t)
            ((reading w' (n' + 1) (flatCtx fs) []
              (.bin .imp (Ta.fl π.r []) (Tb.fl π.r []))).rd (modeOf ev neg) s t)
          rw [reading_impN w n c [] a0 b0 hnR, reading_impN w' n' (flatCtx fs) [] _ _ hnF]
          simp only [RF.rd]
          have h := hAa s t hss hst n n' (by omega) (by omega)
          rw [modeOf_not] at h
          exact Agree.bind (Agree.bind h (fun _ => Agree.rfl))
            (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n' (by omega) (by omega)))
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          rw [reading_impN w (n + 1) c [] a0 b0 hnR]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSF hM hMb).1 n (by omega),
            (hDb hSR hSF hM hMb).1 n (by omega)⟩
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          show (reading w' (n + 1 + 1) (flatCtx fs) []
            (.bin .imp (Ta.fl π.r []) (Tb.fl π.r []))).nd
          rw [reading_impN w' (n + 1) (flatCtx fs) [] _ _ hnF]
          simp only [RF.nd]
          exact ⟨(hDa hSR hSF hM hMb).2 n (by omega),
            (hDb hSR hSF hM hMb).2 n (by omega)⟩
      | _ => exact absurd hw hB
  | _ =>
    intro ev neg k inside hb hw hd hdd
    have hw' := (Bool.and_eq_true _ _).mp hw
    exact hbase _ ev neg k inside hb hw'.1 hw'.2 hd hdd

/-! ## The walk of the checker and the names of the step invariants -/

/-- A property that a file declares under a name. -/
theorem find_prop (f : File) (x : String) (d : Property) (h : findDecl [f] x = .prop d) :
    d ∈ f.props ∧ d.name = x := by
  have hmem : DeclKind.prop d ∈ (f.kinds.filter (·.1 == x)).map (·.2) := by
    rw [← declsNamed_kinds]
    unfold findDecl at h
    split at h
    · cases h
    · rename_i d0 hd0
      rw [hd0, h]
      simp
    · cases h
  obtain ⟨q, hq, hq2⟩ := List.mem_map.mp hmem
  have hq' := List.mem_filter.mp hq
  have hk := hq'.1
  simp only [File.kinds, List.mem_append, List.mem_map] at hk
  rcases hk with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
    obtain ⟨d0, hd0, rfl⟩ := h
  all_goals cases hq2
  exact ⟨hd0, by simpa using hq'.2⟩

/-- A property of a file is a declared name of the file. -/
theorem prop_declName (f : File) (pr : Property) (h : pr ∈ f.props) : pr.name ∈ f.declNames :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pr, h, rfl⟩)))))

/-- `stepT` with more step names reads a step where it read one before. -/
theorem stepT_mono (scp : Bool) (steps steps' : List String)
    (h : ∀ y, y ∈ steps → y ∈ steps') : ∀ (tm : Term) (bs : List String),
    stepT scp steps bs tm = true → stepT scp steps' bs tm = true := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true, Bool.and_eq_true] at hst ⊢
    rcases hst with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      have hm : x ∈ steps := by simpa using h2
      simpa using h x hm
  | call path x args =>
    intro bs hst
    simp only [stepT, Bool.and_eq_true] at hst ⊢
    refine ⟨hst.1, ?_⟩
    have hm : x ∈ steps := by simpa using hst.2
    simpa using h x hm
  | enabled path x args => intro bs hst; simp [stepT] at hst
  | refuse r => intro bs hst; simp [stepT] at hst
  | unreachable r => intro bs hst; simp [stepT] at hst
  | int v => intro bs hst; simp [stepT] at hst
  | bool b => intro bs hst; simp [stepT] at hst
  | setNil => intro bs hst; simp [stepT] at hst
  | un op a ih =>
    intro bs hst
    simp only [stepT] at hst ⊢
    exact ih bs hst
  | bin op a b iha ihb =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true] at hst ⊢
    rcases hst with h1 | h1
    · exact Or.inl (iha bs h1)
    · exact Or.inr (ihb bs h1)
  | ite c0 a b ihc iha ihb =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true] at hst ⊢
    rcases hst with (h1 | h1) | h1
    · exact Or.inl (Or.inl (ihc bs h1))
    · exact Or.inl (Or.inr (iha bs h1))
    · exact Or.inr (ihb bs h1)
  | letE x v b ihv ihb =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true] at hst ⊢
    rcases hst with h1 | h1
    · exact Or.inl (ihv bs h1)
    · exact Or.inr (ihb (x :: bs) h1)
  | range lo hi iha ihb =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true] at hst ⊢
    rcases hst with h1 | h1
    · exact Or.inl (iha bs h1)
    · exact Or.inr (ihb bs h1)
  | setCons e0 r iha ihb =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true] at hst ⊢
    rcases hst with h1 | h1
    · exact Or.inl (iha bs h1)
    · exact Or.inr (ihb bs h1)
  | quant all x dom body iha ihb =>
    intro bs hst
    simp only [stepT, Bool.or_eq_true] at hst ⊢
    rcases hst with h1 | h1
    · exact Or.inl (iha bs h1)
    · exact Or.inr (ihb (x :: bs) h1)

/-- One round of `step_names` adds each invariant whose body reads a step with the actions as
the step names (a test of an action, or a primed name). -/
theorem stepRound_addsA (props : List Property) (acts : List String) :
    ∀ (acc : List String) (q : Property), (∀ y, y ∈ acts → y ∈ acc) → q ∈ props →
      q.kind = .invariant → stepT true acts [] q.body = true →
      q.name ∈ stepRound true props acc := by
  induction props with
  | nil => intro acc q _ h; simp at h
  | cons q0 qs ih =>
    intro acc q hacc h hk hst
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      have hm : q.name ∈ (if q.kind == .invariant && !acc.contains q.name &&
          stepT true acc [] q.body then acc ++ [q.name] else acc) := by
        by_cases hin : q.name ∈ acc
        · split
          · exact List.mem_append_left _ hin
          · exact hin
        · have hc : (q.kind == .invariant && !acc.contains q.name && stepT true acc [] q.body) =
              true := by
            rw [hk, stepT_mono true acts acc hacc q.body [] hst]
            simp [hin, show (PropKind.invariant == PropKind.invariant) = true from rfl]
          rw [if_pos hc]
          simp
      have := stepRound_mono qs _ q.name hm
      simpa only [stepRound, List.foldl_cons] using this
    · have := ih (if q0.kind == .invariant && !acc.contains q0.name && stepT true acc [] q0.body
        then acc ++ [q0.name] else acc) q
        (fun y hy => by split <;> simp [hacc y hy]) h1 hk hst
      simpa only [stepRound, List.foldl_cons] using this

/-- A STEP INVARIANT WHOSE BODY READS A STEP WITH THE ACTIONS AS STEP NAMES IS A STEP NAME of
the template after the binder pass (`stepNames_has` for a body that tests an action). -/
theorem stepNames_hasA (m : File) (pr : Property) (hpr : pr ∈ m.props)
    (hk : pr.kind = .invariant)
    (hst : stepT true ((bpFile m).actions.map (·.name)) []
      (pr.body.bp (bName m.declNames) []) = true) :
    pr.name ∈ stepNames true (bpFile m) := by
  have hq : bpProp (bName m.declNames) pr ∈ (bpFile m).props :=
    List.mem_map.mpr ⟨pr, hpr, rfl⟩
  have h1 := stepRound_addsA (bpFile m).props ((bpFile m).actions.map (·.name))
    ((bpFile m).actions.map (·.name)) (bpProp (bName m.declNames) pr) (fun _ hy => hy) hq hk hst
  exact iter_mono (bpFile m).props pr.name (bpFile m).props.length
    (stepRound true (bpFile m).props ((bpFile m).actions.map (·.name))) h1

/-- AN INVARIANT OF THE TEMPLATE OF A PLAIN INSTANCE WHOSE BODY IS A TERM OF THE WIDER STAGE THAT
READS A STEP (`Term.stepC`: a primed name or a test of an action) IS A STEP NAME of the template
after the binder pass: the walk of the checker reads a step where the reference does
(`WalkS1.rs`). So it gets its frame. -/
theorem stepNames_copy {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (hk : pr.kind = .invariant)
    (hs : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hp : pr.body.stepC (copyCtx e pl) [] = true) :
    pr.name ∈ stepNames true (bpFile pl.file) := by
  have hW := walk_copy hplan hn hS pl hpl
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have h := hW.rs pr.body [] hs (fun z hz => by simp at hz) hb
  rw [hp] at h
  exact stepNames_hasA pl.file pr hpr hk h

/-- AN INVARIANT OF THE TEMPLATE THAT READS ANOTHER BY NAME (`invS2`: its body is the name of an
invariant of `invS`) IS A STEP NAME of the template after the binder pass: the first round of
`step_names` adds the invariant that it names (`stepNames_copy`), and the second round adds it,
if the first did not. -/
theorem stepNames_copy2 {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (hk : pr.kind = .invariant) (y : String)
    (hb : pr.body = .ref [] y false) (hy : invS (copyCtx e pl) (fun _ _ => false) y = true) :
    pr.name ∈ stepNames true (bpFile pl.file) := by
  obtain ⟨pry, hfy, hky, hsy, hpy⟩ := invS_parts hy
  obtain ⟨hpry, hnamey⟩ := find_prop pl.file y pry hfy
  have hW := walk_copy hplan hn hS pl hpl
  have hby : ∀ z, z ∈ pry.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pry hpry z (List.mem_append_left _ hz)
  have h0 := hW.rs pry.body [] hsy (fun z hz => by simp at hz) hby
  rw [hpy] at h0
  have h : stepT true ((bpFile pl.file).actions.map (·.name)) []
      (pry.body.bp (bName pl.file.declNames) []) = true := h0
  have hq : bpProp (bName pl.file.declNames) pry ∈ (bpFile pl.file).props :=
    List.mem_map.mpr ⟨pry, hpry, rfl⟩
  have h1 : pry.name ∈ stepRound true (bpFile pl.file).props
      ((bpFile pl.file).actions.map (·.name)) :=
    stepRound_addsA (bpFile pl.file).props ((bpFile pl.file).actions.map (·.name)) _
      (bpProp (bName pl.file.declNames) pry) (fun _ hz => hz) hq hky h
  have hqx : bpProp (bName pl.file.declNames) pr ∈ (bpFile pl.file).props :=
    List.mem_map.mpr ⟨pr, hpr, rfl⟩
  have hstx : stepT true (stepRound true (bpFile pl.file).props
      ((bpFile pl.file).actions.map (·.name))) [] (bpProp (bName pl.file.declNames) pr).body =
      true := by
    show stepT true _ [] (pr.body.bp (bName pl.file.declNames) []) = true
    rw [hb]
    rw [hnamey] at h1
    simpa [Term.bp, stepT] using h1
  have h2 := stepRound_addsA (bpFile pl.file).props (stepRound true (bpFile pl.file).props
      ((bpFile pl.file).actions.map (·.name))) _ (bpProp (bName pl.file.declNames) pr)
      (fun _ hz => hz) hqx hk hstx
  obtain ⟨m, hm⟩ : ∃ m, (bpFile pl.file).props.length = m + 1 :=
    ⟨(bpFile pl.file).props.length - 1, by
      have := List.length_pos_of_mem hqx
      omega⟩
  show pr.name ∈ iter (stepRound true (bpFile pl.file).props)
    ((bpFile pl.file).props.length + 1) ((bpFile pl.file).actions.map (·.name))
  rw [hm]
  exact iter_mono (bpFile pl.file).props pr.name m _ h2

/-- The invariants of `invS` and of `invS2` are step names of the template. -/
theorem stepNames_copyN {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (pl : Plan) (hpl : pl ∈ plans) (x : String) (pr : Property)
    (hf : (copyCtx e pl).find x = .prop pr) (hk : pr.kind = .invariant)
    (hx : (invS (copyCtx e pl) (fun _ _ => false) x ||
      invS2 (copyCtx e pl) (fun _ _ => false) x) = true) :
    pr ∈ pl.file.props ∧ pr.name = x ∧ pr.name ∈ stepNames true (bpFile pl.file) := by
  obtain ⟨hpr, hname⟩ := find_prop pl.file x pr hf
  refine ⟨hpr, hname, ?_⟩
  rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
  · obtain ⟨pr0, hf0, _, hs, hp⟩ := invS_parts h1
    have he : pr0 = pr := DeclKind.prop.inj (hf0.symm.trans hf)
    subst he
    exact stepNames_copy hplan hn hS pl hpl pr0 hpr hk hs hp
  · obtain ⟨pr0, y, hf0, _, hb, hy⟩ := invS2_parts h2
    have he : pr0 = pr := DeclKind.prop.inj (hf0.symm.trans hf)
    subst he
    exact stepNames_copy2 hplan hn hS pl hpl pr0 hpr hk y hb hy

/-- THE WALK OF THE CHECKER ON THE TEMPLATE OF A PLAIN INSTANCE HAS WHAT THE PROOF NEEDS OF THE
NAMES OF STEP INVARIANTS (`NameS`): a read by name at an angle place gets the angle reading
(the switch `angle`); an invariant whose body reads a step is a framed step invariant
(`stepNames_copy`); the copy has no formula of an owner; the frame of a name is `unchanged` of
the copy; the rename gives the name its flat name; and the flat file declares under that name
`unchanged || P'` (`instProp_step`). -/
theorem names_copy {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pl : Plan) (hpl : pl ∈ plans) :
    NameS (copyTW true {} (bpFile pl.file)) [flatOf true {} p e plans] (copyCtx e pl)
      (instPass pl) pl.inst.name := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨hfN, _⟩, _⟩, _⟩, _⟩ := hn'
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hprop : ∀ x pr, (copyCtx e pl).find x = .prop pr → pr ∈ pl.file.props ∧ pr.name = x :=
    fun x pr h => find_prop pl.file x pr h
  have hfind : ∀ x, (invS (copyCtx e pl) (instPass pl).oki x ||
      invS2 (copyCtx e pl) (instPass pl).oki x) = true →
      ∃ pr, (copyCtx e pl).find x = .prop pr ∧ pr.kind = .invariant := fun x hx => by
    rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
    · obtain ⟨pr, hf, hk, _, _⟩ := invS_parts h1
      exact ⟨pr, hf, hk⟩
    · obtain ⟨pr, _, hf, hk, _, _⟩ := invS2_parts h2
      exact ⟨pr, hf, hk⟩
  refine { angle := rfl, names := fun x hx => ?_, forms := fun _ => rfl, frame := fun _ => rfl,
           ren := fun x hx => ?_, flat := fun x pr hf hk hx => ?_ }
  · obtain ⟨pr, hf, hk⟩ := hfind x hx
    obtain ⟨hpr, hname, hin⟩ := stepNames_copyN hplan hn hS pl hpl x pr hf hk hx
    have hmem : x ∈ framedNames true (bpFile pl.file) := by
      show x ∈ ((bpFile pl.file).props.filter (fun q => q.kind == .invariant &&
        (stepNames true (bpFile pl.file)).contains q.name)).map (·.name)
      refine List.mem_map.mpr ⟨bpProp (bName pl.file.declNames) pr,
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨pr, hpr, rfl⟩, ?_⟩, hname⟩
      show (pr.kind == PropKind.invariant &&
        (stepNames true (bpFile pl.file)).contains pr.name) = true
      rw [hk]
      simp [hin, show (PropKind.invariant == PropKind.invariant) = true from rfl]
    show (framedNames true (bpFile pl.file)).contains x = true
    simpa using hmem
  · obtain ⟨pr, hf, _⟩ := hfind x hx
    obtain ⟨hpr, hname⟩ := hprop x pr hf
    have hds : x ∈ pl.file.declNames := hname ▸ prop_declName pl.file pr hpr
    simp [instPass, tmplRen, hds]
  · obtain ⟨hpr, hname, hin⟩ := stepNames_copyN hplan hn hS pl hpl x pr hf hk hx
    obtain ⟨hIk, hIb, _⟩ := instProp_step pl pr hargs hk hin
    refine ⟨fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz),
      instProp pl pr, ?_, hIk, ?_⟩
    · have hm : instProp pl pr ∈ (flatOf true {} p e plans).props := by
        rw [flat_props]
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨pl, hpl, List.mem_map.mpr ⟨pr, hpr, rfl⟩⟩)
      have h := find_of_mem (flatOf true {} p e plans) (instProp pl pr).name
        (.prop (instProp pl pr)) hfN (kinds_prop _ _ hm)
      rw [instProp_name, hname] at h
      exact h
    · rw [hcs]
      exact hIb

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF A COPY WHOSE BODY READS A STEP INVARIANT BY
NAME (`Term.s2w`, and no term of the wider stage): the body is the walked term `Tb` after the
rename; `Tb` has the reading of the reference at the place of the shape (`RdN`); the two
readings do not end at the depth bound in two safe contexts (`NdP`); and the two bodies read a
step invariant by name (`NamedN`). The goal reads no step and stays. -/
theorem instProp_named {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hw2 : pr.body.s2w (copyCtx e pl) (fun _ _ => false) = true)
    (hnb : (pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] &&
      pr.body.letHeadC (copyCtx e pl) []) = false)
    (hdep : 3 * pr.body.depth + (copyCtx e pl).states.length + 4 ≤ 100000)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) (N M : Nat) :
    ∃ Tb, instProp pl pr =
        { name := flatName pl.inst.name pr.name, kind := pr.kind,
          body := Tb.fl (instPass pl).r [],
          goal := (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] } ∧
      Tb.depth ≤ 3 * pr.body.depth + (copyCtx e pl).states.length + 2 ∧
      RdN (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (copyCtx e pl) (instPass pl) pr.body (shapePlace sh).1.1 (shapePlace sh).1.2 Tb ∧
      NdP (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (copyCtx e pl) (instPass pl) N M (unchOf ((copyCtx e pl).states.map (·.name)))
        pr.body Tb ∧
      NamedN (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (copyCtx e pl) (instPass pl) pr.body Tb ∧
      SgN (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
        (copyCtx e pl) (instPass pl) pr.body Tb := by
  have hkn : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl) hkn
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  obtain ⟨_, hplN, hins⟩ := plan_facts hplan hn hS pl hpl
  obtain ⟨i0, _, hpo⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hci : (copyCtx e pl).insts = [] := by simp [Ctx.insts, copyCtx, Ctx.files, hins]
  have hcne : (copyCtx e pl).states ≠ [] := by
    rw [hcs]
    exact planOne_states hpo
  have hstates : ∀ d, d ∈ (copyCtx e pl).states → okS (copyCtx e pl) [] d.name = true :=
    fun d hd => by
      have hd' : d ∈ pl.file.states := hcs ▸ hd
      have hf : (copyCtx e pl).find d.name = .state d :=
        find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd')
      simp [okS, hf]
  have hW := walk_copy hplan hn hS pl hpl
  have hNm := names_copy (p := p) hplan hn hS pl hpl
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have hf : 0 < twFuel := by
    unfold twFuel
    omega
  have hUd := unch_depth ((copyCtx e pl).states.map (·.name))
  rw [List.length_map] at hUd
  obtain ⟨Tb, hTb, hdT, hRd, hNd, hnm, hsg⟩ := tw_named hA pl.inst.name rfl hci hcne hstates _ hW hNm
    N M (known_ren hkn) pr.body (shapePlace sh).1.1 (shapePlace sh).1.2
    (twFuel + (pr.body.bp (bName pl.file.declNames) []).depth) [] hb hw2
    (by rw [depth_bp]; omega) (by omega)
  have hTg := tw_state (copyTW true {} (bpFile pl.file)) (bName pl.file.declNames)
    (okW (copyCtx e pl) (fun _ _ => false)) (fun path x h => hW.ok path x (okX_of_W h)) hW.rs0
    pr.goal
    (twFuel + (pr.goal.bp (bName pl.file.declNames) []).depth) [] [] (shapePlace sh).2.1
    (shapePlace sh).2.2 hgs hgp (Nat.lt_add_of_pos_left hf)
  have hNN : NamedN (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans]
      (copyCtx e pl) (instPass pl) pr.body Tb := by
    rcases hnm with h | h
    · exact Bool.noConfusion (h.symm.trans hnb)
    · exact h
  exact ⟨Tb, instProp_walk pl pr hargs sh hk Tb _ hTb hTg, by omega, hRd, hNd, hNN, hsg⟩

/-! ## The module alone reads its own step invariant by name: the leaf (nineteenth part) -/

/-- THE NAME OF A STEP INVARIANT OF THE ENTRY, READ BY THE ENTRY (the module alone, case F2):
when the flat module declares the name with the body after the rename (the entry has no
instance with a framed step invariant, so the walk of the owner does not run), the two
readings agree at each place (each mode) and each depth from 2 on. Each side reads the name as
its declaration, one step formula with the frame of the whole model around the body
(`declared_step`); the two frames are the whole state (`atomOk_entry`), and the framed
readings of the two bodies agree (`reading_simA` of the entry). This is the leaf only: the
formulas over such names, their depth twin and the check of the stage are open. -/
theorem name_rdE {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hA : CopyA K w w' fs c π) (hp0 : c.path = []) (x : String) (pr pr' : Property)
    (hf : c.find x = .prop pr) (hk : pr.kind = .invariant)
    (hb : ∀ z, z ∈ pr.body.binders → π.B z) (hs : pr.body.s1 (okX c π.oki) [] = true)
    (hp : pr.body.stepC c [] = true)
    (hf' : (flatCtx fs).find x = .prop pr') (hk' : pr'.kind = .invariant)
    (hpr' : pr'.body = (pr.body.bp π.β []).fl π.r [])
    (s t : St) (m : Mode) (n n' : Nat) :
    Agree ((reading w (n + 1 + 1) c [] (.ref [] x false)).rd m s t)
      ((reading w' (n' + 1 + 1) (flatCtx fs) [] (.ref [] x false)).rd m s t) := by
  have hc := hA.base
  have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
  have ht : ((pr.body.bp π.β []).fl π.r []).s1 (okF fs) [] = true ∧
      ((pr.body.bp π.β []).fl π.r []).stepC (flatCtx fs) [] = pr.body.stepC c [] :=
    tr_x hA pr.body [] hnil hb hs
  have hprimR : primT w.proj c.files [] pr.body = true := by
    rw [primT_xp w.proj c _ (xpath_copy hc) pr.body [] hs, hp]
  have hstepR : isStep w.proj c.files pr.body = true := by
    simp only [isStep, hprimR, Bool.true_or]
  have hprimF : primT w'.proj (flatCtx fs).files [] pr'.body = true := by
    have h := primT_x w'.proj (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) _ [] ht.1
    rw [ht.2, hp] at h
    rw [hpr']
    exact h
  have hstepF : isStep w'.proj (flatCtx fs).files pr'.body = true := by
    simp only [isStep, hprimF, Bool.true_or]
  have hoR : formulaT w.proj c.files pr.body = false := by
    simp only [formulaT, namedT_g2 w.proj c.files _ (static2_copy hc) deepFuel pr.body [] hs,
      Bool.false_and]
  have hoF : formulaT w'.proj (flatCtx fs).files pr'.body = false := by
    rw [hpr']
    simp only [formulaT, namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
      [] ht.1, Bool.false_and]
  rw [reading_inv w n c x pr hf hk hprimR, reading_inv w' n' (flatCtx fs) x pr' hf' hk' hprimF,
    declared_step w n c pr hstepR hoR, declared_step w' n' (flatCtx fs) pr' hstepF hoF]
  simp only [RF.rd]
  apply atomOk_entry w w' fs c hp0 s t n n' m
  rw [hpr']
  exact reading_simA hA s t (atomOk_entry _ _ _ _ hp0 s t) n n' pr.body [] .framed hnil hb hs

end Talia.Ref
