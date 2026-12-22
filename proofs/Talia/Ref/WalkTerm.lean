import Talia.Ref.Walk

/-!
# Stage S2: the walk of a term that reads primed names and tests actions (`tw_reading`)

`tw_reading`, by induction on the term. A part that reads no step stays (`walk_state`, from
`tw_state`: such a part is a term of stage S1, `s1_down`). A leaf that reads a step (a
comparison, an arithmetic term, a primed name, the name of an action, a set; an `if`, a `let`
or a quantifier whose head reads a step, with its whole scope) gets the reading of a step
formula (`leaf_rd`, `Walk.lean`). `!` takes the other
place; `&&`, `||`, `=>`, and an `if`, a `let`, a quantifier whose head reads no step pass the
place on, as `reading` of the reference does.
-/

namespace Talia.Ref

/-- "Reads a step in its own text", for a term of the wider stage of a copy with its walk. -/
theorem primT_R {W : TW} {c : Ctx} {π : Pass} {a : String} (hW : WalkS1 W c π a) (p : Project)
    (tm : Term) (bs : List String) (hs : tm.s1 (okX c π.oki) bs = true) :
    primT p c.files bs tm = tm.stepC c bs :=
  primT_x p c _ (fun path x h => (hW.ok path x h).1) tm bs hs

/-- A term of the wider stage of a linked copy reads no step invariant by name. -/
theorem namedT_R {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (tm : Term) (bs : List String)
    (hs : tm.s1 (okX c π.oki) bs = true) : namedT w.proj deepFuel c.files bs tm = false :=
  namedT_g2 w.proj c.files _ (static2_copy hc) deepFuel tm bs hs

/-- A term of the wider stage of a linked copy passes the check on reads by name. -/
theorem atomOk_R {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hc : Copy K w w' fs c π) (tm : Term) (bs : List String)
    (hs : tm.s1 (okX c π.oki) bs = true) : atomOk w.proj c.files bs tm = true :=
  atomOk_g2 w.proj c.files _ (static2_copy hc) tm bs hs

/-- "Reads a step in its own text", for a term of the flat module. -/
theorem primT_F (p : Project) (fs : List File) (tm : Term) (bs : List String)
    (hs : tm.s1 (okF fs) bs = true) :
    primT p (flatCtx fs).files bs tm = tm.stepC (flatCtx fs) bs :=
  primT_x p (flatCtx fs) (okF fs) (fun _ _ h => okX_nil h) tm bs hs

/-- A term of the flat module reads no step invariant by name. -/
theorem namedT_F (p : Project) (fs : List File) (tm : Term) (bs : List String)
    (hs : tm.s1 (okF fs) bs = true) : namedT p deepFuel (flatCtx fs).files bs tm = false :=
  namedT_g2 p (flatCtx fs).files (okF fs) (static2_own p (flatCtx fs)) deepFuel tm bs hs

/-- A term of the flat module passes the check on reads by name. -/
theorem atomOk_F (p : Project) (fs : List File) (tm : Term) (bs : List String)
    (hs : tm.s1 (okF fs) bs = true) : atomOk p (flatCtx fs).files bs tm = true :=
  atomOk_g2 p (flatCtx fs).files (okF fs) (static2_own p (flatCtx fs)) tm bs hs

/-- A term that reads no step binds no step value in a `let` chain. -/
theorem chainC_stepC (c : Ctx) : ∀ (tm : Term) (bs : List String), tm.stepC c bs = false →
    tm.chainC c bs = false := by
  intro tm
  induction tm with
  | letE x v b _ ihb =>
    intro bs h
    simp only [Term.stepC, Bool.or_eq_false_iff] at h
    simp only [Term.chainC, h.1, ihb (x :: bs) h.2, Bool.or_self]
  | _ => intro bs _; rfl

/-- The step formula of a copy is no `let` chain, also after the rename. -/
theorem chainC_sf (W : TW) {u : Term} (hu : W.unch = some u) (r : Ren) (c : Ctx)
    (bs bs' : List String) (ev neg : Bool) (t : Term) :
    ((W.stepFormula bs ev neg t).fl r bs').chainC c bs' = false := by
  simp only [TW.stepFormula, hu]
  split <;> rfl

/-- THE WALK ON A PART THAT READS NO STEP: the part stays, and it is read in one state on the
two sides. Such a part is a term of stage S1 with no primed name (`s1_down`). -/
theorem walk_state {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hA : CopyA K w w' fs c π) (W : TW) (a : String) (hW : WalkS1 W c π a) (u : Term) (tm : Term)
    (sc : Scope) (ev neg : Bool) (k : Nat) (inside : List String)
    (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hsx : tm.s1 (okX c π.oki) (keys sc) = true) (hpx : tm.stepC c (keys sc) = false)
    (hd : tm.depth < k) :
    ∃ T, tw W k inside ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)) = .ok T ∧
      WalkOk w w' fs c π u tm sc ev neg T ∧
      (tm.chainC c (keys sc) = false →
        (T.fl π.r (keys (mapSc π.β sc))).chainC (flatCtx fs) (keys (mapSc π.β sc)) = false) := by
  have hc := hA.base
  obtain ⟨hs, hp⟩ := s1_down c π.oki tm (keys sc) hsx hpx
  have ht := tr_s1 hc tm sc hsc hb hs
  have htx := tr_x hA tm sc hsc hb hsx
  refine ⟨tm.bp π.β (keys sc), ?_, ⟨htx.1, htx.2, ?_, ?_⟩, fun _ => chainC_stepC _ _ _ (htx.2.trans hpx)⟩
  · exact tw_state W π.β (okW c π.oki) (fun path x h => hW.ok path x (okX_of_W h)) hW.rs0 tm k
      inside (keys sc) ev neg hs hp (by rw [depth_bp]; exact hd)
  · rw [depth_bp]
    omega
  · intro s t _ _ n n'
    cases n with
    | zero =>
      rw [reading_zero, refuse_deep]
      exact AgreeR.deepL deep_formula _
    | succ n =>
      cases n' with
      | zero =>
        rw [reading_zero, refuse_deep]
        exact AgreeR.deepR deep_formula _
      | succ n' =>
        rw [reading_state_g w n c _ (static_copy hc) sc tm hs hp,
          reading_state w' n' (flatCtx fs) (mapSc π.β sc) _ ht.1 (ht.2.trans hp)]
        simp only [RF.rd]
        exact Agree.bind (eval_ctx2 hc n n' termFuel sc s s tm hsc hb hs) (fun _ => Agree.rfl)

/-- THE WALK ON AN ATOMIC TERM THAT READS A STEP (a comparison, an arithmetic term, a primed
name, a set): when the walk gives it the reading of a step formula, the readings agree. -/
theorem walk_atomic {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hA : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)]) (hi : c.insts = [])
    (hne : c.states ≠ []) (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true)
    (W : TW) (hW : WalkS1 W c π a) (tm : Term) (sc : Scope) (ev neg : Bool) (k : Nat)
    (inside : List String) (hsc : ∀ z, z ∈ keys sc → π.B z) (hb : ∀ z, z ∈ tm.binders → π.B z)
    (hs : tm.s1 (okX c π.oki) (keys sc) = true) (hp : tm.stepC c (keys sc) = true)
    (hat : tm.atomic = true)
    (hat' : ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))).atomic = true)
    (htw : tw W k inside ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)) =
      .ok (W.stepFormula ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)))) :
    ∃ T, tw W k inside ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)) = .ok T ∧
      WalkOk w w' fs c π (unchOf (c.states.map (·.name))) tm sc ev neg T ∧
      (tm.chainC c (keys sc) = false →
        (T.fl π.r (keys (mapSc π.β sc))).chainC (flatCtx fs) (keys (mapSc π.β sc)) = false) := by
  have hc := hA.base
  have ht := tr_x hA tm sc hsc hb hs
  have h1 := primT_R hW w.proj tm (keys sc) hs
  have h2 := namedT_R hc tm (keys sc) hs
  have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
  have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
  rw [hp] at h1
  rw [ht.2, hp] at h1'
  exact ⟨_, htw, leaf_rd hA a hpath hi hne hstates W hW tm sc ev neg hsc hb hs hp
    (fun j => reading_atomic w j c sc _ h1 h2 hat)
    (fun j => reading_atomic w' j (flatCtx fs) (mapSc π.β sc) _ h1' h2' hat'),
    fun _ => chainC_sf W hW.unch _ _ _ _ _ _ _⟩

/-- THE WALK, as `tw_reading` reads it. The false variant "fault 2" of the check script puts
`noWalk` in its place. -/
abbrev theWalk (W : TW) (k : Nat) (inside bs : List String) (ev neg : Bool) (tm : Term) :
    Except String Term := tw W k inside bs ev neg tm

/-- The walk of fault 2 (`sw.own` false): a temporal property of the instance
gets no reading, the term stays. It is used only by a false variant of the check script. -/
abbrev noWalk (_W : TW) (_k : Nat) (_inside _bs : List String) (_ev _neg : Bool) (tm : Term) :
    Except String Term := .ok tm

/-- THE READING OF A WALKED FORMULA (`tw_reading`), for a term of the wider stage of a plain
copy: bound names, states, primed names, and tests of actions with no parameter of the own
module by name. The walk of the checker gives a term `T`; `T` after the rename is a term of
the wider stage of the flat module; and on each step the reading of the reference at the
place `(ev, neg)` agrees with the reading of `T` after the rename in the flat module
(`WalkOk`). A binder of a step value (a `let`, a quantifier domain, an `if` condition that
reads a primed value or tests an action) is one step formula with its whole scope on the two
sides; so is a `let` chain in which a later `let` binds a step value (the reference reads the chain as the checker does, so the check `Term.letHeadC`
that this lemma needed before is gone). -/
theorem tw_reading {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx} {π : Pass}
    (hA : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)]) (hi : c.insts = [])
    (hne : c.states ≠ []) (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true)
    (W : TW) (hW : WalkS1 W c π a) :
    ∀ (tm : Term) (sc : Scope) (ev neg : Bool) (k : Nat) (inside : List String),
      (∀ z, z ∈ keys sc → π.B z) → (∀ z, z ∈ tm.binders → π.B z) →
      tm.s1 (okX c π.oki) (keys sc) = true → tm.depth < k →
      ∃ T, theWalk W k inside ((keys sc).map π.β) ev neg (tm.bp π.β (keys sc)) = .ok T ∧
        WalkOk w w' fs c π (unchOf (c.states.map (·.name))) tm sc ev neg T ∧
        (tm.chainC c (keys sc) = false →
          (T.fl π.r (keys (mapSc π.β sc))).chainC (flatCtx fs) (keys (mapSc π.β sc)) = false) := by
  have hc := hA.base
  have hfr := firstRead_bp W.reads π.β (okX c π.oki)
    (fun path x h => ⟨(hW.ok path x h).1,
      reads_not W x (hW.ok path x h).2.1 (hW.ok path x h).2.2⟩)
  intro tm
  induction tm with
  | int v =>
    intro sc ev neg k inside hsc hb hs hd
    exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs rfl hd
  | bool v =>
    intro sc ev neg k inside hsc hb hs hd
    exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs rfl hd
  | setNil =>
    intro sc ev neg k inside hsc hb hs hd
    exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs rfl hd
  | refuse r => intro sc ev neg k inside _ _ hs; simp [Term.s1] at hs
  | unreachable r => intro sc ev neg k inside _ _ hs; simp [Term.s1] at hs
  | call path x args => intro sc ev neg k inside _ _ hs; simp [Term.s1] at hs
  | enabled path x args => intro sc ev neg k inside _ _ hs; simp [Term.s1] at hs
  | ref path x primed =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.ref path x primed).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hs0 := hs
      simp only [Term.s1] at hs
      rcases ref_tr2 hA.renok sc hsc path x primed hs with ⟨hq1, hq2, hm, _, _⟩ |
        ⟨hok, hnA, hT, _⟩
      · subst hq1
        subst hq2
        simp [Term.stepC, hm] at hp
      · obtain ⟨hpth, hnm, hfm⟩ := hW.ok path x hok
        subst hpth
        have hAf : (([] : Path).isEmpty && !primed && (keys sc).contains x) = false := by
          simpa using hnA
        have hbp : (Term.ref [] x primed).bp π.β (keys sc) = .ref [] x primed := by
          simp only [Term.bp, hAf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
        have ht := tr_x hA _ sc hsc hb hs0
        have h1 := primT_R hW w.proj _ (keys sc) hs0
        have h2 := namedT_R hc _ (keys sc) hs0
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        rw [hp] at h1
        rw [ht.2, hp] at h1'
        rw [hT] at h1' h2'
        refine ⟨_, ?_, leaf_rd hA a hpath hi hne hstates W hW _ sc ev neg hsc hb hs0 hp
          (fun j => reading_ref w j c sc _ _ _ h1 h2)
          (fun j => by
            rw [hT]
            exact reading_ref w' j (flatCtx fs) (mapSc π.β sc) _ _ _ h1' h2'),
          fun _ => chainC_sf W hW.unch _ _ _ _ _ _ _⟩
        have hf := hfr _ (keys sc) hs0
        have hr := (hW.rs _ (keys sc) hs0 hsc hb).trans hp
        rw [hbp] at hf hr ⊢
        simp only [tw, hfm, hnm, ite_self, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact tw_other_step W _ ev neg _ hf hr
  | range lo up _ _ =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.range lo up).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs hp rfl rfl
        ?_
      exact tw_other_step W _ ev neg _ (hfr _ (keys sc) hs)
        ((hW.rs _ (keys sc) hs hsc hb).trans hp)
  | setCons e r _ _ =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.setCons e r).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs hp rfl rfl
        ?_
      exact tw_other_step W _ ev neg _ (hfr _ (keys sc) hs)
        ((hW.rs _ (keys sc) hs hsc hb).trans hp)
  | un op a0 ih =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.un op a0).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      cases op with
      | neg =>
        refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs hp rfl
          rfl ?_
        exact tw_other_step W _ ev neg _ (hfr _ (keys sc) hs)
          ((hW.rs _ (keys sc) hs hsc hb).trans hp)
      | not =>
        have hs' : a0.s1 (okX c π.oki) (keys sc) = true := by simpa only [Term.s1] using hs
        have hd' : a0.depth < k := by
          simp only [Term.depth] at hd
          omega
        have hba : ∀ z, z ∈ a0.binders → π.B z :=
          fun z hz => hb z (by simpa [Term.binders] using hz)
        obtain ⟨Ta, hTa, ⟨hsa, hpa, hda, hAa⟩, _⟩ := ih sc ev (!neg) k inside hsc hba hs' hd'
        have h1 := primT_R hW w.proj (Term.un .not a0) (keys sc) hs
        have h2 := namedT_R hc (Term.un .not a0)
          (keys sc) hs
        rw [hp] at h1
        have hsX : (Term.un .not (Ta.fl π.r (keys (mapSc π.β sc)))).s1 (okF fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.s1]
          exact hsa
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        rw [show (Term.un Op1.not (Ta.fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
          (keys (mapSc π.β sc)) = true from hpa.trans hp] at h1'
        refine ⟨.un .not Ta, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
        · simp only [Term.bp, tw, hTa]
          rfl
        · simp only [Term.fl]
          exact hsX
        · simp only [Term.fl, Term.stepC]
          exact hpa
        · simp only [Term.depth]
          omega
        · intro s t hss hst n n'
          simp only [Term.fl]
          cases n with
          | zero =>
            rw [reading_zero, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              rw [reading_not w n c sc a0 h1 h2,
                reading_not w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2']
              simp only [RF.rd]
              have h := hAa s t hss hst n n'
              rw [modeOf_not] at h
              exact Agree.bind h (fun _ => Agree.rfl)
  | bin op a0 b0 iha ihb =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.bin op a0 b0).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hs0 := hs
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hba : ∀ z, z ∈ a0.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hbb : ∀ z, z ∈ b0.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hda' : a0.depth < k := by
        simp only [Term.depth] at hd
        omega
      have hdb' : b0.depth < k := by
        simp only [Term.depth] at hd
        omega
      have h1 := primT_R hW w.proj (Term.bin op a0 b0) (keys sc) hs0
      have h2 := namedT_R hc (Term.bin op a0 b0)
        (keys sc) hs0
      rw [hp] at h1
      have hfa := hfr a0 (keys sc) hs.1
      have hfb := hfr b0 (keys sc) hs.2
      cases op
      case and =>
        obtain ⟨Ta, hTa, ⟨hsa, hpa, hda, hAa⟩, _⟩ := iha sc ev neg k inside hsc hba hs.1 hda'
        obtain ⟨Tb, hTb, ⟨hsb, hpb, hdb, hAb⟩, _⟩ := ihb sc ev neg k inside hsc hbb hs.2 hdb'
        have hsX : (Term.bin .and (Ta.fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (keys (mapSc π.β sc)))).s1 (okF fs) (keys (mapSc π.β sc)) =
            true := by
          simp only [Term.s1, hsa, hsb, Bool.and_self]
        have hpX : (Term.bin .and (Ta.fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.stepC, hpa, hpb]
          exact hp
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        rw [hpX] at h1'
        refine ⟨.bin .and Ta Tb, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
        · simp only [Term.bp, tw, hTa, hTb]
          rfl
        · simp only [Term.fl]
          exact hsX
        · simp only [Term.fl, Term.stepC, hpa, hpb]
        · simp only [Term.depth]
          omega
        · intro s t hss hst n n'
          simp only [Term.fl]
          cases n with
          | zero =>
            rw [reading_zero, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              rw [reading_and w n c sc a0 b0 h1 h2,
                reading_and w' n' (flatCtx fs) (mapSc π.β sc) _ _ h1' h2']
              simp only [RF.rd]
              exact Agree.bind (hAa s t hss hst n n')
                (fun x => AgreeR.cond x (hAb s t hss hst n n') Agree.rfl)
      case or =>
        obtain ⟨Ta, hTa, ⟨hsa, hpa, hda, hAa⟩, _⟩ := iha sc ev neg k inside hsc hba hs.1 hda'
        obtain ⟨Tb, hTb, ⟨hsb, hpb, hdb, hAb⟩, _⟩ := ihb sc ev neg k inside hsc hbb hs.2 hdb'
        have hsX : (Term.bin .or (Ta.fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (keys (mapSc π.β sc)))).s1 (okF fs) (keys (mapSc π.β sc)) =
            true := by
          simp only [Term.s1, hsa, hsb, Bool.and_self]
        have hpX : (Term.bin .or (Ta.fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.stepC, hpa, hpb]
          exact hp
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        rw [hpX] at h1'
        refine ⟨.bin .or Ta Tb, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
        · simp only [Term.bp, tw, hTa, hTb]
          rfl
        · simp only [Term.fl]
          exact hsX
        · simp only [Term.fl, Term.stepC, hpa, hpb]
        · simp only [Term.depth]
          omega
        · intro s t hss hst n n'
          simp only [Term.fl]
          cases n with
          | zero =>
            rw [reading_zero, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              rw [reading_or w n c sc a0 b0 h1 h2,
                reading_or w' n' (flatCtx fs) (mapSc π.β sc) _ _ h1' h2']
              simp only [RF.rd]
              exact Agree.bind (hAa s t hss hst n n')
                (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n'))
      case imp =>
        obtain ⟨Ta, hTa, ⟨hsa, hpa, hda, hAa⟩, _⟩ := iha sc ev (!neg) k inside hsc hba hs.1 hda'
        obtain ⟨Tb, hTb, ⟨hsb, hpb, hdb, hAb⟩, _⟩ := ihb sc ev neg k inside hsc hbb hs.2 hdb'
        have hsX : (Term.bin .imp (Ta.fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (keys (mapSc π.β sc)))).s1 (okF fs) (keys (mapSc π.β sc)) =
            true := by
          simp only [Term.s1, hsa, hsb, Bool.and_self]
        have hpX : (Term.bin .imp (Ta.fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.stepC, hpa, hpb]
          exact hp
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        rw [hpX] at h1'
        refine ⟨.bin .imp Ta Tb, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
        · simp only [Term.bp, tw, hTa, hTb]
          rfl
        · simp only [Term.fl]
          exact hsX
        · simp only [Term.fl, Term.stepC, hpa, hpb]
        · simp only [Term.depth]
          omega
        · intro s t hss hst n n'
          simp only [Term.fl]
          cases n with
          | zero =>
            rw [reading_zero, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              rw [reading_imp w n c sc a0 b0 h1 h2,
                reading_imp w' n' (flatCtx fs) (mapSc π.β sc) _ _ h1' h2']
              simp only [RF.rd]
              have h := hAa s t hss hst n n'
              rw [modeOf_not] at h
              exact Agree.bind (Agree.bind h (fun _ => Agree.rfl))
                (fun x => AgreeR.cond x Agree.rfl (hAb s t hss hst n n'))
      case iff =>
        refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs0 hp rfl
          rfl ?_
        have hr := (hW.rs _ (keys sc) hs0 hsc hb).trans hp
        simp only [Term.bp] at hr ⊢
        simp only [tw, hfa, hfb, hr, Bool.not_false, Bool.and_self, ↓reduceIte]
        rfl
      case eq =>
        refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs0 hp rfl
          rfl ?_
        have hr := (hW.rs _ (keys sc) hs0 hsc hb).trans hp
        simp only [Term.bp] at hr ⊢
        simp only [tw, hfa, hfb, hr, Bool.not_false, Bool.and_self, ↓reduceIte]
        rfl
      case ne =>
        refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs0 hp rfl
          rfl ?_
        have hr := (hW.rs _ (keys sc) hs0 hsc hb).trans hp
        simp only [Term.bp] at hr ⊢
        simp only [tw, hfa, hfb, hr, Bool.not_false, Bool.and_self, ↓reduceIte]
        rfl
      all_goals
        refine walk_atomic hA a hpath hi hne hstates W hW _ sc ev neg _ inside hsc hb hs0 hp rfl
          rfl ?_
        exact tw_other_step W _ ev neg _ (hfr _ (keys sc) hs0)
          ((hW.rs _ (keys sc) hs0 hsc hb).trans hp)
  | ite cnd a0 b0 _ iha ihb =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.ite cnd a0 b0).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hs0 := hs
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hbc : ∀ z, z ∈ cnd.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hba : ∀ z, z ∈ a0.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hbb : ∀ z, z ∈ b0.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hfc := hfr cnd (keys sc) hs.1.1
      have h1 := primT_R hW w.proj (Term.ite cnd a0 b0) (keys sc) hs0
      have h2 := namedT_R hc (Term.ite cnd a0 b0)
        (keys sc) hs0
      rw [hp] at h1
      have hc1 := primT_R hW w.proj cnd (keys sc) hs.1.1
      have hc2 := namedT_R hc cnd (keys sc) hs.1.1
      have htc := tr_x hA cnd sc hsc hbc hs.1.1
      have hc1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) htc.1
      have hc2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) htc.1
      rw [htc.2] at hc1'
      cases hcp : cnd.stepC c (keys sc) with
      | true =>
        rw [hcp] at hc1 hc1'
        have ht := tr_x hA _ sc hsc hb hs0
        have hok := atomOk_R hc (Term.ite cnd a0 b0) (keys sc) hs0
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have hok' := atomOk_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        rw [ht.2, hp] at h1'
        simp only [Term.bp, Term.fl] at h1' h2' hok'
        refine ⟨_, ?_, leaf_rd hA a hpath hi hne hstates W hW _ sc ev neg hsc hb hs0 hp
          (fun j => by
            simp only [reading, h1, h2, hc1, hok, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte])
          (fun j => by
            simp only [Term.bp, Term.fl]
            simp only [reading, h1', h2', hc1', hok', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]),
          fun _ => chainC_sf W hW.unch _ _ _ _ _ _ _⟩
        have hr := (hW.rs cnd (keys sc) hs.1.1 hsc hbc).trans hcp
        simp only [Term.bp, tw, noRead_first W _ _ hfc, hW.unch, hW.binder, hr,
          Option.isSome_some, Bool.and_self, ↓reduceIte]
        rfl
      | false =>
        rw [hcp] at hc1 hc1'
        have hda' : a0.depth < k := by
          simp only [Term.depth] at hd
          omega
        have hdb' : b0.depth < k := by
          simp only [Term.depth] at hd
          omega
        obtain ⟨Ta, hTa, ⟨hsa, hpa, hda, hAa⟩, _⟩ := iha sc ev neg k inside hsc hba hs.1.2 hda'
        obtain ⟨Tb, hTb, ⟨hsb, hpb, hdb, hAb⟩, _⟩ := ihb sc ev neg k inside hsc hbb hs.2 hdb'
        have hsX : (Term.ite ((cnd.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))
            (Ta.fl π.r (keys (mapSc π.β sc))) (Tb.fl π.r (keys (mapSc π.β sc)))).s1
            (okF fs) (keys (mapSc π.β sc)) = true := by
          simp only [Term.s1, htc.1, hsa, hsb, Bool.and_self]
        have hpX : (Term.ite ((cnd.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))
            (Ta.fl π.r (keys (mapSc π.β sc))) (Tb.fl π.r (keys (mapSc π.β sc)))).stepC (flatCtx fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.stepC, htc.2, hpa, hpb]
          exact hp
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        rw [hpX] at h1'
        refine ⟨.ite (cnd.bp π.β (keys sc)) Ta Tb, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
        · simp only [Term.bp, tw, noRead_first W _ _ hfc,
            (hW.rs cnd (keys sc) hs.1.1 hsc hbc).trans hcp,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTa, hTb]
          rfl
        · simp only [Term.fl]
          exact hsX
        · simp only [Term.fl, Term.stepC, htc.2, hpa, hpb]
        · simp only [Term.depth]
          rw [depth_bp]
          omega
        · intro s t hss hst n n'
          simp only [Term.fl]
          cases n with
          | zero =>
            rw [reading_zero, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              refine Agree.bind (eval_ctxA hA n n' termFuel sc s s cnd hsc hbc hs.1.1)
                (fun v => ?_)
              cases v with
              | bool bv =>
                cases bv
                · exact hAb s t hss hst n n'
                · exact hAa s t hss hst n n'
              | int _ => exact AgreeR.err _ _
              | set _ => exact AgreeR.err _ _
  | letE x v b0 _ ihb =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.letE x v b0).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hs0 := hs
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hbv : ∀ z, z ∈ v.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hbb : ∀ z, z ∈ b0.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hx : π.B x := hb x (by simp [Term.binders])
      have hsc' : ∀ (val : Val) z, z ∈ keys ((x, val) :: sc) → π.B z := fun val z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hsc z h
      have hfv := hfr v (keys sc) hs.1
      have h1 := primT_R hW w.proj (Term.letE x v b0) (keys sc) hs0
      have h2 := namedT_R hc (Term.letE x v b0)
        (keys sc) hs0
      rw [hp] at h1
      have hc1 := primT_R hW w.proj v (keys sc) hs.1
      have hc2 := namedT_R hc v (keys sc) hs.1
      have htc := tr_x hA v sc hsc hbv hs.1
      have hc1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) htc.1
      have hc2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) htc.1
      rw [htc.2] at hc1'
      cases hvp : v.stepC c (keys sc) with
      | true =>
        rw [hvp] at hc1 hc1'
        have ht := tr_x hA _ sc hsc hb hs0
        have hok := atomOk_R hc (Term.letE x v b0) (keys sc) hs0
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have hok' := atomOk_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        rw [ht.2, hp] at h1'
        simp only [Term.bp, Term.fl] at h1' h2' hok'
        refine ⟨_, ?_, leaf_rd hA a hpath hi hne hstates W hW _ sc ev neg hsc hb hs0 hp
          (fun j => by
            simp only [reading, h1, h2, hc1, hok, Bool.true_or, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte])
          (fun j => by
            simp only [Term.bp, Term.fl]
            simp only [reading, h1', h2', hc1', hok', Bool.true_or, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]),
          fun _ => chainC_sf W hW.unch _ _ _ _ _ _ _⟩
        have hr := (hW.rs v (keys sc) hs.1 hsc hbv).trans hvp
        have hlc : letChain W ((keys sc).map π.β)
            (.letE (π.β x) (v.bp π.β (keys sc)) (b0.bp π.β (x :: keys sc))) = true := by
          simp only [letChain, hr, hfv, Bool.not_false, Bool.and_self, Bool.true_or]
        simp only [Term.bp, tw, hW.unch, hW.binder, hlc, Option.isSome_some, Bool.and_self,
          ↓reduceIte]
        rfl
      | false =>
        rw [hvp] at hc1 hc1'
        have hdb' : b0.depth < k := by
          simp only [Term.depth] at hd
          omega
        have hsc0 : ∀ z, z ∈ keys ((x, Val.int 0) :: sc) → π.B z := hsc' _
        have hlr : letStep w.proj c.files (x :: keys sc) b0 = b0.chainC c (x :: keys sc) :=
          letStep_chainC w.proj c (okX c π.oki) (fun tm bs h0 => primT_R hW w.proj tm bs h0)
            (fun tm bs h0 => namedT_R hc tm bs h0) b0 (x :: keys sc) hs.2
        have hlf : letStep w'.proj (flatCtx fs).files (π.β x :: keys (mapSc π.β sc))
            ((b0.bp π.β (x :: keys sc)).fl π.r (π.β x :: keys (mapSc π.β sc))) =
              letStep w.proj c.files (x :: keys sc) b0 :=
          letStep_trA hA (fun tm bs h0 => primT_R hW w.proj tm bs h0) b0 ((x, .int 0) :: sc)
            hsc0 hbb hs.2
        cases hcb : b0.chainC c (x :: keys sc) with
        | true =>
          -- A later `let` of the chain binds a step value: the whole chain is one step formula
          -- on the two sides.
          rw [hcb] at hlr
          rw [hlr] at hlf
          have ht := tr_x hA _ sc hsc hb hs0
          have hok := atomOk_R hc (Term.letE x v b0) (keys sc) hs0
          have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
          have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
          have hok' := atomOk_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
          rw [ht.2, hp] at h1'
          simp only [Term.bp, Term.fl] at h1' h2' hok'
          refine ⟨_, ?_, leaf_rd hA a hpath hi hne hstates W hW _ sc ev neg hsc hb hs0 hp
            (fun j => by
              simp only [reading, h1, h2, hc1, hlr, hok, Bool.false_or, Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte])
            (fun j => by
              simp only [Term.bp, Term.fl]
              simp only [reading, h1', h2', hc1', hlf, hok', Bool.false_or, Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte]),
            fun _ => chainC_sf W hW.unch _ _ _ _ _ _ _⟩
          have hlc : letChain W ((keys sc).map π.β) ((Term.letE x v b0).bp π.β (keys sc)) =
              true := by
            rw [letChain_chainC W c π.β (okX c π.oki) π.B hfr hW.rs _ (keys sc) hs0 hsc hb]
            simp only [Term.chainC, hcb, Bool.or_true]
          simp only [Term.bp] at hlc
          simp only [Term.bp, tw, hW.unch, hW.binder, hlc, Option.isSome_some, Bool.and_self,
            ↓reduceIte]
          rfl
        | false =>
          rw [hcb] at hlr
          rw [hlr] at hlf
          have hlc : letChain W ((keys sc).map π.β) ((Term.letE x v b0).bp π.β (keys sc)) =
              false := by
            rw [letChain_chainC W c π.β (okX c π.oki) π.B hfr hW.rs _ (keys sc) hs0 hsc hb]
            simp only [Term.chainC, hvp, hcb, Bool.or_self]
          obtain ⟨Tb, hTb, ⟨hsb, hpb, hdb, _⟩, hcTb⟩ :=
            ihb ((x, .int 0) :: sc) ev neg k inside (hsc' _) hbb hs.2 hdb'
          have hTb' : tw W k inside (π.β x :: (keys sc).map π.β) ev neg
              (b0.bp π.β (x :: keys sc)) = .ok Tb := hTb
          have hsb' : (Tb.fl π.r (π.β x :: keys (mapSc π.β sc))).s1 (okF fs)
              (π.β x :: keys (mapSc π.β sc)) = true := hsb
          have hpb' : (Tb.fl π.r (π.β x :: keys (mapSc π.β sc))).stepC (flatCtx fs)
              (π.β x :: keys (mapSc π.β sc)) = b0.stepC c (x :: keys sc) := hpb
          have hsX : (Term.letE (π.β x) ((v.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))
              (Tb.fl π.r (π.β x :: keys (mapSc π.β sc)))).s1 (okF fs)
              (keys (mapSc π.β sc)) = true := by
            simp only [Term.s1, htc.1, hsb', Bool.and_self]
          have hpX : (Term.letE (π.β x) ((v.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))
              (Tb.fl π.r (π.β x :: keys (mapSc π.β sc)))).stepC (flatCtx fs)
              (keys (mapSc π.β sc)) = true := by
            simp only [Term.stepC, htc.2, hpb']
            exact hp
          have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
          have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
          rw [hpX] at h1'
          have hcT : (Tb.fl π.r (π.β x :: keys (mapSc π.β sc))).chainC (flatCtx fs)
              (π.β x :: keys (mapSc π.β sc)) = false := hcTb hcb
          have hlT : letStep w'.proj (flatCtx fs).files (π.β x :: keys (mapSc π.β sc))
              (Tb.fl π.r (π.β x :: keys (mapSc π.β sc))) = false :=
            (letStep_chainC w'.proj (flatCtx fs) (okF fs)
              (fun tm bs h0 => primT_F w'.proj fs tm bs h0)
              (fun tm bs h0 => namedT_F w'.proj fs tm bs h0) _ _ hsb').trans hcT
          refine ⟨.letE (π.β x) (v.bp π.β (keys sc)) Tb, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => by
            simp only [Term.fl, Term.chainC, htc.2, hvp, hcT, Bool.or_self]⟩
          · simp only [Term.bp] at hlc ⊢
            simp only [tw, hlc, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              noRead_first W _ _ hfv, hTb']
            rfl
          · simp only [Term.fl]
            exact hsX
          · simp only [Term.fl, Term.stepC, htc.2, hpb']
          · simp only [Term.depth]
            rw [depth_bp]
            omega
          · intro s t hss hst n n'
            simp only [Term.fl]
            cases n with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepL deep_formula _
            | succ n =>
              cases n' with
              | zero =>
                rw [reading_zero, refuse_deep]
                exact AgreeR.deepR deep_formula _
              | succ n' =>
                simp only [reading, h1, h2, h1', h2', hc1, hc1', hlr, hlT, hc2, hc2', Bool.false_or,
                  Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
                refine Agree.bind (eval_ctxA hA n n' termFuel sc s s v hsc hbv hs.1)
                  (fun val => ?_)
                obtain ⟨Tb2, hTb2, ⟨_, _, _, hAb2⟩, _⟩ :=
                  ihb ((x, val) :: sc) ev neg k inside (hsc' _) hbb hs.2 hdb'
                have e : Tb2 = Tb := Except.ok.inj (hTb2.symm.trans hTb)
                rw [e] at hAb2
                exact hAb2 s t hss hst n n'
  | quant all x dom body _ ihb =>
    intro sc ev neg k inside hsc hb hs hd
    cases hp : (Term.quant all x dom body).stepC c (keys sc) with
    | false => exact walk_state hA W a hW _ _ sc ev neg k inside hsc hb hs hp hd
    | true =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hs0 := hs
      simp only [Term.s1, Bool.and_eq_true] at hs
      have hbd : ∀ z, z ∈ dom.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hbb : ∀ z, z ∈ body.binders → π.B z :=
        fun z hz => hb z (by simp [Term.binders, hz])
      have hx : π.B x := hb x (by simp [Term.binders])
      have hsc' : ∀ (val : Val) z, z ∈ keys ((x, val) :: sc) → π.B z := fun val z hz => by
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hx
        · exact hsc z h
      have hfd := hfr dom (keys sc) hs.1
      have h1 := primT_R hW w.proj (Term.quant all x dom body) (keys sc)
        hs0
      have h2 := namedT_R hc (Term.quant all x dom body)
        (keys sc) hs0
      rw [hp] at h1
      have hc1 := primT_R hW w.proj dom (keys sc) hs.1
      have hc2 := namedT_R hc dom (keys sc) hs.1
      have htc := tr_x hA dom sc hsc hbd hs.1
      have hc1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) htc.1
      have hc2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) htc.1
      rw [htc.2] at hc1'
      cases hdp : dom.stepC c (keys sc) with
      | true =>
        rw [hdp] at hc1 hc1'
        have ht := tr_x hA _ sc hsc hb hs0
        have hok := atomOk_R hc (Term.quant all x dom body)
          (keys sc) hs0
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        have hok' := atomOk_F w'.proj fs _ (keys (mapSc π.β sc)) ht.1
        rw [ht.2, hp] at h1'
        simp only [Term.bp, Term.fl] at h1' h2' hok'
        refine ⟨_, ?_, leaf_rd hA a hpath hi hne hstates W hW _ sc ev neg hsc hb hs0 hp
          (fun j => by
            simp only [reading, h1, h2, hc1, hok, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte])
          (fun j => by
            simp only [Term.bp, Term.fl]
            simp only [reading, h1', h2', hc1', hok', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]),
          fun _ => chainC_sf W hW.unch _ _ _ _ _ _ _⟩
        have hr := (hW.rs dom (keys sc) hs.1 hsc hbd).trans hdp
        simp only [Term.bp, tw, noRead_first W _ _ hfd, hW.unch, hW.binder, hr,
          Option.isSome_some, Bool.and_self, ↓reduceIte]
        rfl
      | false =>
        rw [hdp] at hc1 hc1'
        have hdb' : body.depth < k := by
          simp only [Term.depth] at hd
          omega
        obtain ⟨Tb, hTb, ⟨hsb, hpb, hdb, _⟩, _⟩ :=
          ihb ((x, .int 0) :: sc) ev neg k inside (hsc' _) hbb hs.2 hdb'
        have hTb' : tw W k inside (π.β x :: (keys sc).map π.β) ev neg
            (body.bp π.β (x :: keys sc)) = .ok Tb := hTb
        have hsb' : (Tb.fl π.r (π.β x :: keys (mapSc π.β sc))).s1 (okF fs)
            (π.β x :: keys (mapSc π.β sc)) = true := hsb
        have hpb' : (Tb.fl π.r (π.β x :: keys (mapSc π.β sc))).stepC (flatCtx fs)
            (π.β x :: keys (mapSc π.β sc)) = body.stepC c (x :: keys sc) := hpb
        have hsX : (Term.quant all (π.β x)
            ((dom.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (π.β x :: keys (mapSc π.β sc)))).s1 (okF fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.s1, htc.1, hsb', Bool.and_self]
        have hpX : (Term.quant all (π.β x)
            ((dom.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))
            (Tb.fl π.r (π.β x :: keys (mapSc π.β sc)))).stepC (flatCtx fs)
            (keys (mapSc π.β sc)) = true := by
          simp only [Term.stepC, htc.2, hpb']
          exact hp
        have h1' := primT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        have h2' := namedT_F w'.proj fs _ (keys (mapSc π.β sc)) hsX
        rw [hpX] at h1'
        refine ⟨.quant all (π.β x) (dom.bp π.β (keys sc)) Tb, ?_, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
        · simp only [Term.bp, tw, noRead_first W _ _ hfd,
            (hW.rs dom (keys sc) hs.1 hsc hbd).trans hdp,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTb']
          rfl
        · simp only [Term.fl]
          exact hsX
        · simp only [Term.fl, Term.stepC, htc.2, hpb']
        · simp only [Term.depth]
          rw [depth_bp]
          omega
        · intro s t hss hst n n'
          simp only [Term.fl]
          cases n with
          | zero =>
            rw [reading_zero, refuse_deep]
            exact AgreeR.deepL deep_formula _
          | succ n =>
            cases n' with
            | zero =>
              rw [reading_zero, refuse_deep]
              exact AgreeR.deepR deep_formula _
            | succ n' =>
              have hbody : ∀ val : Int,
                  Agree ((reading w n c ((x, Val.int val) :: sc) body).rd (modeOf ev neg) s t)
                    ((reading w' n' (flatCtx fs) ((π.β x, Val.int val) :: mapSc π.β sc)
                      (Tb.fl π.r (π.β x :: keys (mapSc π.β sc)))).rd (modeOf ev neg) s t) :=
                fun val => by
                  obtain ⟨Tb2, hTb2, ⟨_, _, _, hAb2⟩, _⟩ :=
                    ihb ((x, .int val) :: sc) ev neg k inside (hsc' _) hbb hs.2 hdb'
                  have e : Tb2 = Tb := Except.ok.inj (hTb2.symm.trans hTb)
                  rw [e] at hAb2
                  exact hAb2 s t hss hst n n'
              cases all
              · simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
                exact Agree.bind (Agree.bind (eval_ctxA hA n n' termFuel sc s s dom hsc hbd hs.1)
                  (fun _ => Agree.rfl)) (fun vs => existsInts_agree hbody vs)
              · simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
                exact Agree.bind (Agree.bind (eval_ctxA hA n n' termFuel sc s s dom hsc hbd hs.1)
                  (fun _ => Agree.rfl)) (fun vs => forallInts_agree hbody vs)

end Talia.Ref
