import Talia.Ref.Stage2Props

/-!
# Stage S2: a property of the entry that tests an action of the entry by name

Limit first. This file covers a temporal property of the ENTRY whose body is a term of the
wider stage: bound names, states of the entry, states of a plain instance by a path (`a.n`),
primed names, and an action WITH NO PARAMETER of the entry by its name (`go`). It does not
cover a test with arguments, a test of an action of an instance (`a.go`), a read of an
invariant by name, or a formula of the owner (K3, K4).

- `primT_xp`, `isStep_xp`: "reads a step" of the reference is `Term.stepC`, also when a name
  with a path is a state of an instance.
- `reading_simA`: `reading_sim` of stage S1 for the wider names (`CopyA`).
- `entryW_okA`, `entryProp_primeA`: the walk of the owner changes no term of the wider stage.
-/

namespace Talia.Ref

/-! ## "Reads a step" for the names of the entry -/

/-- FOR A TERM OF THE WIDER STAGE whose names with a path are states, "reads a step in its own
text" (`primT` of the reference) is `Term.stepC`. `primT_x` is the case with no path. -/
theorem primT_xp (p : Project) (c : Ctx) (ok : Path → String → Bool)
    (hpath : ∀ path x, ok path x = true → path ≠ [] →
      ∃ d, lookupStatic p c.files path x = .state d) : ∀ (tm : Term) (bs : List String),
    tm.s1 ok bs = true → primT p c.files bs tm = tm.stepC c bs := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs hs
    by_cases hpe : path = []
    · subst hpe
      by_cases hm : x ∈ bs
      · cases primed <;> cases hq : findDecl c.files x <;>
          simp [primT, Term.stepC, isAct, Ctx.find, hm, hq]
      · cases primed <;> cases hq : findDecl c.files x <;>
          simp [primT, Term.stepC, isAct, lookupStatic, tmplAt, Ctx.find, hm, hq]
    · have hok : ok path x = true := by
        simp only [Term.s1, Bool.or_eq_true, Bool.and_eq_true] at hs
        rcases hs with h | h
        · exact absurd (List.isEmpty_iff.mp h.1.1) hpe
        · exact h
      obtain ⟨d, hd⟩ := hpath path x hok hpe
      have he : path.isEmpty = false := by
        cases path with
        | nil => exact absurd rfl hpe
        | cons _ _ => rfl
      simp [primT, Term.stepC, hd, he]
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
    simp only [primT, Term.stepC, ih bs hs]
  | bin op a b iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb bs hs.2]
  | ite c0 a b ihc iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, ihc bs hs.1.1, iha bs hs.1.2, ihb bs hs.2]
  | letE x v b ihv ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, ihv bs hs.1, ihb (x :: bs) hs.2]
  | range lo hi iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb bs hs.2]
  | setCons e r iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb bs hs.2]
  | quant all x dom body iha ihb =>
    intro bs hs
    simp only [Term.s1, Bool.and_eq_true] at hs
    simp only [primT, Term.stepC, iha bs hs.1, ihb (x :: bs) hs.2]

/-- A name with a path that a linked copy reads at the wider stage is a state of an
instance: an action is read with no path. -/
theorem xpath_copy {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) : ∀ path x, okX c π.oki path x = true → path ≠ [] →
      ∃ d, lookupStatic w.proj c.files path x = .state d := by
  intro path x hok hpe
  rcases okX_cases hok with h1 | h2
  · exact static_copy hc path x h1
  · exact absurd (okAct_nil h2) hpe

/-- "Is a step formula" for a term of the wider stage whose names with a path are states. -/
theorem isStep_xp (p : Project) (c : Ctx) (ok : Path → String → Bool)
    (hpath : ∀ path x, ok path x = true → path ≠ [] →
      ∃ d, lookupStatic p c.files path x = .state d)
    (hst : StaticOk2 p c.files ok) (tm : Term)
    (hs : tm.s1 ok [] = true) : isStep p c.files tm = tm.stepC c [] := by
  simp only [isStep, primT_xp p c ok hpath tm [] hs,
    namedT_g2 p c.files ok hst deepFuel tm [] hs, Bool.or_false]

/-! ## The reading of a formula of the wider stage -/

/-- THE READING OF A FORMULA OF THE WIDER STAGE AFTER THE TWO PASSES. `reading_sim` of stage
S1 for the names with the tests of actions (`okX`, `CopyA`): on a step where one read of a
step formula agrees (`AtomOk`), the formula of the context and the flat formula have one
truth in each reading. A part that reads no step is one read of a state; a primed name or
the name of an action is one step formula (`reading_ref`); a binder of a step value with its
scope is one step formula. -/
theorem reading_simA {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (h : CopyA K w w' fs c π) (s t : St) (hat : AtomOk w w' fs c s t) :
    ∀ (n n' : Nat) (tm : Term) (sc : Scope) (m : Mode), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ tm.binders → π.B z) → tm.s1 (okX c π.oki) (keys sc) = true →
      Agree ((reading w n c sc tm).rd m s t)
        ((reading w' n' (flatCtx fs) (mapSc π.β sc)
          ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))).rd m s t) := by
  have hpath := xpath_copy h.base
  have hst2 := static2_copy h.base
  have hnilF : ∀ path x, okF fs path x = true → path = [] := fun _ _ hx => okX_nil hx
  intro n
  induction n with
  | zero =>
    intro n' tm sc m _ _ _
    rw [show reading w 0 c sc tm = RF.deep from rfl, refuse_deep]
    exact AgreeR.deepL deep_formula _
  | succ n ih =>
    intro n' tm sc m hsc hb hs
    cases n' with
    | zero =>
      rw [show reading w' 0 (flatCtx fs) (mapSc π.β sc)
        ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc))) =
          RF.deep from rfl, refuse_deep]
      exact AgreeR.deepR deep_formula _
    | succ n' =>
      have ht := tr_x h tm sc hsc hb hs
      have h1 := primT_xp w.proj c _ hpath tm (keys sc) hs
      have h2 := namedT_g2 w.proj c.files _ hst2 deepFuel tm (keys sc) hs
      have h1' := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ (keys (mapSc π.β sc)) ht.1
      have h2' := namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
        (keys (mapSc π.β sc)) ht.1
      rw [ht.2] at h1'
      cases hp : tm.stepC c (keys sc) with
      | false =>
        rw [hp] at h1 h1'
        rw [reading_st w n c sc tm h1 h2, reading_st w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2']
        simp only [RF.rd]
        exact Agree.bind (eval_ctxA h n n' termFuel sc s s tm hsc hb hs) (fun _ => Agree.rfl)
      | true =>
        rw [hp] at h1 h1'
        have hwhole := whole_simA h s t hat n n' tm sc m hsc hb hs
        have hok := atomOk_g2 w.proj c.files _ hst2 tm (keys sc) hs
        have hok' := atomOk_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) _
          (keys (mapSc π.β sc)) ht.1
        cases tm with
        | int v => simp [Term.stepC] at hp
        | bool b => simp [Term.stepC] at hp
        | setNil => simp [Term.stepC] at hp
        | refuse r' => simp [Term.s1] at hs
        | unreachable r' => simp [Term.s1] at hs
        | call path x args => simp [Term.s1] at hs
        | enabled path x args => simp [Term.s1] at hs
        | ref path x primed =>
          simp only [Term.s1] at hs
          rcases ref_tr2 h.renok sc hsc path x primed hs with ⟨hq, hpr, hm, _, _⟩ | ⟨_, _, hT, _⟩
          · subst hq
            subst hpr
            simp [Term.stepC, hm] at hp
          · rw [hT] at h1' h2' hwhole ⊢
            rw [reading_ref w n c sc path x primed h1 h2,
              reading_ref w' n' (flatCtx fs) (mapSc π.β sc) [] _ primed h1' h2']
            exact hwhole
        | un op a =>
          simp only [Term.s1] at hs
          have hba : ∀ z, z ∈ a.binders → π.B z :=
            fun z hz => hb z (by simpa [Term.binders] using hz)
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          cases op with
          | not =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (ih n' a sc (swapMode m) hsc hba hs) (fun _ => Agree.rfl)
          | neg =>
            rw [reading_atomic w n c sc _ h1 h2 rfl,
              reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
            exact hwhole
        | bin op a b =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hba : ∀ z, z ∈ a.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ b.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          cases op
          case and =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (ih n' a sc m hsc hba hs.1)
              (fun x => AgreeR.cond x (ih n' b sc m hsc hbb hs.2) Agree.rfl)
          case or =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (ih n' a sc m hsc hba hs.1)
              (fun x => AgreeR.cond x Agree.rfl (ih n' b sc m hsc hbb hs.2))
          case imp =>
            simp only [reading, h1, h2, h1', h2', Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, RF.rd]
            exact Agree.bind (Agree.bind (ih n' a sc (swapMode m) hsc hba hs.1)
                (fun _ => Agree.rfl))
              (fun x => AgreeR.cond x Agree.rfl (ih n' b sc m hsc hbb hs.2))
          all_goals
            rw [reading_atomic w n c sc _ h1 h2 rfl,
              reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
            exact hwhole
        | range lo hi =>
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          rw [reading_atomic w n c sc _ h1 h2 rfl,
            reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
          exact hwhole
        | setCons e r' =>
          simp only [Term.bp, Term.fl] at h1' h2' hwhole ⊢
          rw [reading_atomic w n c sc _ h1 h2 rfl,
            reading_atomic w' n' (flatCtx fs) (mapSc π.β sc) _ h1' h2' rfl]
          exact hwhole
        | ite cnd a b =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hbc : ∀ z, z ∈ cnd.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hba : ∀ z, z ∈ a.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ b.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hc1 := primT_xp w.proj c _ hpath cnd (keys sc) hs.1.1
          have hc2 := namedT_g2 w.proj c.files _ hst2 deepFuel cnd (keys sc) hs.1.1
          have htc := tr_x h cnd sc hsc hbc hs.1.1
          have hc1' := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ (keys (mapSc π.β sc)) htc.1
          have hc2' := namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
            (keys (mapSc π.β sc)) htc.1
          rw [htc.2] at hc1'
          simp only [Term.bp, Term.fl] at h1' h2' hok' hwhole ⊢
          cases hcp : cnd.stepC c (keys sc) with
          | true =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hok, hok', Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
            refine Agree.bind (eval_ctxA h n n' termFuel sc s s cnd hsc hbc hs.1.1)
              (fun v => ?_)
            cases v with
            | bool bv =>
              cases bv
              · exact ih n' b sc m hsc hbb hs.2
              · exact ih n' a sc m hsc hba hs.1.2
            | int _ => exact AgreeR.err _ _
            | set _ => exact AgreeR.err _ _
        | letE x v b =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hbv : ∀ z, z ∈ v.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ b.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hx : π.B x := hb x (by simp [Term.binders])
          have hc1 := primT_xp w.proj c _ hpath v (keys sc) hs.1
          have hc2 := namedT_g2 w.proj c.files _ hst2 deepFuel v (keys sc) hs.1
          have htc := tr_x h v sc hsc hbv hs.1
          have hc1' := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ (keys (mapSc π.β sc)) htc.1
          have hc2' := namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
            (keys (mapSc π.β sc)) htc.1
          rw [htc.2] at hc1'
          simp only [Term.bp, Term.fl] at h1' h2' hok' hwhole ⊢
          have hsc0 : ∀ z, z ∈ keys ((x, Val.int 0) :: sc) → π.B z := fun z hz => by
            rcases List.mem_cons.mp hz with h' | h'
            · exact h' ▸ hx
            · exact hsc z h'
          have hls : letStep w'.proj (flatCtx fs).files (π.β x :: keys (mapSc π.β sc))
              ((b.bp π.β (x :: keys sc)).fl π.r (π.β x :: keys (mapSc π.β sc))) =
                letStep w.proj c.files (x :: keys sc) b :=
            letStep_trA h (fun tm bs hs0 => primT_xp w.proj c _ hpath tm bs hs0) b
              ((x, .int 0) :: sc) hsc0 hbb hs.2
          cases hcp : v.stepC c (keys sc) with
          | true =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hok, hok', Bool.true_or,
              Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            rw [hcp] at hc1 hc1'
            cases hlr : letStep w.proj c.files (x :: keys sc) b with
            | true =>
              rw [hlr] at hls
              simp only [reading, h1, h2, h1', h2', hc1, hc1', hlr, hls, hok, hok',
                Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact hwhole
            | false =>
              rw [hlr] at hls
              simp only [reading, h1, h2, h1', h2', hc1, hc1', hlr, hls, hc2, hc2', Bool.false_or,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              refine Agree.bind (eval_ctxA h n n' termFuel sc s s v hsc hbv hs.1) (fun val => ?_)
              exact ih n' b ((x, val) :: sc) m
                (fun z hz => by
                  rcases List.mem_cons.mp hz with h' | h'
                  · exact h' ▸ hx
                  · exact hsc z h')
                hbb hs.2
        | quant all x dom body =>
          simp only [Term.s1, Bool.and_eq_true] at hs
          have hbd : ∀ z, z ∈ dom.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hbb : ∀ z, z ∈ body.binders → π.B z :=
            fun z hz => hb z (by simp [Term.binders, hz])
          have hx : π.B x := hb x (by simp [Term.binders])
          have hc1 := primT_xp w.proj c _ hpath dom (keys sc) hs.1
          have hc2 := namedT_g2 w.proj c.files _ hst2 deepFuel dom (keys sc) hs.1
          have htc := tr_x h dom sc hsc hbd hs.1
          have hc1' := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ (keys (mapSc π.β sc)) htc.1
          have hc2' := namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _
            (keys (mapSc π.β sc)) htc.1
          rw [htc.2] at hc1'
          simp only [Term.bp, Term.fl] at h1' h2' hok' hwhole ⊢
          have hbody : ∀ val : Int,
              Agree ((reading w n c ((x, Val.int val) :: sc) body).rd m s t)
                ((reading w' n' (flatCtx fs) ((π.β x, Val.int val) :: mapSc π.β sc)
                  ((body.bp π.β (x :: keys sc)).fl π.r (π.β x :: keys (mapSc π.β sc)))).rd m s t) :=
            fun val => ih n' body ((x, Val.int val) :: sc) m
              (fun z hz => by
                rcases List.mem_cons.mp hz with h' | h'
                · exact h' ▸ hx
                · exact hsc z h')
              hbb hs.2
          cases hcp : dom.stepC c (keys sc) with
          | true =>
            rw [hcp] at hc1 hc1'
            simp only [reading, h1, h2, h1', h2', hc1, hc1', hok, hok', Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hwhole
          | false =>
            rw [hcp] at hc1 hc1'
            cases all
            · simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              exact Agree.bind (Agree.bind (eval_ctxA h n n' termFuel sc s s dom hsc hbd hs.1)
                (fun _ => Agree.rfl)) (fun vs => existsInts_agree hbody vs)
            · simp only [reading, h1, h2, h1', h2', hc1, hc1', hc2, hc2', Bool.not_true,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, RF.rd]
              exact Agree.bind (Agree.bind (eval_ctxA h n n' termFuel sc s s dom hsc hbd hs.1)
                (fun _ => Agree.rfl)) (fun vs => forallInts_agree hbody vs)

/-! ## The frame of a step invariant whose body tests an action -/

/-- THE FRAME OF A STEP INVARIANT OF A COPY WHOSE BODY IS A TERM OF THE WIDER STAGE THAT READS A
STEP (`step_invariant_copy` with the tests of actions: `ng { !go }`, `isgo { go }`). The
reference reads the invariant as its declaration, "the copy is unchanged, or P", with the frame
of the copy; the flat module holds `unchanged || P'` with the frame of the whole model. The
two framed readings agree on each step: when the copy is unchanged both are true; when the copy
changed both read `P`, and the readings of `P` agree (`reading_simA`: a test of an action is one
step formula with the frame of its context on each side). -/
theorem step_invariant_copyA {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : CopyA K w w' fs c π) (a : String) (hpath : c.path = [(a, none)])
    (hi : c.insts = []) (hne : c.states ≠ [])
    (hstates : ∀ d, d ∈ c.states → okS c [] d.name = true) (pr pr' : Property)
    (hb : ∀ z, z ∈ pr.body.binders → π.B z) (hs : pr.body.s1 (okX c π.oki) [] = true)
    (hp : pr.body.stepC c [] = true)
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
    have ht : ((pr.body.bp π.β []).fl π.r []).s1 (okF fs) [] = true ∧
        ((pr.body.bp π.β []).fl π.r []).stepC (flatCtx fs) [] = pr.body.stepC c [] :=
      tr_x hc pr.body [] hnil hb hs
    have hnilF : ∀ path x, okF fs path x = true → path = [] := fun _ _ h => okX_nil h
    have hstepR : isStep w.proj c.files pr.body = true := by
      rw [isStep_xp w.proj c _ (xpath_copy hc.base) (static2_copy hc.base) pr.body hs, hp]
    have hfl0 : ∀ x, fl2 c.path x = flatName a x := fun x => by rw [hpath]; rfl
    have hsU0 : (unchOf (c.states.map (fun d => flatName a d.name))).s1
        (okS (flatCtx fs)) [] = true :=
      unch_s1 _ _ (fun y hy => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
        obtain ⟨d', hd', hdk⟩ := hc.base.stateq d.name (hstates d hd)
        rw [hfl0] at hd'
        simp [okS, hd'])
    have hsUx : (unchOf (c.states.map (fun d => flatName a d.name))).s1 (okF fs) [] = true :=
      s1_wideX (s1_wide hsU0)
    have hys : c.states.map (fun d => flatName a d.name) ≠ [] := fun h =>
      hne (List.map_eq_nil_iff.mp h)
    have hsF : (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        ((pr.body.bp π.β []).fl π.r [])).s1 (okF fs) [] = true := by
      simp only [Term.s1, hsUx, ht.1, Bool.and_self]
    have g1 := primT_x w'.proj (flatCtx fs) (okF fs) hnilF _ [] hsF
    have g2 := namedT_g2 w'.proj (flatCtx fs).files (okF fs) (static2_own _ _) deepFuel _ [] hsF
    rw [show (Term.bin .or (unchOf (c.states.map (fun d => flatName a d.name)))
        ((pr.body.bp π.β []).fl π.r [])).stepC (flatCtx fs) [] = true from by
      simp only [Term.stepC, unch_stepC _ _ _ hys, Bool.true_or]] at g1
    have hstepF : isStep w'.proj (flatCtx fs).files pr'.body = true := by
      rw [hpr']
      simp only [isStep, g1, Bool.true_or]
    have hoR : formulaT w.proj c.files pr.body = false := by
      simp only [formulaT, namedT_g2 w.proj c.files _ (static2_copy hc.base) deepFuel pr.body [] hs,
        Bool.false_and]
    have hoF : formulaT w'.proj (flatCtx fs).files pr'.body = false := by
      rw [hpr']
      simp only [formulaT, g2, Bool.false_and]
    rw [declared_step w n c pr hstepR hoR, declared_step w' n' (flatCtx fs) pr' hstepF hoF, hpr']
    simp only [RF.rd]
    have hp0 : c.path ≠ [] := by rw [hpath]; simp
    rcases frame_copy w c s hp0 hc.base.nomaps hi hss n with h1 | ⟨e, he, h1⟩
    · rcases frame_copy w c t hp0 hc.base.nomaps hi hst n with h2 | ⟨e, he, h2⟩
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
          · have hflat : ∀ y, y ∈ c.states.map (fun d => flatName a d.name) →
                FlatSlot w' fs s t y := fun y hy => by
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
              obtain ⟨d', hd', hdk⟩ := hc.base.stateq d.name (hstates d hd)
              obtain ⟨i, hi1, hi2⟩ := hss d hd
              obtain ⟨j, hj1, hj2⟩ := hst d hd
              have hij : j = i := by
                rw [hi1] at hj1
                exact (Option.some.inj hj1).symm
              subst hij
              have hsl := hc.base.slot d.name (hstates d hd)
              rw [hfl0] at hd' hsl
              exact ⟨d', j, hd', hsl.trans hi1, hi2, hj2,
                (by obtain ⟨d0, hd0⟩ := okS_state (hstates d hd)
                    rw [hdk d0 hd0]
                    exact hc.base.nobool hp0 _ _ hd0)⟩
            have hall : (c.states.map (fun d => flatName a d.name)).all
                (fun y => slotGet w'.lay ([], y) t == slotGet w'.lay ([], y) s) =
                decide (fv w c t = fv w c s) := by
              have hg : ∀ (u : St) (d : StateDecl), d ∈ c.states →
                  slotGet w'.lay ([], flatName a d.name) u = slotGet w.lay (c.path, d.name) u :=
                fun u d hd => by
                  have hsl := hc.base.slot d.name (hstates d hd)
                  rw [hfl0] at hsl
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
                  (reading_simA hc s t
                    (atomOk_copy w w' fs c s t hp0 hc.base.nomaps hi hss hst hfv)
                    n n' pr.body [] .framed hnil hb hs)
              · rw [readStep_changed_err .framed hts (e := e) (by rw [hU]; rfl)]
                exact AgreeR.deepR he _
      · rw [h1, h2]
        exact AgreeR.deepL he _
    · rw [h1]
      exact AgreeR.deepL he _

/-! ## The walk of the owner on a term of the wider stage -/

/-- An action of a file is no property of the file: the names of the file are distinct. -/
theorem action_not_prop (f : File) (hn : f.allNames.Nodup) (x : String)
    (hx : x ∈ f.actions.map (·.name)) : x ∉ f.props.map (·.name) := by
  have h1 := nodup_left _ _ (nodup_left _ _ hn)
  have h2 := List.nodup_append.mp h1
  intro hp
  exact h2.2.2 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
    x hp rfl

/-- A state or an action with no parameter of the flat file is no framed step invariant of an
instance and no formula of the owner: the names of the flat file are distinct. -/
theorem entryW_okA {p : Project} {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) :
    ∀ path x, okF [flatOf true {} p e plans] path x = true →
      (entryW plans e).names.contains x = false ∧
        (entryW plans e).formulas.lookup x = none := by
  intro path x hx
  rcases okX_cases hx with h1 | h2
  · exact (entryW_ok hfN path x (okW_none h1)).2
  · have hp := okAct_nil h2
    subst hp
    obtain ⟨a, ha, _⟩ := okAct_action h2
    obtain ⟨ham, han⟩ := find_action (flatOf true {} p e plans) x a ha
    have hnp := action_not_prop _ hfN x (List.mem_map.mpr ⟨a, ham, han⟩)
    rw [flat_prop_names] at hnp
    refine ⟨?_, lookup_absent _ x (fun kv hkv hkx => ?_)⟩
    · cases hc : (entryW plans e).names.contains x with
      | false => rfl
      | true =>
        exact absurd (List.mem_append_right _ (entryW_names plans e x (by simpa using hc))) hnp
    · exact hnp (List.mem_append_left _ (hkx ▸ entryW_formulas plans e kv hkv))

/-- THE FLAT PROPERTY OF A TEMPORAL PROPERTY OF THE ENTRY whose body and goal are terms of the
wider stage (states, primed names, tests of actions of the entry by name): the property after
the rename of the owner. The walk of the owner changes nothing: the entry reads its step over
the whole model, and an action is no framed step invariant and no formula. -/
theorem entryProp_primeA {p : Project} {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) (pr : Property) (sh : TShape)
    (hk : pr.kind = .temporal sh)
    (hs : (entryPropS plans pr).body.s1 (okF [flatOf true {} p e plans]) [] = true)
    (hgs : (entryPropS plans pr).goal.s1 (okF [flatOf true {} p e plans]) [] = true) :
    entryProp plans e pr = entryPropS plans pr := by
  have hf : 0 < twFuel := by
    unfold twFuel
    omega
  have hok := entryW_okA (p := p) (e := e) (plans := plans) hfN
  have hb := fun ev neg => tw_owner (entryW plans e) rfl _ hok (entryPropS plans pr).body
    (twFuel + (entryPropS plans pr).body.depth) [] [] ev neg hs (Nat.lt_add_of_pos_left hf)
  have hg := fun ev neg => tw_owner (entryW plans e) rfl _ hok (entryPropS plans pr).goal
    (twFuel + (entryPropS plans pr).goal.depth) [] [] ev neg hgs (Nat.lt_add_of_pos_left hf)
  have h : twProp (entryW plans e) (entryPropS plans pr) = entryPropS plans pr := by
    unfold twProp
    split
    · dsimp only
      rw [hb, hg]
    · rfl
  unfold entryProp
  split
  · rfl
  · split
    · exact h
    · rename_i heq
      rw [hk] at heq
      cases heq
    · rfl

end Talia.Ref
