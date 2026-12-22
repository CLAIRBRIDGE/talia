import Talia.Ref.DepthS1

/-!
# Stage S1: no run ends at the depth bound, and the theorem on `check`

`depthS1` is the decidable check. `model_nd`: under the checks of the stage and `depthS1`,
`checkModel` of the project and of the flat project are no failures for depth. `range_nd`:
the job "types and ranges" has no verdict `depth` on either side. `prop_copy_nd`,
`prop_entry_nd`: no property that passes `propS1` has the verdict `depth` on either side
(`s1_no_depth` joins the three). `s1_jobs` is then the theorem on
`check` with `depthS1` in the place of the hypothesis on the two runs.
-/

namespace Talia.Ref

/-! ## The check -/

/-- The room that the check keeps above the depth of a term: the levels of a read of a state
(4), of `declared` and `reading` (2), and of `unchanged ||` in the flat module (1), with one
to spare. -/
def depthSlack : Nat := 8

/-- A term is not deep: its depth, the count `k` of the states of the model (the chain of
`unchanged` in the flat module has one level for each state of a module) and the room
`depthSlack` are together at most the two depth bounds. -/
def termOk (k : Nat) (t : Term) : Bool :=
  decide (t.depth + k + depthSlack ≤ deepFuel) && decide (t.depth + k + depthSlack ≤ termFuel)

/-- The check on the terms of one file: each term of an action, of `init`, of the `step`
block and of a range is less deep than `termFuel`; each property is not deep (`termOk`). -/
def fileDepthOk (k : Nat) (f : File) : Bool :=
  f.actions.all (fun a => stmtsDepthOk termFuel a.body) &&
    stmtsDepthOk termFuel (f.init.getD []) && stmtsDepthOk termFuel (f.step.getD []) &&
    f.states.all (fun d =>
      match d.range with
      | none => true
      | some rg => decide (rg.1.depth < termFuel) && decide (rg.2.depth < termFuel)) &&
    f.props.all (fun pr => termOk k pr.body && termOk k pr.goal)

/-- THE STATIC DEPTH BOUND of stage S1, a decidable check on the project and its plans: the
terms of the entry and of each module are not deep (`fileDepthOk`, with the count of the
states of the model); the cost table of the actions passes its check (`tableOk`: no action
calls itself through a chain of calls, and the table bounds the need of each body); the
`step` block of the entry needs at most `deepFuel`. -/
def depthS1 (e : File) (plans : List Plan) : Bool :=
  fileDepthOk (layS1 e plans).length e &&
    plans.all (fun pl => fileDepthOk (layS1 e plans).length pl.file) &&
    tableOk (costOf (costTable e plans)) (actTable e plans) &&
    decide (sNeed (costOf (costTable e plans)) none (e.step.getD []) ≤ deepFuel)

/-- What `termOk` says, in numbers. -/
theorem termOk_le {k : Nat} {t : Term} (h : termOk k t = true) :
    t.depth + k + depthSlack ≤ 100000 := by
  simp only [termOk, deepFuel, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- What `fileDepthOk` says. -/
theorem fileDepthOk_parts {k : Nat} {f : File} (h : fileDepthOk k f = true) :
    (∀ a, a ∈ f.actions → stmtsDepthOk termFuel a.body = true) ∧
      stmtsDepthOk termFuel (f.init.getD []) = true ∧
      stmtsDepthOk termFuel (f.step.getD []) = true ∧
      (∀ d, d ∈ f.states → ∀ rg, d.range = some rg →
        rg.1.depth < termFuel ∧ rg.2.depth < termFuel) ∧
      (∀ pr, pr ∈ f.props → termOk k pr.body = true ∧ termOk k pr.goal = true) := by
  simp only [fileDepthOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun d hd rg hr => ?_, h5⟩
  have h := h4 d hd
  rw [hr] at h
  simpa using h

/-- The parts of `depthS1`. -/
theorem depthS1_parts {e : File} {plans : List Plan} (h : depthS1 e plans = true) :
    fileDepthOk (layS1 e plans).length e = true ∧
      (∀ pl, pl ∈ plans → fileDepthOk (layS1 e plans).length pl.file = true) ∧
      (∀ kb, kb ∈ actTable e plans →
        sNeed (costOf (costTable e plans)) kb.1.1 kb.2 ≤ costOf (costTable e plans) kb.1 ∧
          stmtsDepthOk termFuel kb.2 = true) ∧
      sNeed (costOf (costTable e plans)) none (e.step.getD []) ≤ deepFuel := by
  simp only [depthS1, tableOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun kb hkb => ⟨h3 kb hkb, ?_⟩, h4⟩
  simp only [actTable, List.mem_append, List.mem_map, List.mem_flatMap] at hkb
  rcases hkb with ⟨a, ha, rfl⟩ | ⟨pl, hpl, a, ha, rfl⟩
  · exact (fileDepthOk_parts h1).1 a ha
  · exact (fileDepthOk_parts (h2 pl hpl)).1 a ha

/-! ## The initial state and the steps -/

/-- The writes of one step are applied with no failure for depth. -/
theorem applyLoop_nd (lay : Layout) : ∀ (ws : List (IPath × String × Int)) (t : St)
    (done : List Nat), NoDeep (applyLoop lay ws t done)
  | [], _, _ => NoDeep.ok _
  | wr :: rest, t, done => by
    simp only [applyLoop]
    split
    · split
      · nd_leaf
      · split
        · nd_leaf
        · exact applyLoop_nd lay rest _ _
    · nd_leaf

/-- The steps from a state are no failure for depth when the statements run with none. -/
theorem succFrom_nd (w : World) (c : Ctx) (sc : Scope) (stmts : List Stmt) (s : St)
    (hex : NoDeep (exec w deepFuel c sc stmts s {})) : NoDeep (succFrom w c sc stmts s) := by
  unfold succFrom
  exact NoDeep.bind hex (fun ps _ => NoDeep.bind
    (mapM_nd _ _ (fun q _ => NoDeep.bind (applyLoop_nd _ _ _ _) (fun _ _ => NoDeep.ok _)))
    (fun _ _ => NoDeep.ok _))

/-- `NoDeep` passes through `foldlM`. -/
theorem foldlM_nd {α β : Type} (step : β → α → Res β) (h : ∀ acc a, NoDeep (step acc a)) :
    ∀ (l : List α) (acc : β), NoDeep (l.foldlM step acc)
  | [], acc => by
    simp only [List.foldlM_nil]
    exact NoDeep.ok _
  | a :: l, acc => by
    simp only [List.foldlM_cons]
    exact NoDeep.bind (h acc a) (fun b _ => foldlM_nd step h l b)

/-- The writes of an `init` are read with no failure for depth. -/
theorem initWrites_nd (c : Ctx) : NoDeep (initWrites c) := by
  unfold initWrites
  split
  · nd_leaf
  · refine foldlM_nd _ (fun acc st => ?_) _ _
    split <;> nd_leaf
  · nd_leaf

/-- The initial value of a state is no failure for depth, in a safe context whose `init`
writes terms of the stage that are not deep. -/
theorem valInit_nd {w : World} {c : Ctx} {ok : Path → String → Bool} (hsafe : SafeCtx w c ok)
    (hW : ∀ ws, initWrites c = .ok ws → ∀ wr, wr ∈ ws →
      wr.2.s1 ok [] = true ∧ wr.2.depth < termFuel)
    (sl : IPath × String) (x : String) : NoDeep (valInit w c sl x) := by
  unfold valInit
  refine NoDeep.bind (initWrites_nd c) (fun ws hws => ?_)
  cases hl : ws.lookup x with
  | none =>
    simp only [valOf]
    nd_leaf
  | some tm =>
    obtain ⟨h1, h2⟩ := hW ws hws (x, tm) (lookup_mem ws x tm hl)
    simp only [valOf]
    exact NoDeep.bind
      (eval_nd (hsafe.reads deepFuel (by unfold deepFuel; omega)) #[] #[] tm termFuel [] h2 h1)
      (fun v _ => encodeVal_nd _ v)

/-- The initial state is no failure for depth when the initial value of each state of each
context is none. -/
theorem initState_nd (w : World) (cs : List Ctx)
    (hcs : allCtxs w 64 (entryCtx w.proj) = pure cs)
    (h : ∀ c, c ∈ cs → ∀ sl x, NoDeep (valInit w c sl x)) : NoDeep (initState w) := by
  rw [initState_eq, hcs]
  simp only [pure_bind]
  refine NoDeep.bind (mapM_nd _ _ (fun sl _ => ?_)) (fun _ _ => NoDeep.ok _)
  unfold slotInit
  split
  · nd_leaf
  · rename_i c hc
    exact h c (List.mem_of_find?_eq_some hc) sl sl.2

/-- A write of a list of `next` blocks whose terms are not deep is not deep. -/
theorem next_depth (b : Nat) : ∀ (stmts : List Stmt) (w : String × Term),
    allNext stmts = true → stmtsDepthOk b stmts = true → w ∈ nextWrites stmts → w.2.depth < b
  | [], w, _, _, hw => by simp [nextWrites] at hw
  | st :: rest, w, h, hd, hw => by
    cases st with
    | next ws =>
      simp only [allNext] at h
      simp only [stmtsDepthOk, stmtDepthOk, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hd
      simp only [nextWrites, List.mem_append] at hw
      rcases hw with hw | hw
      · exact hd.1 w hw
      · exact next_depth b rest w h hd.2 hw
    | _ => simp [allNext] at h

/-- The writes of the `init` of a context of the reference are terms of the stage that are
not deep. -/
theorem initW_facts (c : Ctx) (oki : Path → String → Bool) (f : File) (hcf : c.files = [f])
    (hI : initS1 c oki f = true) (hd : stmtsDepthOk termFuel (f.init.getD []) = true) :
    ∀ ws, initWrites c = .ok ws → ∀ wr, wr ∈ ws →
      wr.2.s1 (okW c oki) [] = true ∧ wr.2.depth < termFuel := by
  obtain ⟨hall, hok⟩ := initS1_facts hI
  intro ws hws wr hwr
  cases hi : f.init with
  | none =>
    obtain ⟨er, her⟩ := initWrites_none c f hcf hi
    rw [her] at hws
    cases hws
  | some stmts =>
    rw [hi] at hall hok hd
    simp only [Option.getD_some] at hall hok hd
    have h1 := initWrites_some c f stmts hcf hi hall
    rw [h1] at hws
    cases hws
    exact ⟨(hok wr hwr).2, next_depth termFuel stmts wr hall hd hwr⟩

/-- The writes of the `init` of the flat module are terms of the stage of the flat module
that are not deep. -/
theorem flatW_facts {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (hI : stageInit e plans = true)
    (hDe : stmtsDepthOk termFuel (e.init.getD []) = true)
    (hDp : ∀ pl, pl ∈ plans → stmtsDepthOk termFuel (pl.file.init.getD []) = true) :
    ∀ ws, initWrites (flatCtx [flatOf true {} p e plans]) = .ok ws → ∀ wr, wr ∈ ws →
      wr.2.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧ wr.2.depth < termFuel := by
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan)
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hI' := hI
  simp only [stageInit, Bool.and_eq_true, List.all_eq_true] at hI'
  obtain ⟨hIe, hIp⟩ := hI'
  intro ws hws wr hwr
  rcases flat_initWrites p e plans (fun pl hpl => (hS'.1.2 pl hpl).1.1.1) hI with h | ⟨⟨er, her⟩, _⟩
  · rw [h] at hws
    cases hws
    have himg : ∀ (c : Ctx) (π : Pass) (f : File), Known e plans c π →
        (∀ z, z ∈ f.binders → π.B z) → initS1 c π.oki f = true →
        stmtsDepthOk termFuel (f.init.getD []) = true → wr ∈ imgW π f →
        wr.2.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧
          wr.2.depth < termFuel := by
      intro c π f hk hB hIf hdf hm
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hall, hok⟩ := initS1_facts hIf
      have hb : ∀ z, z ∈ w0.2.binders → π.B z :=
        fun z hz => hB z (init_binders f z (next_binders _ w0 hall hw0 z hz))
      refine ⟨(tr_s1 (hcopy c π hk) w0.2 [] (fun z hz => by simp [keys] at hz) hb
        (hok w0 hw0).2).1, ?_⟩
      show ((w0.2.bp π.β []).fl π.r []).depth < termFuel
      rw [depth_fl π.r (known_ren hk), depth_bp]
      exact next_depth termFuel _ w0 hall hdf hw0
    simp only [flatW, List.mem_append, List.mem_flatMap] at hwr
    rcases hwr with hwr | ⟨pl, hpl, hwr⟩
    · exact himg _ _ e (Or.inl ⟨rfl, rfl⟩) (fun z hz => hz) hIe hDe hwr
    · exact himg _ _ pl.file (Or.inr ⟨pl, hpl, rfl, rfl⟩) (fun z hz => hz) (hIp pl hpl)
        (hDp pl hpl) hwr
  · rw [her] at hws
    cases hws

/-! ## The model -/

/-- THE MODEL DOES NOT END AT THE DEPTH BOUND, ON EITHER SIDE. For a project that `flatten`
accepts and that passes the checks of the stage on the model (`stageS1Full`) and the static
depth bound (`depthS1`): `checkModel` of the project and `checkModel` of the flat project are
no failures for depth, for each budget. -/
theorem model_nd {p q : Project} (h : flatten p = .ok q) {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hq : q = { files := [flatOf true {} p e plans], entry := e.name })
    (hF : stageS1Full e plans = true) (hD : depthS1 e plans = true) (budget : Nat) :
    NoDeep (checkModel p budget) ∧ NoDeep (checkModel q budget) := by
  have hu := flatten_uses h he
  subst hq
  simp only [stageS1Full, Bool.and_eq_true] at hF
  obtain ⟨⟨hS, hI⟩, hSt⟩ := hF
  have hclp := closure_entry he hplan hu
  have hclq := closure_flat p e plans
  have hEp : entryCtx p = entryCtxOf e := by
    simp only [entryCtx, hclp]
    rfl
  have hEq : entryCtx { files := [flatOf true {} p e plans], entry := e.name } =
      flatCtx [flatOf true {} p e plans] := by
    simp only [entryCtx, hclq]
    rfl
  obtain ⟨hDe, hDp, hTab, hStep⟩ := depthS1_parts hD
  have hI' := hI
  simp only [stageInit, Bool.and_eq_true, List.all_eq_true] at hI'
  obtain ⟨hIe, hIp⟩ := hI'
  have hstage : ∀ stmts, e.step = some stmts →
      stmtsS1 (okW (entryCtxOf e) (entryOki plans)) (entryOkc e plans) [] stmts = true ∧
        stmtsDepthOk termFuel stmts = true ∧
        sNeed (costOf (costTable e plans)) none stmts ≤ deepFuel := by
    intro stmts hst
    refine ⟨by simpa [stageStep, hst] using hSt, ?_, ?_⟩
    · have h3 := (fileDepthOk_parts hDe).2.2.1
      rw [hst] at h3
      exact h3
    · have h3 := hStep
      rw [hst] at h3
      exact h3
  constructor
  · cases hr : projectRefusals p with
    | cons r rest =>
      simp only [checkModel, hr]
      nd_leaf
    | nil =>
      simp only [checkModel, hr, pure_bind, layout_ref he hplan hu hS, stepBlock_one p e hclp]
      have hinit : NoDeep (initState (refWorld p e plans)) := by
        refine initState_nd _ _ (allCtxs_ref he hplan hu hS (layS1 e plans)) (fun c hc sl x => ?_)
        rcases List.mem_cons.mp hc with rfl | hc
        · exact valInit_nd (known_safe hplan hn hS (Or.inl ⟨rfl, rfl⟩))
            (initW_facts (entryCtxOf e) (entryOki plans) e rfl hIe (fileDepthOk_parts hDe).2.1)
            sl x
        · obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hc
          exact valInit_nd (known_safe hplan hn hS (Or.inr ⟨pl, hpl, rfl, rfl⟩))
            (initW_facts (copyCtx e pl) (fun _ _ => false) pl.file rfl (hIp pl hpl)
              (fileDepthOk_parts (hDp pl hpl)).2.1) sl x
      refine NoDeep.bind hinit (fun s0 _ => ?_)
      cases hst : e.step with
      | none => nd_leaf
      | some stmts =>
        obtain ⟨h1, h2, h3⟩ := hstage stmts hst
        simp only [pure_bind]
        refine NoDeep.bind (explore_nd _ _ _ (fun s => ?_)) (fun g _ => NoDeep.ok _)
        rw [succOf_plain { proj := p, lay := layS1 e plans } _ _ (noConstraint_ref hplan hclp)]
        show NoDeep (succFrom (refWorld p e plans) (entryCtx p) [] stmts s)
        rw [hEp]
        exact succFrom_nd _ _ _ _ _ (exec_nd_ref hplan hn hS _ hTab deepFuel (entryCtxOf e)
          (entryPass e plans) (Or.inl ⟨rfl, rfl⟩) stmts [] s {} h1 h2 h3)
  · cases hr : projectRefusals { files := [flatOf true {} p e plans], entry := e.name } with
    | cons r rest =>
      simp only [checkModel, hr]
      nd_leaf
    | nil =>
      simp only [checkModel, hr, pure_bind, layout_flat p e plans, stepBlock_one _ _ hclq]
      have hinit : NoDeep (initState (flatWorld p e plans)) := by
        refine initState_nd _ _ (allCtxs_flat p e plans _) (fun c hc sl x => ?_)
        rw [List.mem_singleton.mp hc]
        exact valInit_nd (safe_own _ _ rfl (Or.inl rfl))
          (flatW_facts hplan hn hS hI (fileDepthOk_parts hDe).2.1
            (fun pl hpl => (fileDepthOk_parts (hDp pl hpl)).2.1)) sl x
      refine NoDeep.bind hinit (fun s0 _ => ?_)
      have hFs : (flatOf true {} p e plans).step =
          e.step.map (flStmts (entryPass e plans).r []) := rfl
      rw [hFs]
      cases hst : e.step with
      | none => nd_leaf
      | some stmts =>
        obtain ⟨h1, h2, h3⟩ := hstage stmts hst
        simp only [Option.map_some, pure_bind]
        refine NoDeep.bind (explore_nd _ _ _ (fun s => ?_)) (fun g _ => NoDeep.ok _)
        erw [succOf_plain (flatWorld p e plans) _ _ (noConstraint_flat p e plans)]
        show NoDeep (succFrom (flatWorld p e plans)
          (entryCtx { files := [flatOf true {} p e plans], entry := e.name }) [] _ s)
        rw [hEq]
        have hx := exec_nd_flat hplan hn hS _ hTab deepFuel (entryCtxOf e) (entryPass e plans)
          (Or.inl ⟨rfl, rfl⟩) stmts [] s {} (fun z hz => by simp [keys] at hz)
          (fun z hz => binders_step e stmts hst z hz) h1 h2 h3
        rw [show (entryPass e plans).β = id from rfl, bpStmts_id] at hx
        exact succFrom_nd _ _ _ _ _ hx

/-! ## The job "types and ranges" -/

/-- The verdict of a failure that is no failure for depth is no verdict `depth`. -/
theorem refusal_nd {e : String} (h : e ∉ deepMsgs) : (refusal e).isDepth = false := by
  unfold refusal
  split
  · rename_i hc
    exact absurd (by simpa using hc) h
  · rfl

/-- The job "types and ranges" over plain copies has no verdict `depth` when no bound of a
range is a failure for depth. -/
theorem rangeVerdict_nd (m : Model) (cs : List Ctx) (hm : ∀ c, c ∈ cs → c.maps = none)
    (h : ∀ c, c ∈ cs → ∀ d, d ∈ c.states → ∀ lo hi, d.range = some (lo, hi) →
      NoDeep (eval .scopeFirst (decls m.w deepFuel c) termFuel [] #[] #[] lo) ∧
        NoDeep (eval .scopeFirst (decls m.w deepFuel c) termFuel [] #[] #[] hi)) :
    (rangeVerdict m cs).isDepth = false := by
  unfold rangeVerdict
  dsimp only
  split
  · split <;> rfl
  · rfl
  · rename_i e heq
    refine refusal_nd (allM_nd _ _ (fun c hc => ?_) e heq)
    split
    · exact NoDeep.ok _
    · refine allM_nd _ _ (fun d hd => ?_)
      split
      · exact NoDeep.ok _
      · rename_i lo hi hr
        obtain ⟨h1, h2⟩ := h c hc d hd lo hi hr
        refine NoDeep.bind (NoDeep.bind h1 (fun v _ => asInt_nd v)) (fun l _ =>
          NoDeep.bind (NoDeep.bind h2 (fun v _ => asInt_nd v)) (fun hh _ => ?_))
        refine allM_nd _ _ (fun s _ => NoDeep.bind ?_ (fun _ _ => NoDeep.ok _))
        rw [show deepFuel = 99999 + 1 from rfl, curState_plain _ 99999 c d.name s (hm c hc)]
        exact slotRead_nd _ _ _

/-- THE JOB "TYPES AND RANGES" HAS NO VERDICT `depth`, ON EITHER SIDE: for two related models
of a project of stage S1 whose range bounds pass `stageRange`, under the static depth bound. -/
theorem range_nd {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (hR : stageRange e plans = true) (hD : depthS1 e plans = true) {m m' : Model}
    (hm : ModelRel p e plans m m') :
    (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e))).isDepth = false ∧
      (rangeVerdict m' [flatCtx [flatOf true {} p e plans]]).isDepth = false := by
  obtain ⟨hw, hw', _, _⟩ := hm
  obtain ⟨hDe, hDp, _, _⟩ := depthS1_parts hD
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan)
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hR' := hR
  simp only [stageRange, Bool.and_eq_true, List.all_eq_true] at hR'
  obtain ⟨hRe, hRp⟩ := hR'
  have h4 : 4 ≤ deepFuel := by unfold deepFuel; omega
  have hfile : ∀ (c : Ctx) (π : Pass) (f : File), Known e plans c π →
      rangeS1 c π.oki f = true → fileDepthOk (layS1 e plans).length f = true →
      ∀ d, d ∈ f.states → ∀ lo hi, d.range = some (lo, hi) →
        (NoDeep (eval .scopeFirst (decls (refWorld p e plans) deepFuel c) termFuel [] #[] #[] lo) ∧
          NoDeep (eval .scopeFirst (decls (refWorld p e plans) deepFuel c) termFuel [] #[] #[] hi)) ∧
        (NoDeep (eval .scopeFirst
            (decls (flatWorld p e plans) deepFuel (flatCtx [flatOf true {} p e plans])) termFuel []
            #[] #[] ((lo.bp π.β []).fl π.r [])) ∧
          NoDeep (eval .scopeFirst
            (decls (flatWorld p e plans) deepFuel (flatCtx [flatOf true {} p e plans])) termFuel []
            #[] #[] ((hi.bp π.β []).fl π.r []))) := by
    intro c π f hk hRf hDf d hd lo hi hr
    obtain ⟨s1, s2, b1, b2⟩ := rangeS1_facts hRf d hd (lo, hi) hr
    obtain ⟨d1, d2⟩ := (fileDepthOk_parts hDf).2.2.2.1 d hd (lo, hi) hr
    have b1' : lo.binders = [] := b1
    have b2' : hi.binders = [] := b2
    have hsafe := known_safe hplan hn hS hk
    have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
    have h3 : 3 ≤ deepFuel := Nat.le_trans (by decide) h4
    exact ⟨⟨eval_nd (hsafe.reads deepFuel h4) #[] #[] lo termFuel [] d1 s1,
        eval_nd (hsafe.reads deepFuel h4) #[] #[] hi termFuel [] d2 s2⟩,
      ⟨eval_nd_flat (hcopy c π hk) (known_ren hk) deepFuel h3 lo [] hnil
          (fun z hz => by rw [b1'] at hz; simp at hz) s1 d1 #[] #[],
        eval_nd_flat (hcopy c π hk) (known_ren hk) deepFuel h3 hi [] hnil
          (fun z hz => by rw [b2'] at hz; simp at hz) s2 d2 #[] #[]⟩⟩
  constructor
  · refine rangeVerdict_nd m _ (fun c hc => ?_) (fun c hc d hd lo hi hr => ?_)
    · rcases List.mem_cons.mp hc with rfl | hc
      · rfl
      · obtain ⟨pl, _, rfl⟩ := List.mem_map.mp hc
        rfl
    · rw [hw]
      rcases List.mem_cons.mp hc with rfl | hc
      · have hd' : d ∈ e.states := by simpa [Ctx.states, entryCtxOf, Ctx.files] using hd
        exact (hfile _ _ e (Or.inl ⟨rfl, rfl⟩) hRe hDe d hd' lo hi hr).1
      · obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hc
        have hd' : d ∈ pl.file.states := by simpa [Ctx.states, copyCtx, Ctx.files] using hd
        exact (hfile _ _ pl.file (Or.inr ⟨pl, hpl, rfl, rfl⟩) (hRp pl hpl) (hDp pl hpl) d hd'
          lo hi hr).1
  · refine rangeVerdict_nd m' _ (fun c hc => by rw [List.mem_singleton.mp hc]; rfl)
      (fun c hc d hd lo hi hr => ?_)
    have hc' := List.mem_singleton.mp hc
    subst hc'
    rw [hw']
    have hd' : d ∈ (flatOf true {} p e plans).states := by
      simpa [Ctx.states, flatCtx, Ctx.files] using hd
    rw [flat_states p e plans (fun pl hpl => (hS'.1.2 pl hpl).1.1.1)] at hd'
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hd'
    have hflat : ∀ (c0 : Ctx) (π : Pass) (f : File), Known e plans c0 π →
        rangeS1 c0 π.oki f = true → fileDepthOk (layS1 e plans).length f = true →
        ∀ d0, d0 ∈ f.states → flatState c0 π d0 = d →
        NoDeep (eval .scopeFirst
            (decls (flatWorld p e plans) deepFuel (flatCtx [flatOf true {} p e plans])) termFuel []
            #[] #[] lo) ∧
          NoDeep (eval .scopeFirst
            (decls (flatWorld p e plans) deepFuel (flatCtx [flatOf true {} p e plans])) termFuel []
            #[] #[] hi) := by
      intro c0 π f hk hRf hDf d0 hd0 hfd
      rw [← hfd] at hr
      cases hr0 : d0.range with
      | none => simp [flatState, rangeOf, hr0] at hr
      | some rg =>
        obtain ⟨lo0, hi0⟩ := rg
        simp only [flatState, rangeOf, hr0, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact (hfile c0 π f hk hRf hDf d0 hd0 lo0 hi0 hr0).2
    rcases hd' with ⟨d0, hd0, hfd⟩ | ⟨pl, hpl, d0, hd0, hfd⟩
    · exact hflat _ _ e (Or.inl ⟨rfl, rfl⟩) hRe hDe d0 hd0 hfd
    · exact hflat _ _ pl.file (Or.inr ⟨pl, hpl, rfl, rfl⟩) (hRp pl hpl) (hDp pl hpl) d0 hd0 hfd

/-! ## The properties -/

/-- THE VERDICT OF A PROPERTY IS NOT `depth`, in a safe context with the bound `N` on its
reads: the body and the goal are terms of the stage, and each is at most `N + 2` levels below
the depth bounds. -/
theorem propVerdict_ndN (m : Model) (c : Ctx) (ok : Path → String → Bool) (N : Nat)
    (hsafe : SafeN m.w c ok N) (pr : Property) (hb : pr.body.s1 ok [] = true)
    (hg : pr.goal.s1 ok [] = true) (hdb : pr.body.depth + N + 2 ≤ 100000)
    (hdg : pr.goal.depth + N + 2 ≤ 100000) : (propVerdictR m c pr).isDepth = false := by
  have hT : termFuel = 100000 := rfl
  have h4 := hsafe.four
  unfold propVerdictR
  dsimp only
  refine verdictOf_nd m _ _ _ _ _ ?_ ?_
  · split
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact declared_ndN hsafe pr 99999 (by omega) (by rw [hT]; omega) hb
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact reading_ndN hsafe 99999 pr.body [] (by omega) (by rw [hT]; omega) hb
  · rw [show deepFuel = 99999 + 1 from rfl]
    exact reading_ndN hsafe 99999 pr.goal [] (by omega) (by rw [hT]; omega) hg

/-- THE VERDICT OF A PROPERTY IS NOT `depth`, in a safe context: the body and the goal are
terms of the stage, and each is at most 6 levels below the depth bounds. -/
theorem propVerdict_nd (m : Model) (c : Ctx) (ok : Path → String → Bool)
    (hsafe : SafeCtx m.w c ok) (pr : Property) (hb : pr.body.s1 ok [] = true)
    (hg : pr.goal.s1 ok [] = true) (hdb : pr.body.depth + 6 ≤ 100000)
    (hdg : pr.goal.depth + 6 ≤ 100000) : (propVerdictR m c pr).isDepth = false :=
  propVerdict_ndN m c ok 4 hsafe.toN pr hb hg (by omega) (by omega)

/-- The chain `unchanged` of a list of states is at most as deep as the list is long. -/
theorem unch_depth : ∀ ys : List String, (unchOf ys).depth ≤ ys.length
  | [] => by simp [unchOf, Term.depth]
  | [y] => by simp [unchOf, Term.depth]
  | y :: y2 :: rest => by
    have ih := unch_depth (y2 :: rest)
    rw [unchOf_cons]
    simp only [Term.depth, List.length_cons] at ih ⊢
    have h1 : max (0 : Nat) 0 + 1 ≤ rest.length + 1 := by simp
    have hm := Nat.max_le.mpr ⟨h1, ih⟩
    omega

/-- One entry of a list gives at most as many entries as the whole list. -/
theorem flatMap_len {α β : Type} (g : α → List β) : ∀ (l : List α) (a : α), a ∈ l →
    (g a).length ≤ (l.flatMap g).length
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h1
    · omega
    · have := flatMap_len g l a h1
      omega

/-- The states of one module are at most as many as the states of the model. -/
theorem lay_len (e : File) (plans : List Plan) (pl : Plan) (hpl : pl ∈ plans) :
    pl.file.states.length ≤ (layS1 e plans).length := by
  unfold layS1
  rw [List.length_append]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.le_trans (by simp) (flatMap_len _ plans pl hpl)

/-- S1, A PROPERTY OF A COPY HAS NO VERDICT `depth`, ON EITHER SIDE: a property of a copy that
passes `propS1`, and its flat property (with the frame `unchanged || P` when it is a step
invariant), under the static depth bound. -/
theorem prop_copy_nd {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (hD : depthS1 e plans = true) {m m' : Model} (hw : m.w = refWorld p e plans)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (hpS : propS1 (copyCtx e pl) (fun _ _ => false) pr = true) :
    (propVerdictR m (copyCtx e pl) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)).isDepth = false := by
  have hk : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk
  obtain ⟨_, hDp, _, _⟩ := depthS1_parts hD
  obtain ⟨hob, hog⟩ := (fileDepthOk_parts (hDp pl hpl)).2.2.2.2 pr hpr
  have hdb := termOk_le hob
  have hdg := termOk_le hog
  simp only [depthSlack] at hdb hdg
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  have hplN := (plan_facts hplan hn hS pl hpl).2.1
  obtain ⟨hkind, hs, hgs, _⟩ := propS1_parts hpS
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z := fun z hz => by simp [keys] at hz
  have hTb : ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true := (tr_s1 hc pr.body [] hnil hb hs).1
  have hTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true := (tr_s1 hc pr.goal [] hnil hbg hgs).1
  have hr := known_ren hk
  have hdTb : ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).depth = pr.body.depth := by
    rw [depth_fl _ hr, depth_bp]
  have hdTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).depth = pr.goal.depth := by
    rw [depth_fl _ hr, depth_bp]
  constructor
  · exact propVerdict_nd m _ _ (by rw [hw]; exact known_safe hplan hn hS hk) pr hs hgs
      (by omega) (by omega)
  · have hsafe : SafeCtx m'.w (flatCtx [flatOf true {} p e plans])
        (okS (flatCtx [flatOf true {} p e plans])) := safe_own _ _ rfl (Or.inl rfl)
    have hforms : (instProp pl pr).goal = (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] ∧
        ((instProp pl pr).body = (pr.body.bp (instPass pl).β []).fl (instPass pl).r [] ∨
          (instProp pl pr).body = .bin .or
            (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name)))
            ((pr.body.bp (instPass pl).β []).fl (instPass pl).r [])) := by
      rcases hkind with hk1 | ⟨hk1, _⟩
      · by_cases hin : pr.name ∈ stepNames true (bpFile pl.file)
        · obtain ⟨_, h1, h2⟩ := instProp_step pl pr hargs hk1 hin
          exact ⟨h2, Or.inr h1⟩
        · obtain ⟨_, h1, h2⟩ := instProp_plain pl pr hargs (Or.inl ⟨hk1, hin⟩)
          exact ⟨h2, Or.inl h1⟩
      · obtain ⟨_, h1, h2⟩ := instProp_plain pl pr hargs (Or.inr hk1)
        exact ⟨h2, Or.inl h1⟩
    obtain ⟨hfg, hfb⟩ := hforms
    refine propVerdict_nd m' _ _ hsafe _ ?_ (by rw [hfg]; exact hTg) ?_
      (by rw [hfg, hdTg]; omega)
    · rcases hfb with h1 | h1
      · rw [h1]
        exact hTb
      · rw [h1]
        have hsU : (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name))).s1
            (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
          unch_s1 _ _ (fun y hy => by
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
            have hf : (copyCtx e pl).find d.name = .state d :=
              find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd)
            obtain ⟨d', hd', hdk⟩ := hc.stateq d.name (by simp [okS, hf])
            have hfl : fl2 (copyCtx e pl).path d.name = flatName pl.inst.name d.name := rfl
            rw [hfl] at hd'
            simp [okS, hd'])
        simp only [Term.s1, hsU, Bool.true_and]
        exact hTb
    · rcases hfb with h1 | h1
      · rw [h1, hdTb]
        omega
      · rw [h1]
        have hu := unch_depth (pl.file.states.map (fun d => flatName pl.inst.name d.name))
        rw [List.length_map] at hu
        have hlen := lay_len e plans pl hpl
        simp only [Term.depth, hdTb]
        have hmx : max (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name))).depth
            pr.body.depth ≤ pr.body.depth + (layS1 e plans).length :=
          Nat.max_le.mpr ⟨by omega, by omega⟩
        omega

/-- S1, A PROPERTY OF THE ENTRY HAS NO VERDICT `depth`, ON EITHER SIDE: a property of the
entry that passes `propS1`, and its flat property, under the static depth bound. -/
theorem prop_entry_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pr : Property)
    (hpr : pr ∈ e.props) (hpS : propS1 (entryCtxOf e) (entryOki plans) pr = true) :
    (propVerdictR m (entryCtxOf e) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)).isDepth =
        false := by
  have hk : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk
  obtain ⟨hDe, _, _, _⟩ := depthS1_parts hD
  obtain ⟨hob, hog⟩ := (fileDepthOk_parts hDe).2.2.2.2 pr hpr
  have hdb := termOk_le hob
  have hdg := termOk_le hog
  simp only [depthSlack] at hdb hdg
  obtain ⟨hkind, hs, hgs, _⟩ := propS1_parts hpS
  have hb : ∀ z, z ∈ pr.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hTb : (pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).body := by
    show (pr.body.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hfN : (flatOf true {} p e plans).allNames.Nodup := by
    have h := hn
    simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have hT1 : ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true := (tr_s1 hc pr.body [] hnil hb hs).1
  have hT2 : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true := (tr_s1 hc pr.goal [] hnil hbg hgs).1
  rw [hTb] at hT1
  rw [hTg] at hT2
  have hEq : entryProp plans e pr = entryPropS plans pr :=
    entryProp_s1 hfN pr (hkind.imp id (fun h => h.1)) hT1
  have hr := known_ren hk
  have hdT1 : (entryPropS plans pr).body.depth = pr.body.depth := by
    rw [← hTb, depth_fl _ hr, depth_bp]
  have hdT2 : (entryPropS plans pr).goal.depth = pr.goal.depth := by
    rw [← hTg, depth_fl _ hr, depth_bp]
  constructor
  · exact propVerdict_nd m _ _ (by rw [hw]; exact known_safe hplan hn hS hk) pr hs hgs
      (by omega) (by omega)
  · rw [hEq]
    exact propVerdict_nd m' _ _ (by rw [hw']; exact safe_own _ _ rfl (Or.inl rfl)) _ hT1 hT2
      (by rw [hdT1]; omega) (by rw [hdT2]; omega)

/-! ## The lines, and the theorem on `check` -/

/-- A property whose readings give no verdict `depth` has no verdict `depth`: a static refusal
is no failure for depth. -/
theorem propVerdict_isDepth (m : Model) (c : Ctx) (pr : Property)
    (h : (propVerdictR m c pr).isDepth = false) : (propVerdict m c pr).isDepth = false := by
  unfold propVerdict
  split
  · rfl
  · exact h

/-- The lines of the two sides have no verdict `depth`, entry by entry, when each property
that passes a check `chk` has none on either side. -/
theorem lines_nd_by (chk : Ctx → (Path → String → Bool) → Property → Bool) {p : Project}
    {e : File} {plans : List Plan} {m m' : Model}
    (hE : ∀ pr, pr ∈ e.props → chk (entryCtxOf e) (entryOki plans) pr = true →
      (propVerdictR m (entryCtxOf e) pr).isDepth = false ∧
        (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)).isDepth =
          false)
    (hC : ∀ pl, pl ∈ plans → ∀ pr, pr ∈ pl.file.props →
      chk (copyCtx e pl) (fun _ _ => false) pr = true →
      (propVerdictR m (copyCtx e pl) pr).isDepth = false ∧
        (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)).isDepth = false) :
    Each2 NdRel (stageLinesBy chk m e plans)
      (propLines m' (flatCtx [flatOf true {} p e plans])) := by
  unfold stageLinesBy
  rw [propLines_one m' (flatCtx [flatOf true {} p e plans]) _ rfl, flat_props, List.map_append,
    List.map_map, List.map_flatMap]
  refine forall2_append (forall2_map _ _ _ (fun pr hpr => ?_))
    (forall2_flatMap _ _ _ (fun pl hpl => ?_))
  · exact fun hpS => ⟨propVerdict_isDepth _ _ _ (hE pr hpr hpS).1,
      propVerdict_isDepth _ _ _ (hE pr hpr hpS).2⟩
  · rw [List.map_map]
    exact forall2_map _ _ _ (fun pr hpr => fun hpS =>
      ⟨propVerdict_isDepth _ _ _ (hC pl hpl pr hpr hpS).1,
        propVerdict_isDepth _ _ _ (hC pl hpl pr hpr hpS).2⟩)

/-- STAGE S1, NO RUN ENDS AT THE DEPTH BOUND. For a project that `flatten` accepts, that passes
the checks of the stage on the model (`stageS1Full`) and on the ranges (`stageRange`), and
the static depth bound (`depthS1`), and for each budget: `checkModel` of the project and of
the flat project are no failures for depth; and on each pair of related models the job
"types and ranges" has no verdict `depth` on either side, and no property that passes the
check of the stage (`propS1`) has the verdict `depth` on either side. A property outside the
stage has no such fact: the stage does not read it. -/
theorem s1_no_depth {p q : Project} (h : flatten p = .ok q) {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hq : q = { files := [flatOf true {} p e plans], entry := e.name })
    (hF : stageS1Full e plans = true) (hR : stageRange e plans = true)
    (hD : depthS1 e plans = true) (budget : Nat) :
    NoDeep (checkModel p budget) ∧ NoDeep (checkModel q budget) ∧
      ∀ m m', checkModel p budget = .ok m → checkModel q budget = .ok m' →
        ModelRel p e plans m m' →
        (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e))).isDepth = false ∧
          (rangeVerdict m' [flatCtx [flatOf true {} p e plans]]).isDepth = false ∧
          Each2 NdRel (stageLines m e plans)
            (propLines m' (flatCtx [flatOf true {} p e plans])) := by
  obtain ⟨h1, h2⟩ := model_nd h he hplan hn hq hF hD budget
  have hF' := hF
  simp only [stageS1Full, Bool.and_eq_true] at hF'
  obtain ⟨⟨hS, _⟩, _⟩ := hF'
  refine ⟨h1, h2, fun m m' _ _ hr => ?_⟩
  obtain ⟨h3, h4⟩ := range_nd hplan hn hS hR hD hr
  refine ⟨h3, h4, ?_⟩
  obtain ⟨hw, hw', _, _⟩ := hr
  exact lines_nd_by propS1
    (fun pr hpr hpS => prop_entry_nd hplan hn hS hD hw hw' pr hpr hpS)
    (fun pl hpl pr hpr hpS => prop_copy_nd hplan hn hS hD hw pl hpl pr hpr hpS)

/-- STAGE S1, THE THEOREM ON `check` AS A WHOLE, WITH THE STATIC DEPTH BOUND. For a project that
`flatten` accepts, that passes the checks of the stage on the model (`stageS1Full`), on the
ranges (`stageRange`), on the names of the jobs (`stageNames`) and the static depth bound
(`depthS1`): `check` of the project and `check` of the flat project agree STRICTLY, for each
budget. Both fail, or both give the same count of reachable states and the same list of jobs
up to the flat names: the job "types and ranges" with one verdict, then one job for each
property of the entry and of each copy, in the order of the reference, under its flat name,
with no index, and with one verdict for each property that passes the check of the stage
(`propS1`). The conclusion has no clause for depth, and the theorem has no hypothesis on a
run: each hypothesis is a decidable check on the project and its plans. It is `jobs_by` with
the lines of stage S1 (`s1_lines`) and `s1_no_depth`. -/
theorem s1_jobs {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → stageRange e plans = true → stageNames e plans = true →
        depthS1 e plans = true →
        ∀ budget, AgreeS (JobsRel e plans) (check p budget) (check q budget)) := by
  obtain ⟨e, plans, he, hplan, hn, hq, H⟩ := jobs_by propS1 h
  refine ⟨e, plans, he, hplan, hq, fun hF hR hN hD budget => ?_⟩
  have hF' := hF
  simp only [stageS1Full, Bool.and_eq_true] at hF'
  obtain ⟨⟨hS, _⟩, _⟩ := hF'
  obtain ⟨h1, h2, h3⟩ := s1_no_depth h he hplan hn hq hF hR hD budget
  exact H hF hR hN budget (fun m m' _ _ hr => s1_lines hplan hn hS hr) h1 h2 h3

end Talia.Ref
