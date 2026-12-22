import Talia.Ref.Depth

/-!
# Stage S1: the static depth bound

`depthS1` is a decidable check on a project and its plans. Under the checks of stage S1 and
`depthS1`, neither `check` of the project nor `check` of the flat project ends at a depth
bound of the reference: the model has no failure for depth (`model_nd`), the job "types and
ranges" has no verdict `depth` (`range_nd`), and no property that passes the check of the
stage has the verdict `depth` (`lines_nd_by`; `s1_no_depth` joins the three). So the theorem
on `check` (`s1_jobs`) needs no hypothesis on the two runs.

The parts of the check:
- each term is less deep than the depth of the evaluator, with room for the frame of the flat
  module, `unchanged || P` (one level, and one level for each state of the model), and for
  the constant count of levels that a read of a state takes (`termOk`, `fileDepthOk`);
- the statements: `sNeed` is the depth that `exec` needs for a list of statements when each
  call is counted at the cost of its action; a COST TABLE gives one cost for each action; the
  check `tableOk` says that the need of each body is at most the cost of its action. A table
  that passes exists exactly when no action calls itself through a chain of calls; the table
  of the check is computed by rounds (`costTable`).

The reference side walks `exec` with the copies of the model (`exec_nd_ref`). The flat side
walks `exec` on the statements after the two passes, with the link `Copy` of `flatten_copy`
(`exec_nd_flat`): the measure is the measure of the statements of the PROJECT, so the check
reads the project only.
-/

namespace Talia.Ref

/-! ## The depth of a term after the two passes -/

/-- THE BINDER PASS KEEPS THE DEPTH of a term. -/
theorem depth_bp (β : String → String) : ∀ (tm : Term) (bs : List String),
    (tm.bp β bs).depth = tm.depth := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs
    simp only [Term.bp]
    split <;> rfl
  | un op a ih => intro bs; simp only [Term.bp, Term.depth, ih]
  | bin op a b iha ihb => intro bs; simp only [Term.bp, Term.depth, iha, ihb]
  | ite c a b ihc iha ihb => intro bs; simp only [Term.bp, Term.depth, ihc, iha, ihb]
  | letE x v b ihv ihb => intro bs; simp only [Term.bp, Term.depth, ihv, ihb]
  | range lo hi ihl ihh => intro bs; simp only [Term.bp, Term.depth, ihl, ihh]
  | setCons e r ihe ihr => intro bs; simp only [Term.bp, Term.depth, ihe, ihr]
  | quant all x dom body ihd ihb => intro bs; simp only [Term.bp, Term.depth, ihd, ihb]
  | _ => intro bs; rfl

/-- THE RENAME KEEPS THE DEPTH of a term, when the rename of a name is a leaf. -/
theorem depth_fl (r : Ren) (hr : ∀ path x primed, (r.ref path x primed).depth = 0) :
    ∀ (tm : Term) (bs : List String), (tm.fl r bs).depth = tm.depth := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs
    simp only [Term.fl]
    split
    · rfl
    · rw [hr]
      rfl
  | call path x args =>
    intro bs
    simp only [Term.fl]
    split <;> rfl
  | enabled path x args =>
    intro bs
    simp only [Term.fl]
    split <;> rfl
  | un op a ih => intro bs; simp only [Term.fl, Term.depth, ih]
  | bin op a b iha ihb => intro bs; simp only [Term.fl, Term.depth, iha, ihb]
  | ite c a b ihc iha ihb => intro bs; simp only [Term.fl, Term.depth, ihc, iha, ihb]
  | letE x v b ihv ihb => intro bs; simp only [Term.fl, Term.depth, ihv, ihb]
  | range lo hi ihl ihh => intro bs; simp only [Term.fl, Term.depth, ihl, ihh]
  | setCons e r' ihe ihr => intro bs; simp only [Term.fl, Term.depth, ihe, ihr]
  | quant all x dom body ihd ihb => intro bs; simp only [Term.fl, Term.depth, ihd, ihb]
  | _ => intro bs; rfl

/-- The rename of the owner gives a leaf for each name. -/
theorem entryRen_depth (insts : InstTable) (path : Path) (x : String) (primed : Bool) :
    ((entryRen insts).ref path x primed).depth = 0 := by
  simp only [entryRen]
  repeat' split
  all_goals rfl

/-- The rename of a copy gives a leaf for each name. -/
theorem tmplRen_depth (a : String) (ds : List String) (ps : List (String × Int)) (path : Path)
    (x : String) (primed : Bool) : ((tmplRen a ds ps).ref path x primed).depth = 0 := by
  simp only [tmplRen]
  repeat' split
  all_goals rfl

/-- The rename of a known copy gives a leaf for each name. -/
theorem known_ren {e : File} {plans : List Plan} {c : Ctx} {π : Pass}
    (hk : Known e plans c π) : ∀ path x primed, (π.r.ref path x primed).depth = 0 := by
  rcases hk with ⟨_, rfl⟩ | ⟨pl, _, _, rfl⟩
  · intro path x primed
    exact entryRen_depth _ path x primed
  · intro path x primed
    exact tmplRen_depth pl.inst.name pl.file.declNames [] path x primed

/-- A TERM AFTER THE TWO PASSES is evaluated in the flat module with no failure for depth,
when the depth of the term of the project is below `termFuel`. -/
theorem eval_nd_flat {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π)
    (hr : ∀ path x primed, (π.r.ref path x primed).depth = 0) (n : Nat) (hn : 3 ≤ n)
    (tm : Term) (sc : Scope) (hsc : ∀ z, z ∈ keys sc → π.B z)
    (hb : ∀ z, z ∈ tm.binders → π.B z) (hs : tm.s1 (okW c π.oki) (keys sc) = true)
    (hd : tm.depth < termFuel) (s t : St) :
    NoDeep (eval .scopeFirst (decls w' n (flatCtx fs)) termFuel (mapSc π.β sc) s t
      ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))) :=
  eval_nd (reads_own w' (flatCtx fs) rfl n hn) s t _ termFuel (mapSc π.β sc)
    (by rw [depth_fl π.r hr, depth_bp]; exact hd) (tr_s1 hc tm sc hsc hb hs).1

/-! ## The need of a list of statements -/

/-- The key of an action in the cost table: the instance (`none` for the entry) and the name
of the action. -/
abbrev ActKey := Option String × String

/-- The instance that a call reaches: the caller itself for a call with no path, else the
instance of the path. -/
def callKey (self : Option String) : Path → Option String
  | [] => self
  | seg :: _ => some seg.name

mutual

/-- The depth that `exec` needs for one statement, after the statement itself: 4 for the
reads of a term, the cost of the action for a call, the need of the body for a `choose`. -/
def stNeed (F : ActKey → Nat) (self : Option String) : Stmt → Nat
  | .call path a _ => max 4 (F (callKey self path, a))
  | .choose alts => altsNeed F self alts
  | .chooseIn _ _ body => max 4 (sNeed F self body)
  | _ => 4

/-- The need of the alternatives of a `choose`: each runs as a list of one statement. -/
def altsNeed (F : ActKey → Nat) (self : Option String) : List Stmt → Nat
  | [] => 0
  | a :: rest => max (stNeed F self a + 2) (altsNeed F self rest)

/-- THE NEED OF A LIST OF STATEMENTS: the depth of `exec` from which the list runs with no
failure "the statements are too deep", when each call is counted at the cost `F` of its
action. `exec` loses one level for each statement of a list, also after the last one. -/
def sNeed (F : ActKey → Nat) (self : Option String) : List Stmt → Nat
  | [] => 1
  | st :: rest => max (stNeed F self st) (sNeed F self rest) + 1

end

mutual

/-- Each term of a statement is less deep than `b`. -/
def stmtDepthOk (b : Nat) : Stmt → Bool
  | .require e => decide (e.depth < b)
  | .assert _ e => decide (e.depth < b)
  | .letS _ e => decide (e.depth < b)
  | .next ws => ws.all (fun w => decide (w.2.depth < b))
  | .choose alts => stmtsDepthOk b alts
  | .chooseIn _ dom body => decide (dom.depth < b) && stmtsDepthOk b body
  | _ => true

/-- Each term of a list of statements is less deep than `b`. -/
def stmtsDepthOk (b : Nat) : List Stmt → Bool
  | [] => true
  | st :: rest => stmtDepthOk b st && stmtsDepthOk b rest

end

/-- A list of one statement needs two levels more than the statement. -/
theorem sNeed_one (F : ActKey → Nat) (self : Option String) (st : Stmt) :
    sNeed F self [st] ≤ stNeed F self st + 2 := by
  simp only [sNeed]
  have h := Nat.max_le.mpr (⟨Nat.le_succ _, Nat.succ_le_succ (Nat.zero_le _)⟩ :
    stNeed F self st ≤ stNeed F self st + 1 ∧ 1 ≤ stNeed F self st + 1)
  omega

/-- One alternative of a `choose`: it is a statement of the stage, its terms are not deep,
and the need of the `choose` covers it. -/
theorem alts_facts (F : ActKey → Nat) (self : Option String) (ok okc : Path → String → Bool)
    (bs : List String) (b : Nat) : ∀ (alts : List Stmt) (alt : Stmt), alt ∈ alts →
      altsS1 ok okc bs alts = true → stmtsDepthOk b alts = true →
      stmtS1 ok okc bs alt = true ∧ stmtDepthOk b alt = true ∧
        stNeed F self alt + 2 ≤ altsNeed F self alts
  | [], alt, h, _, _ => by simp at h
  | a :: rest, alt, h, hs, hd => by
    simp only [altsS1, Bool.and_eq_true] at hs
    simp only [stmtsDepthOk, Bool.and_eq_true] at hd
    simp only [altsNeed]
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      exact ⟨hs.1, hd.1, Nat.le_max_left _ _⟩
    · obtain ⟨i1, i2, i3⟩ := alts_facts F self ok okc bs b rest alt h1 hs.2 hd.2
      exact ⟨i1, i2, Nat.le_trans i3 (Nat.le_max_right _ _)⟩

/-- THE ACTIONS OF THE MODEL with their keys: the actions of the entry, then the actions of
the module of each plain instance. -/
def actTable (e : File) (plans : List Plan) : List (ActKey × List Stmt) :=
  e.actions.map (fun a => ((none, a.name), a.body)) ++
    plans.flatMap (fun pl => pl.file.actions.map (fun a => ((some pl.inst.name, a.name), a.body)))

/-- The instance of a context, as a key: `none` for the entry. -/
def keyOf (c : Ctx) : Option String :=
  match c.path with
  | [] => none
  | seg :: _ => some seg.1

/-- The cost of an action in a table; an action that the table does not hold costs 0. -/
def costOf (tbl : List (ActKey × Nat)) (k : ActKey) : Nat := (tbl.lookup k).getD 0

/-- One round of the cost table: the need of each body with the costs of the round before. -/
def costRound (T : List (ActKey × List Stmt)) (tbl : List (ActKey × Nat)) :
    List (ActKey × Nat) :=
  T.map (fun kb => (kb.1, sNeed (costOf tbl) kb.1.1 kb.2))

/-- THE COST TABLE of the check: one round for each action and one more, from the table with
no entry. When no action calls itself through a chain of calls, the table is stable after
these rounds. -/
def costTable (e : File) (plans : List Plan) : List (ActKey × Nat) :=
  iter (costRound (actTable e plans)) ((actTable e plans).length + 1) []

/-- THE CHECK ON A COST TABLE: the need of the body of each action, with each call counted at
the cost of its action, is at most the cost of the action. -/
def tableOk (F : ActKey → Nat) (T : List (ActKey × List Stmt)) : Bool :=
  T.all (fun kb => decide (sNeed F kb.1.1 kb.2 ≤ F kb.1))

/-! ## The copies of the reference -/

/-- The copy of a plain instance, from the entry, from the depth 2 on (`descend_inst` gives
the same copy or a failure for depth, for each depth). -/
theorem descend_plan (w : World) (e : File) (pl : Plan)
    (hfi : findDecl [e] pl.inst.name = .inst pl.inst) (hidx : pl.inst.index = none)
    (hmaps : pl.inst.maps = none) (hargs : pl.inst.args = [])
    (hcl : closure w.proj pl.inst.module = [pl.file]) (hpar : pl.file.params = []) (n : Nat) :
    descend w (n + 2) (entryCtxOf e) [(pl.inst.name, none)] = pure (copyCtx e pl) := by
  have hf : (entryCtxOf e).find pl.inst.name = .inst pl.inst := hfi
  simp only [descend, hf, child, hidx, hcl]
  cases w.proj.file? pl.inst.module <;>
    simp [hargs, hpar, hmaps, copyCtx, entryCtxOf, Ctx.path]

/-- What the plan of a plain instance gives: its copy from the depth 2 on, distinct names in
its module, no instance in its module. -/
theorem plan_facts {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pl : Plan) (hpl : pl ∈ plans) :
    (∀ n, descend (refWorld p e plans) (n + 2) (entryCtxOf e) [(pl.inst.name, none)] =
        pure (copyCtx e pl)) ∧
      pl.file.allNames.Nodup ∧ pl.file.insts = [] := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, hpls⟩, _⟩, _⟩ := hn'
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  obtain ⟨⟨⟨_, hiargs⟩, hpar⟩, _⟩ := hS'.1.2 pl hpl
  obtain ⟨i, hi, hok⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
  obtain ⟨h1, h2, h3, _, h5, _⟩ := planOne_ok hok
  subst h1
  exact ⟨fun n => descend_plan _ e pl
      (find_of_mem e pl.inst.name (.inst pl.inst) heN (kinds_inst e pl.inst hi))
      h2 h3 hiargs (plan_closed hplan pl hpl) hpar n,
    (hpls pl hpl).1.1, h5⟩

/-- EACH COPY OF THE REFERENCE IS A SAFE CONTEXT for the names that its stage reads: the entry
for its own states and the states of its plain instances (`a.n`), a copy for its own states. -/
theorem known_safe {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {c : Ctx} {π : Pass} (hk : Known e plans c π) :
    SafeCtx (refWorld p e plans) c (okW c π.oki) := by
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan) c π hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨pl, hpl, rfl, rfl⟩
  · refine { nomaps := rfl, noinst := Or.inl rfl, static := static_copy hcopy,
             reads := fun n hn4 path x hok => ?_ }
    rcases okW_cases hok with h1 | h2
    · exact reads_own _ _ rfl n (by omega) path x h1
    · obtain ⟨sg, pl, d, hp, hsi, hpl, hnm, hd, hdn⟩ := entryOki_parts h2
      subst hp
      subst hdn
      obtain ⟨hdes, hplN, _⟩ := plan_facts hplan hn hS pl hpl
      refine ⟨fun seg hseg => by
        have hsg : seg = sg := by simpa using hseg
        rw [hsg]
        exact hsi, fun primed s t => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have hfd : (copyCtx e pl).find d.name = .state d :=
        find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd)
      have hpp : plainPath [sg] = [(pl.inst.name, none)] := by simp [plainPath, hnm]
      rw [hpp]
      show NoDeep (readName (refWorld p e plans) (k + 3) (entryCtxOf e) [(pl.inst.name, none)]
        d.name primed s t)
      have e1 : readName (refWorld p e plans) (k + 3) (entryCtxOf e) [(pl.inst.name, none)]
          d.name primed s t =
          (descend (refWorld p e plans) (k + 2) (entryCtxOf e) [(pl.inst.name, none)] >>=
            fun c' => readName (refWorld p e plans) (k + 2) c' [] d.name primed s t) := rfl
      rw [e1, hdes k]
      exact readName_own_nd _ (copyCtx e pl) rfl k d.name (by simp [okS, hfd]) primed s t
  · have hins := (plan_facts hplan hn hS pl hpl).2.2
    exact { nomaps := rfl
            noinst := Or.inr (by simp [Ctx.insts, copyCtx, Ctx.files, hins])
            static := static_copy hcopy
            reads := fun n hn4 path x hok =>
              reads_own _ _ rfl n (by omega) path x (okW_none hok) }

/-- A CALL OF THE STAGE reaches a known copy from the depth 2 on; the action is an action of
that copy, with its body in the table of the actions under the key of the call; the body is
a list of statements of the stage. -/
theorem known_call {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {c : Ctx} {π : Pass} (hk : Known e plans c π) (path : Path) (a : String)
    (hok : π.okc path a = true) :
    ∃ c' π' act, Known e plans c' π' ∧
      (∀ n, descend (refWorld p e plans) (n + 2) c (plainPath path) = pure c') ∧
      c'.find a = .action act ∧
      ((callKey (keyOf c) path, a), act.body) ∈ actTable e plans ∧
      keyOf c' = callKey (keyOf c) path ∧
      stmtsS1 (okW c' π'.oki) π'.okc act.params act.body = true := by
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, _⟩, _⟩, _⟩ := hn'
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  obtain ⟨⟨hSe, hSp⟩, -⟩ := hS'
  rcases hk with ⟨rfl, rfl⟩ | ⟨pl, hpl, rfl, rfl⟩
  · match path, hok with
    | [], hok =>
      have hok' : e.actions.any (·.name == a) = true := hok
      obtain ⟨act, hact, hname⟩ := action_of_any hok'
      subst hname
      exact ⟨entryCtxOf e, entryPass e plans, act, Or.inl ⟨rfl, rfl⟩, fun n => rfl,
        find_of_mem e act.name (.action act) heN (kinds_action e act hact),
        List.mem_append_left _ (List.mem_map.mpr ⟨act, hact, rfl⟩), rfl, hSe act hact⟩
    | [seg], hok =>
      have hok' : entryOkc e plans [seg] a = true := hok
      simp only [entryOkc, Bool.and_eq_true] at hok'
      obtain ⟨_, hany⟩ := hok'
      obtain ⟨pl, hpl, hpp⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true] at hpp
      obtain ⟨hnm, hact'⟩ := hpp
      have hnm' : pl.inst.name = seg.name := by simpa using hnm
      obtain ⟨act, hact, hname⟩ := action_of_any hact'
      subst hname
      obtain ⟨hdes, hplN, _⟩ := plan_facts hplan hn hS pl hpl
      have hseg : plainPath [seg] = [(pl.inst.name, none)] := by simp [plainPath, hnm']
      refine ⟨copyCtx e pl, instPass pl, act, Or.inr ⟨pl, hpl, rfl, rfl⟩,
        fun n => by rw [hseg]; exact hdes n,
        find_of_mem pl.file act.name (.action act) hplN (kinds_action _ act hact), ?_, ?_,
        (hSp pl hpl).2 act hact⟩
      · refine List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨pl, hpl, List.mem_map.mpr ⟨act, hact, ?_⟩⟩)
        show ((some pl.inst.name, act.name), act.body) = ((some seg.name, act.name), act.body)
        rw [hnm']
      · show some pl.inst.name = some seg.name
        rw [hnm']
    | _ :: _ :: _, hok => simp [entryPass, entryOkc] at hok
  · have hok' : instOkc pl.file path a = true := hok
    simp only [instOkc, Bool.and_eq_true] at hok'
    have hp : path = [] := List.isEmpty_iff.mp hok'.1
    subst hp
    obtain ⟨act, hact, hname⟩ := action_of_any hok'.2
    subst hname
    obtain ⟨_, hplN, _⟩ := plan_facts hplan hn hS pl hpl
    exact ⟨copyCtx e pl, instPass pl, act, Or.inr ⟨pl, hpl, rfl, rfl⟩, fun n => rfl,
      find_of_mem pl.file act.name (.action act) hplN (kinds_action _ act hact),
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨pl, hpl, List.mem_map.mpr ⟨act, hact, rfl⟩⟩), rfl, (hSp pl hpl).2 act hact⟩

/-- The arguments of a call of the stage (literals and bound names) are read with no failure
for depth. -/
theorem atomsInt_nd (D : Decls) (sc : Scope) (s t : St) : ∀ args : List Atom,
    atomsOk (keys sc) args = true → NoDeep (atomsInt .scopeFirst D sc s t args)
  | [], _ => NoDeep.ok _
  | .int v :: rest, h => by
    simp only [atomsOk] at h
    simp only [atomsInt, atomInt]
    exact NoDeep.bind (NoDeep.ok _) (fun _ _ =>
      NoDeep.bind (atomsInt_nd D sc s t rest h) (fun _ _ => NoDeep.ok _))
  | .name x :: rest, h => by
    simp only [atomsOk, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := lookup_of_mem sc x (by simpa using h.1)
    simp only [atomsInt, atomInt, bound, hv]
    exact NoDeep.bind (asInt_nd v) (fun _ _ =>
      NoDeep.bind (atomsInt_nd D sc s t rest h.2) (fun _ _ => NoDeep.ok _))

/-! ## The statements, on the side of the reference -/

/-- THE STATEMENTS OF THE REFERENCE DO NOT END AT THE DEPTH BOUND: for each known copy, a list
of statements of the stage whose terms are less deep than `termFuel` runs with no failure for
depth, from the depth `sNeed` on, when the cost table `F` passes the check on each action
(`hT`). -/
theorem exec_nd_ref {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (F : ActKey → Nat)
    (hT : ∀ kb, kb ∈ actTable e plans →
      sNeed F kb.1.1 kb.2 ≤ F kb.1 ∧ stmtsDepthOk termFuel kb.2 = true) :
    ∀ (n : Nat) (c : Ctx) (π : Pass), Known e plans c π → ∀ (stmts : List Stmt) (sc : Scope)
      (s : St) (pt : Part), stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true →
      stmtsDepthOk termFuel stmts = true → sNeed F (keyOf c) stmts ≤ n →
      NoDeep (exec (refWorld p e plans) n c sc stmts s pt) := by
  intro n
  induction n with
  | zero =>
    intro c π _ stmts sc s pt _ _ hne
    exfalso
    cases stmts <;> simp only [sNeed] at hne <;> omega
  | succ n ih =>
    intro c π hk stmts sc s pt hs hd hne
    have hsafe := known_safe hplan hn hS hk
    have hcopy := flatten_copy hplan hn hS (plan_closed hplan) c π hk
    cases stmts with
    | nil =>
      simp only [exec]
      exact NoDeep.ok _
    | cons st rest =>
      simp only [stmtsS1, Bool.and_eq_true] at hs
      simp only [stmtsDepthOk, Bool.and_eq_true] at hd
      simp only [sNeed] at hne
      have hnst : stNeed F (keyOf c) st ≤ n := by
        have := Nat.le_max_left (stNeed F (keyOf c) st) (sNeed F (keyOf c) rest)
        omega
      have hnr : sNeed F (keyOf c) rest ≤ n := by
        have := Nat.le_max_right (stNeed F (keyOf c) st) (sNeed F (keyOf c) rest)
        omega
      have hrest : ∀ (sc' : Scope) (q : Part),
          stmtsS1 (okW c π.oki) π.okc (keys sc') rest = true →
          NoDeep (exec (refWorld p e plans) n c sc' rest s q) :=
        fun sc' q h' => ih c π hk rest sc' s q h' hd.2 hnr
      have hev : ∀ (tm : Term) (sc' : Scope), tm.s1 (okW c π.oki) (keys sc') = true →
          tm.depth < termFuel → 4 ≤ n →
          NoDeep (eval .scopeFirst (decls (refWorld p e plans) n c) termFuel sc' s s tm) :=
        fun tm sc' h1 h2 h4 => eval_nd (hsafe.reads n h4) s s tm termFuel sc' h2 h1
      cases st with
      | assert nm e' => simp [stmtS1] at hs
      | refuse r' => simp [stmtS1] at hs
      | require e' =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk, decide_eq_true_eq] at hd
        simp only [stNeed] at hnst
        simp only [exec]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (NoDeep.bind (hev e' sc hs.1 hd.1 hnst) (fun v _ => asBool_nd v))
            (fun b _ => ?_)
          by_cases hb : b = true
          · rw [if_pos hb]
            exact hrest sc pt hs.2
          · rw [if_neg hb]
            exact NoDeep.ok _
      | letS x e' =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk, decide_eq_true_eq] at hd
        simp only [stNeed] at hnst
        simp only [exec]
        split
        · exact NoDeep.ok _
        · exact NoDeep.bind (hev e' sc hs.1 hd.1 hnst) (fun v _ => hrest ((x, v) :: sc) pt hs.2)
      | next ws =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk] at hd
        simp only [stNeed] at hnst
        simp only [exec]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (mapM_nd _ _ (fun wr hwr => ?_)) (fun vals _ => hrest sc _ hs.2)
          have hw := List.all_eq_true.mp hs.1 wr hwr
          simp only [Bool.and_eq_true] at hw
          have hdw := List.all_eq_true.mp hd.1 wr hwr
          simp only [decide_eq_true_eq] at hdw
          have hv := fun (k : SKind) =>
            NoDeep.bind (hev wr.2 sc hw.2 hdw hnst) (fun v _ => encodeVal_nd k v)
          split <;>
            (refine NoDeep.bind ?_ (fun k _ => NoDeep.bind (hv k) (fun _ _ => NoDeep.ok _))
             nd_leaf)
      | call path a args =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        simp only [stNeed] at hnst
        have h4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hnst
        have hF : F (callKey (keyOf c) path, a) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hnst
        obtain ⟨c', π', act, hk', hdes, hfa, hmem, hkey, hSc⟩ :=
          known_call hplan hn hS hk path a hs.1.1
        have hpl := (hcopy.call path a hs.1.1).1
        simp only [exec]
        split
        · exact NoDeep.ok _
        · rw [resolvePath_plain .scopeFirst _ sc s s path hpl]
          simp only [pure_bind]
          refine NoDeep.bind (atomsInt_nd _ sc s s args hs.1.2) (fun argv _ => ?_)
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          rw [hdes m]
          simp only [pure_bind, hfa]
          cases hl : (act.params.length != argv.length) with
          | true =>
            simp only [↓reduceIte]
            nd_leaf
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hlen : act.params.length = argv.length := by simpa using hl
            have hkeys := keys_zip act.params (argv.map Val.int) (by simpa using hlen)
            obtain ⟨hneedC, hdepC⟩ := hT _ hmem
            exact NoDeep.bind
              (ih c' π' hk' act.body (act.params.zip (argv.map Val.int)) s _
                (by rw [hkeys]; exact hSc) hdepC
                (by rw [hkey]; exact Nat.le_trans hneedC hF))
              (fun ps _ => NoDeep.bind (mapM_nd _ _ (fun q _ => hrest sc q hs.2))
                (fun _ _ => NoDeep.ok _))
      | choose alts =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk] at hd
        simp only [stNeed] at hnst
        simp only [exec]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (mapM_nd _ _ (fun alt halt => ?_)) (fun pss _ =>
            NoDeep.bind (mapM_nd _ _ (fun q _ => hrest sc q hs.2)) (fun _ _ => NoDeep.ok _))
          obtain ⟨ha1, ha2, ha3⟩ := alts_facts F (keyOf c) (okW c π.oki) π.okc (keys sc)
            termFuel alts alt halt hs.1 hd.1
          exact ih c π hk [alt] sc s pt (by simp [stmtsS1, ha1]) (by simp [stmtsDepthOk, ha2])
            (Nat.le_trans (sNeed_one F _ alt) (Nat.le_trans ha3 hnst))
      | chooseIn x dom body =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        simp only [stmtDepthOk, Bool.and_eq_true, decide_eq_true_eq] at hd
        simp only [stNeed] at hnst
        have h4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hnst
        have hB : sNeed F (keyOf c) body ≤ n := Nat.le_trans (Nat.le_max_right _ _) hnst
        simp only [exec]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (NoDeep.bind (hev dom sc hs.1.1 hd.1.1 h4) (fun v _ => asSet_nd v))
            (fun vs _ => ?_)
          exact NoDeep.bind
            (mapM_nd _ _ (fun v _ => ih c π hk body ((x, Val.int v) :: sc) s pt hs.1.2 hd.1.2 hB))
            (fun pss _ => NoDeep.bind (mapM_nd _ _ (fun q _ => hrest sc q hs.2))
              (fun _ _ => NoDeep.ok _))

/-! ## The statements, on the flat side -/

/-- THE STATEMENTS OF THE FLAT MODULE DO NOT END AT THE DEPTH BOUND: the statements of a known
copy after the two passes run in the flat module with no failure for depth, from the depth
`sNeed` of the statements of the PROJECT on. A call `a.go` is in the flat module a call of
`a__go`, whose body is the body of `go` after the two passes: it has the cost of `go`. -/
theorem exec_nd_flat {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (F : ActKey → Nat)
    (hT : ∀ kb, kb ∈ actTable e plans →
      sNeed F kb.1.1 kb.2 ≤ F kb.1 ∧ stmtsDepthOk termFuel kb.2 = true) :
    ∀ (n : Nat) (c : Ctx) (π : Pass), Known e plans c π → ∀ (stmts : List Stmt) (sc : Scope)
      (s : St) (pt : Part), (∀ z, z ∈ keys sc → π.B z) →
      (∀ z, z ∈ stmtsBinders stmts → π.B z) →
      stmtsS1 (okW c π.oki) π.okc (keys sc) stmts = true →
      stmtsDepthOk termFuel stmts = true → sNeed F (keyOf c) stmts ≤ n →
      NoDeep (exec (flatWorld p e plans) n (flatCtx [flatOf true {} p e plans]) (mapSc π.β sc)
        (flStmts π.r (keys (mapSc π.β sc)) (bpStmts π.β (keys sc) stmts)) s pt) := by
  have hK := flatten_copy hplan hn hS (plan_closed hplan)
  intro n
  induction n with
  | zero =>
    intro c π _ stmts sc s pt _ _ _ _ hne
    exfalso
    cases stmts <;> simp only [sNeed] at hne <;> omega
  | succ n ih =>
    intro c π hk stmts sc s pt hsc hb hs hd hne
    have hc := hK c π hk
    have hr := known_ren hk
    cases stmts with
    | nil =>
      simp only [exec, bpStmts, flStmts]
      exact NoDeep.ok _
    | cons st rest =>
      simp only [stmtsS1, Bool.and_eq_true] at hs
      simp only [stmtsDepthOk, Bool.and_eq_true] at hd
      simp only [sNeed] at hne
      have hnst : stNeed F (keyOf c) st ≤ n := by
        have := Nat.le_max_left (stNeed F (keyOf c) st) (sNeed F (keyOf c) rest)
        omega
      have hnr : sNeed F (keyOf c) rest ≤ n := by
        have := Nat.le_max_right (stNeed F (keyOf c) st) (sNeed F (keyOf c) rest)
        omega
      have hbr : ∀ z, z ∈ stmtsBinders rest → π.B z :=
        fun z hz => hb z (by simp [stmtsBinders, hz])
      have hbs : ∀ z, z ∈ stmtBinders st → π.B z :=
        fun z hz => hb z (by simp [stmtsBinders, hz])
      have hev : ∀ (tm : Term), (∀ z, z ∈ tm.binders → π.B z) →
          tm.s1 (okW c π.oki) (keys sc) = true → tm.depth < termFuel → 4 ≤ n →
          NoDeep (eval .scopeFirst
            (decls (flatWorld p e plans) n (flatCtx [flatOf true {} p e plans])) termFuel
            (mapSc π.β sc) s s ((tm.bp π.β (keys sc)).fl π.r (keys (mapSc π.β sc)))) :=
        fun tm h0 h1 h2 h4 => eval_nd_flat hc hr n (by omega) tm sc hsc h0 h1 h2 s s
      cases st with
      | assert nm e' => simp [stmtS1] at hs
      | refuse r' => simp [stmtS1] at hs
      | require e' =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk, decide_eq_true_eq] at hd
        simp only [stNeed] at hnst
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (NoDeep.bind
            (hev e' (fun z hz => hbs z (by simpa [stmtBinders] using hz)) hs.1 hd.1 hnst)
            (fun v _ => asBool_nd v)) (fun b _ => ?_)
          by_cases hb' : b = true
          · rw [if_pos hb']
            exact ih c π hk rest sc s pt hsc hbr hs.2 hd.2 hnr
          · rw [if_neg hb']
            exact NoDeep.ok _
      | letS x e' =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk, decide_eq_true_eq] at hd
        simp only [stNeed] at hnst
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
        split
        · exact NoDeep.ok _
        · exact NoDeep.bind
            (hev e' (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1 hd.1 hnst)
            (fun v _ => ih c π hk rest ((x, v) :: sc) s pt
              (fun z hz => by
                rcases List.mem_cons.mp hz with h | h
                · exact h ▸ hbs x (by simp [stmtBinders])
                · exact hsc z h)
              hbr hs.2 hd.2 hnr)
      | next ws =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk] at hd
        simp only [stNeed] at hnst
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter, List.map_map]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (mapM_nd _ _ (fun wr' hwr' => ?_))
            (fun vals _ => ih c π hk rest sc s _ hsc hbr hs.2 hd.2 hnr)
          obtain ⟨wr, hwr, rfl⟩ := List.mem_map.mp hwr'
          have hw := List.all_eq_true.mp hs.1 wr hwr
          simp only [Bool.and_eq_true] at hw
          have hdw := List.all_eq_true.mp hd.1 wr hwr
          simp only [decide_eq_true_eq] at hdw
          simp only [Function.comp]
          have hv := fun (k : SKind) => NoDeep.bind (hev wr.2 (fun z hz => hbs z (by
                simp only [stmtBinders]
                exact List.mem_flatMap.mpr ⟨wr, hwr, hz⟩)) hw.2 hdw hnst)
              (fun v _ => encodeVal_nd k v)
          split <;>
            (refine NoDeep.bind ?_ (fun k _ => NoDeep.bind (hv k) (fun _ _ => NoDeep.ok _))
             nd_leaf)
      | call path a args =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        simp only [stNeed] at hnst
        have h4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hnst
        have hF : F (callKey (keyOf c) path, a) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hnst
        obtain ⟨hpl, c', π', act, hk', hdesc, hfa, hfq, hcal, hBp, hBb, hSc⟩ :=
          hc.call path a hs.1.1
        obtain ⟨c0, _, act0, _, hdes, hfa0, hmem, hkey, _⟩ :=
          known_call hplan hn hS hk path a hs.1.1
        have h2 : descend (refWorld p e plans) 2 c (plainPath path) = pure c0 := hdes 0
        have hcc : c0 = c' := by
          rcases hdesc 2 with h | ⟨er, _, h⟩
          · rw [h2] at h
            have h3 : (Except.ok c0 : Res Ctx) = Except.ok c' := h
            cases h3
            rfl
          · rw [h2] at h
            have h3 : (Except.ok c0 : Res Ctx) = Except.error er := h
            cases h3
        subst hcc
        have haa : act0 = act := by
          rw [hfa] at hfa0
          cases hfa0
          rfl
        subst haa
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter,
          path_bp_plain _ _ path hpl, hcal]
        split
        · exact NoDeep.ok _
        · rw [atomsInt_sim
            (D := decls (flatWorld p e plans) n (flatCtx [flatOf true {} p e plans]))
            hc.renok.inj s s sc hsc args hs.1.2]
          simp only [resolvePath, pure_bind]
          refine NoDeep.bind (atomsInt_nd _ sc s s args hs.1.2) (fun argv _ => ?_)
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [descend, pure_bind, hfq, List.length_map]
          cases hl : (act0.params.length != argv.length) with
          | true =>
            simp only [↓reduceIte]
            nd_leaf
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hlen : act0.params.length = argv.length := by simpa using hl
            have hkeys := keys_zip act0.params (argv.map Val.int) (by simpa using hlen)
            obtain ⟨hneedC, hdepC⟩ := hT _ hmem
            have h := fun q => ih c0 π' hk' act0.body (act0.params.zip (argv.map Val.int)) s q
              (fun z hz => hBp z (hkeys ▸ hz)) hBb (by rw [hkeys]; exact hSc) hdepC
              (by rw [hkey]; exact Nat.le_trans hneedC hF)
            have hkeys2 := keys_zip (act0.params.map π'.β) (argv.map Val.int)
              (by simpa using hlen)
            simp only [mapSc_zip, hkeys, hkeys2] at h
            exact NoDeep.bind (h _)
              (fun ps _ => NoDeep.bind
                (mapM_nd _ _ (fun q _ => ih c π hk rest sc s q hsc hbr hs.2 hd.2 hnr))
                (fun _ _ => NoDeep.ok _))
      | choose alts =>
        simp only [stmtS1, bindAfter] at hs
        simp only [stmtDepthOk] at hd
        simp only [stNeed] at hnst
        have halts : ∀ as : List Stmt, (∀ z, z ∈ stmtsBinders as → π.B z) →
            altsS1 (okW c π.oki) π.okc (keys sc) as = true →
            stmtsDepthOk termFuel as = true → altsNeed F (keyOf c) as ≤ n →
            NoDeep ((flAlts π.r (keys (mapSc π.β sc)) (bpAlts π.β (keys sc) as)).mapM
              (fun alt => exec (flatWorld p e plans) n (flatCtx [flatOf true {} p e plans])
                (mapSc π.β sc) [alt] s pt)) := by
          intro as
          induction as with
          | nil =>
            intro _ _ _ _
            simp only [bpAlts, flAlts, List.mapM_nil]
            exact NoDeep.ok _
          | cons alt as iha =>
            intro hb' hs' hd' hna
            simp only [altsS1, Bool.and_eq_true] at hs'
            simp only [stmtsDepthOk, Bool.and_eq_true] at hd'
            simp only [altsNeed] at hna
            have hna1 : stNeed F (keyOf c) alt + 2 ≤ n :=
              Nat.le_trans (Nat.le_max_left _ _) hna
            have hna2 : altsNeed F (keyOf c) as ≤ n := Nat.le_trans (Nat.le_max_right _ _) hna
            simp only [bpAlts, flAlts, List.mapM_cons]
            have h := ih c π hk [alt] sc s pt hsc
              (fun z hz => hb' z (by simp [stmtsBinders] at hz ⊢; exact Or.inl hz))
              (by simp [stmtsS1, hs'.1]) (by simp [stmtsDepthOk, hd'.1])
              (Nat.le_trans (sNeed_one F _ alt) hna1)
            simp only [bpStmts, flStmts] at h
            exact NoDeep.bind h (fun _ _ => NoDeep.bind
              (iha (fun z hz => hb' z (by simp [stmtsBinders, hz])) hs'.2 hd'.2 hna2)
              (fun _ _ => NoDeep.ok _))
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
        split
        · exact NoDeep.ok _
        · exact NoDeep.bind
            (halts alts (fun z hz => hbs z (by simpa [stmtBinders] using hz)) hs.1 hd.1 hnst)
            (fun pss _ => NoDeep.bind
              (mapM_nd _ _ (fun q _ => ih c π hk rest sc s q hsc hbr hs.2 hd.2 hnr))
              (fun _ _ => NoDeep.ok _))
      | chooseIn x dom body =>
        simp only [stmtS1, bindAfter, Bool.and_eq_true] at hs
        simp only [stmtDepthOk, Bool.and_eq_true, decide_eq_true_eq] at hd
        simp only [stNeed] at hnst
        have h4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hnst
        have hB : sNeed F (keyOf c) body ≤ n := Nat.le_trans (Nat.le_max_right _ _) hnst
        simp only [exec, bpStmts, bpStmt, flStmts, flStmt, bindAfter]
        split
        · exact NoDeep.ok _
        · refine NoDeep.bind (NoDeep.bind
            (hev dom (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1.1 hd.1.1 h4)
            (fun v _ => asSet_nd v)) (fun vs _ => ?_)
          exact NoDeep.bind
            (mapM_nd _ _ (fun v _ => ih c π hk body ((x, Val.int v) :: sc) s pt
              (fun z hz => by
                rcases List.mem_cons.mp hz with h | h
                · exact h ▸ hbs x (by simp [stmtBinders])
                · exact hsc z h)
              (fun z hz => hbs z (by simp [stmtBinders, hz])) hs.1.2 hd.1.2 hB))
            (fun pss _ => NoDeep.bind
              (mapM_nd _ _ (fun q _ => ih c π hk rest sc s q hsc hbr hs.2 hd.2 hnr))
              (fun _ _ => NoDeep.ok _))

end Talia.Ref
