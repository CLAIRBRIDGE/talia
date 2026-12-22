import Talia.Ref.Props
import Talia.Ref.Init

/-!
# Stage S1: the flat project and the reference are one transition system

For a project of stage S1 (`stageS1Full`, a check that Lean decides) that `flatten` accepts,
`s1_check` states: the model of the flat project (`checkModel`: the layout, the initial
state, the reachable graph of the `step` block) and the model of the reference are related
(`ModelRel`): the same states at the same places, the same steps with the step names under
their flat names, the same dead states; and each property of the entry and of each copy has
in the flat model a line whose verdict agrees (`LineRel`, `VAgree`).

The parts: the layout and the initial state (`Init.lean`), the steps (`Steps.lean`,
`succ_sim`), the graph (`Graph.lean`, `explore_agree`), the properties (`Props.lean`,
`Frame.lean`), the verdict from the graph (`Graph.lean`, `verdictOf_agree`).
-/

namespace Talia.Ref

/-- The check on the `step` block of the entry: statements of stage S1. -/
def stageStep (e : File) (plans : List Plan) : Bool :=
  match e.step with
  | none => true
  | some stmts =>
    stmtsS1 (okW (entryCtxOf e) (entryOki plans)) (entryOkc e plans) [] stmts

/-- THE PROJECTS OF STAGE S1, the whole check on the MODEL: the actions (`stageS1`), the
`init` blocks (`stageInit`), the `step` block (`stageStep`). A property has its own check
(`propS1`), one property at a time: a property outside the stage (a temporal property) does
not take the other properties of its project out of the theorem. -/
def stageS1Full (e : File) (plans : List Plan) : Bool :=
  stageS1 e plans && stageInit e plans && stageStep e plans

/-- A state of the model: one value for each place of the layout. -/
abbrev InvS1 (e : File) (plans : List Plan) : St → Prop :=
  fun u => u.size = (layS1 e plans).length

/-- An entry of a list has a place in the list. -/
theorem findIdx_mem {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α) (q : α), q ∈ l →
    ∃ i, l.findIdx? (· == q) = some i ∧ i < l.length
  | [], q, h => by simp at h
  | a :: l, q, h => by
    by_cases haq : a = q
    · subst haq
      exact ⟨0, by simp [List.findIdx?_cons], by simp⟩
    · have hq : q ∈ l := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1.symm haq
        · exact h1
      obtain ⟨i, hi, hl⟩ := findIdx_mem l q hq
      have e1 : (a == q) = false := by simpa using haq
      exact ⟨i + 1, by simp [List.findIdx?_cons, e1, hi], by simpa using hl⟩

/-- Each state of a copy has a place in a state of the model. -/
theorem slots_copy (p : Project) (e : File) (plans : List Plan) (pl : Plan) (hpl : pl ∈ plans)
    (u : St) (hu : InvS1 e plans u) : SlotsOk (refWorld p e plans) (copyCtx e pl) u := by
  intro d hd
  have hd' : d ∈ pl.file.states := by simpa [Ctx.states, copyCtx, Ctx.files] using hd
  have hm : (([(pl.inst.name, none)] : IPath), d.name) ∈ layS1 e plans :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨pl, hpl, List.mem_map.mpr ⟨d, hd', rfl⟩⟩)
  obtain ⟨i, hi, hl⟩ := findIdx_mem _ _ hm
  exact ⟨i, hi, by rw [hu]; exact hl⟩

/-! ## The verdict of each property -/

/-- S1, A PROPERTY OF A COPY: a state invariant, a step invariant or a `reach` of a copy has
in the flat model, under its flat name, a verdict that agrees. -/
theorem prop_copy {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans) (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (hpS : propS1 (copyCtx e pl) (fun _ _ => false) pr = true) :
    VAgree (propVerdictR m (copyCtx e pl) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, _⟩, hpls⟩, _⟩, _⟩ := hn'
  have hplN := (hpls pl hpl).1.1
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  obtain ⟨hkind, hs, hgs, hgp⟩ := propS1_parts hpS
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hgoalF := state_formula_copy hc pr.goal hbg hgs hgp
  obtain ⟨i0, _, hpo⟩ := mapM_mem (planOne p) e.insts plans (plan_mapM hplan) pl hpl
  have hins : pl.file.insts = [] := (planOne_ok hpo).2.2.2.2.1
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z := fun z hz => by simp [keys] at hz
  have hT : ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧
      ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).hasPrime = pr.body.hasPrime :=
    tr_s1 hc pr.body [] hnil hb hs
  have hstR := isStep_g (refWorld p e plans).proj (copyCtx e pl).files _ (static_copy hc)
    pr.body hs
  have hstF := isStep_s1 (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]) _ hT.1
  rcases hkind with hk | ⟨hk, hnp⟩
  · cases hp : pr.body.hasPrime with
    | false =>
      have hnot := stepNames_not pl.file (copyCtx e pl) (fun _ => rfl) hplN pr hpr
        (s1_mono (fun _ _ h => okW_none h) _ _ hs) hp
      obtain ⟨hIk, hIb, hIg⟩ := instProp_plain pl pr hargs (Or.inl ⟨hk, hnot⟩)
      have hsf := state_formula_copy hc pr.body hb hs hp
      refine propVerdict_agree hg hd _ _ hw hw' _ _ pr (instProp pl pr) hIk (Or.inl hk)
        (by rw [hIb]; exact hsf.2.1.trans hsf.1.symm)
        (by rw [hIg]; exact hgoalF.2.1.trans hgoalF.1.symm) (fun _ s t _ _ => ?_)
        (fun h => by rw [hk] at h; cases h)
        (fun s _ => by rw [hIg]; exact hgoalF.2.2 deepFuel .framed s s)
      rw [show deepFuel = 99999 + 1 from rfl, declared_state _ _ _ _ hsf.1,
        declared_state _ _ _ _ (by rw [hIb]; exact hsf.2.1), hIb]
      exact hsf.2.2 99999 .framed s t
    | true =>
      have hin := stepNames_has pl.file pr hpr hk hp
      obtain ⟨hIk, hIb, hIg⟩ := instProp_step pl pr hargs hk hin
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
      have hpB : primT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files []
          ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []) = true := by
        have h := primT_s1 (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
          ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []) [] hT.1
        rw [hT.2, hp] at h
        exact h
      refine propVerdict_agree hg hd _ _ hw hw' _ _ pr (instProp pl pr) (hIk.trans hk.symm)
        (Or.inl hk) ?_ (by rw [hIg]; exact hgoalF.2.1.trans hgoalF.1.symm)
        (fun _ s t hs' ht' => ?_) (fun h => by rw [hk] at h; cases h)
        (fun s _ => by rw [hIg]; exact hgoalF.2.2 deepFuel .framed s s)
      · rw [hIb, hstR, hp]
        simp only [isStep, primT, hpB, Bool.or_true, Bool.true_or]
      · exact step_invariant_copy hc pl.inst.name rfl hci hcne hstates pr (instProp pl pr) hb hs
          hp (by rw [hcs]; exact hIb) s t (slots_copy p e plans pl hpl s hs')
          (slots_copy p e plans pl hpl t ht') deepFuel deepFuel
  · obtain ⟨hIk, hIb, hIg⟩ := instProp_plain pl pr hargs (Or.inr hk)
    have hsf := state_formula_copy hc pr.body hb hs hnp
    exact propVerdict_agree hg hd _ _ hw hw' _ _ pr (instProp pl pr) hIk (Or.inr hk)
      (by rw [hIb]; exact hstF.trans (hT.2.trans hstR.symm))
      (by rw [hIg]; exact hgoalF.2.1.trans hgoalF.1.symm)
      (fun h => by rw [hk] at h; cases h)
      (fun _ s t _ _ => by rw [hIb]; exact hsf.2.2 deepFuel .framed s t)
      (fun s _ => by rw [hIg]; exact hgoalF.2.2 deepFuel .framed s s)

/-- S1, A PROPERTY OF THE ENTRY: a state invariant, a step invariant or a `reach` of the
entry has in the flat model, under its name, a verdict that agrees. -/
theorem prop_entry {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans) (pr : Property) (hpr : pr ∈ e.props)
    (hpS : propS1 (entryCtxOf e) (entryOki plans) pr = true) :
    VAgree (propVerdictR m (entryCtxOf e) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hkind, hs, hgs, hgp⟩ := propS1_parts hpS
  have hb : ∀ z, z ∈ pr.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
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
  have hgoalF := state_formula_copy hc pr.goal hbg hgs hgp
  rw [hTg] at hgoalF
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hT : ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧
      ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).hasPrime =
        pr.body.hasPrime := tr_s1 hc pr.body [] hnil hb hs
  have hstR := isStep_g (refWorld p e plans).proj (entryCtxOf e).files _ (static_copy hc)
    pr.body hs
  have hstF := isStep_s1 (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]) _ hT.1
  rw [hTb] at hstF hT
  rw [entryProp_s1 hfN pr (hkind.imp id (fun h => h.1)) hT.1]
  rcases hkind with hk | ⟨hk, hnp⟩
  · exact propVerdict_agree hg hd _ _ hw hw' _ _ pr (entryPropS plans pr)
      rfl (Or.inl hk) (hstF.trans (hT.2.trans hstR.symm))
      (hgoalF.2.1.trans hgoalF.1.symm)
      (fun _ s t _ _ => declared_same_frame hc s t (atomOk_entry _ _ _ _ rfl s t) pr
        (entryPropS plans pr) hb hs hTb.symm .framed deepFuel deepFuel)
      (fun h => by rw [hk] at h; cases h)
      (fun s _ => hgoalF.2.2 deepFuel .framed s s)
  · have hsf := state_formula_copy hc pr.body hb hs hnp
    rw [hTb] at hsf
    exact propVerdict_agree hg hd _ _ hw hw' _ _ pr (entryPropS plans pr)
      rfl (Or.inr hk) (hstF.trans (hT.2.trans hstR.symm))
      (hgoalF.2.1.trans hgoalF.1.symm)
      (fun h => by rw [hk] at h; cases h)
      (fun _ s t _ _ => hsf.2.2 deepFuel .framed s t)
      (fun s _ => hgoalF.2.2 deepFuel .framed s s)

/-! ## The lines of the properties -/

/-- Two lists are related entry by entry. -/
inductive Each2 {β γ : Type} (R : β → γ → Prop) : List β → List γ → Prop where
  | nil : Each2 R [] []
  | cons {a : β} {b : γ} {l : List β} {l' : List γ} : R a b → Each2 R l l' → Each2 R (a :: l) (b :: l')

/-- Two lists are related entry by entry: the map of one list by two functions. -/
theorem forall2_map {α β γ : Type} {R : β → γ → Prop} (f : α → β) (g : α → γ) :
    ∀ l : List α, (∀ a, a ∈ l → R (f a) (g a)) → Each2 R (l.map f) (l.map g)
  | [], _ => Each2.nil
  | a :: l, h => Each2.cons (h a (by simp))
      (forall2_map f g l (fun x hx => h x (by simp [hx])))

/-- Two lists that are related entry by entry, one after the other. -/
theorem forall2_append {β γ : Type} {R : β → γ → Prop} {l1 : List β} {l1' : List γ}
    {l2 : List β} {l2' : List γ} (h1 : Each2 R l1 l1') (h2 : Each2 R l2 l2') :
    Each2 R (l1 ++ l2) (l1' ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact Each2.cons h ih

/-- The same for the lists of each entry of one list. -/
theorem forall2_flatMap {α β γ : Type} {R : β → γ → Prop} (F : α → List β) (G : α → List γ) :
    ∀ l : List α, (∀ a, a ∈ l → Each2 R (F a) (G a)) →
      Each2 R (l.flatMap F) (l.flatMap G)
  | [], _ => Each2.nil
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact forall2_append (h a (by simp)) (forall2_flatMap F G l (fun x hx => h x (by simp [hx])))

/-- The line of a property of a context. -/
def lineOf (m : Model) (c : Ctx) (pr : Property) : Line :=
  (jobName c.path pr.name, fullName c.path pr.name, propVerdict m c pr)

/-- The lines of a context with one file. -/
theorem propLines_one (m : Model) (c : Ctx) (f : File) (h : c.files = [f]) :
    propLines m c = f.props.map (lineOf m c) := by
  simp [propLines, h, lineOf]

/-- THE LINES OF THE PROPERTIES OF THE REFERENCE, in the order of the reference (the entry,
then each copy), each with the answer of a check on its property (`chk`: `propS1` for stage
S1, `propS12` with the temporal properties of stage S2). -/
def stageLinesBy (chk : Ctx → (Path → String → Bool) → Property → Bool) (m : Model) (e : File)
    (plans : List Plan) : List (Bool × Line) :=
  e.props.map (fun pr =>
      (chk (entryCtxOf e) (entryOki plans) pr, lineOf m (entryCtxOf e) pr)) ++
    plans.flatMap (fun pl => pl.file.props.map (fun pr =>
      (chk (copyCtx e pl) (fun _ _ => false) pr, lineOf m (copyCtx e pl) pr)))

/-- The lines of the properties of the reference with the answer of the check of stage S1
(`propS1`). -/
def stageLines (m : Model) (e : File) (plans : List Plan) : List (Bool × Line) :=
  stageLinesBy propS1 m e plans

/-- The lines of `stageLines` are the lines of the properties of the entry and of each copy. -/
theorem stageLines_lines (chk : Ctx → (Path → String → Bool) → Property → Bool) (m : Model)
    (e : File) (plans : List Plan) :
    (stageLinesBy chk m e plans).map (·.2) =
      (entryCtxOf e :: plans.map (copyCtx e)).flatMap (propLines m) := by
  rw [List.flatMap_cons, List.flatMap_map, propLines_one m (entryCtxOf e) e rfl]
  simp only [stageLinesBy, List.map_append, List.map_map, List.map_flatMap]
  congr 1
  all_goals
    congr 1
    funext pl
    rw [propLines_one m (copyCtx e pl) pl.file rfl]
    rfl

/-- TWO LINES ARE RELATED: the line of the property `x` of the copy at `path` and the line of
its flat name; and when the property passes the check of the stage, verdicts that agree. -/
def LineRel (bl : Bool × Line) (l' : Line) : Prop :=
  (∃ path x, bl.2.2.1 = fullName path x ∧ l'.2.1 = fl2 path x) ∧
    (bl.1 = true → VAgree bl.2.2.2 l'.2.2)

/-- TWO MODELS ARE RELATED: the worlds of the reference and of the flat project, graphs that
are equal up to the flat names of the steps, one answer to "a deadlock is allowed". -/
def ModelRel (p : Project) (e : File) (plans : List Plan) (m m' : Model) : Prop :=
  m.w = refWorld p e plans ∧ m'.w = flatWorld p e plans ∧
    GraphRel mapLabel id (InvS1 e plans) m.g m'.g ∧ m'.allowDeadlock = m.allowDeadlock

/-- S1, THE LINES: for two related models, the lines of the properties of the entry and of
each copy, in the order of the reference, are related one by one to the lines of the
properties of the flat module: the flat name for each line, and a verdict that agrees for
each property that passes the check of the stage. -/
theorem s1_lines {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model} (hm : ModelRel p e plans m m') :
    Each2 LineRel (stageLines m e plans)
      (propLines m' (flatCtx [flatOf true {} p e plans])) := by
  obtain ⟨hw, hw', hg, hd⟩ := hm
  unfold stageLines stageLinesBy
  rw [propLines_one m' (flatCtx [flatOf true {} p e plans]) _ rfl, flat_props, List.map_append,
    List.map_map, List.map_flatMap]
  refine forall2_append (forall2_map _ _ _ (fun pr hpr => ?_))
    (forall2_flatMap _ _ _ (fun pl hpl => ?_))
  · refine ⟨⟨[], pr.name, rfl, ?_⟩, fun hpS =>
      propVerdict_lift m m' (entryCtxOf e) (flatCtx [flatOf true {} p e plans]) pr
        (entryProp plans e pr)
        (by
          rw [hw]
          exact signRefusal_s1 _ _ _ (static_copy (flatten_copy hplan hn hS (plan_closed hplan)
            (entryCtxOf e) (entryPass e plans) (Or.inl ⟨rfl, rfl⟩))) pr (propS1_parts hpS).2.1
            (propS1_nt hpS))
        (signRefusal_noinst _ _ _ rfl (entryProp_kind_nt plans e pr (propS1_nt hpS)))
        (prop_entry hplan hn hS hg hd hw hw' pr hpr hpS)⟩
    show fullName [] (entryProp plans e pr).name = _
    rw [entryProp_name]
    rfl
  · rw [List.map_map]
    refine forall2_map _ _ _ (fun pr hpr => ?_)
    refine ⟨⟨[(pl.inst.name, none)], pr.name, rfl, ?_⟩, fun hpS =>
      propVerdict_lift m m' (copyCtx e pl) (flatCtx [flatOf true {} p e plans]) pr
        (instProp pl pr)
        (by
          rw [hw]
          exact signRefusal_s1 _ _ _ (static_copy (flatten_copy hplan hn hS (plan_closed hplan)
            (copyCtx e pl) (instPass pl) (Or.inr ⟨pl, hpl, rfl, rfl⟩))) pr (propS1_parts hpS).2.1
            (propS1_nt hpS))
        (signRefusal_noinst _ _ _ rfl (instProp_kind_nt pl pr (propS1_nt hpS)))
        (prop_copy hplan hn hS hg hd hw hw' pl hpl pr hpr hpS)⟩
    show fullName [] (instProp pl pr).name = _
    rw [instProp_name]
    rfl

/-! ## The model -/

/-- What `flatten` checked on the `use` lines of the entry. -/
theorem flatten_uses {p q : Project} {e : File} (h : flatten p = .ok q)
    (he : p.files.filter (·.name == p.entry) = [e]) : entryUses e = true := by
  simp only [flatten, flattenWith, he] at h
  split at h
  · cases h
  · rename_i hu
    simpa [entryUses] using hu

/-- The binders of the `step` block are binders of the file. -/
theorem binders_step (f : File) (stmts : List Stmt) (h : f.step = some stmts) (z : String)
    (hz : z ∈ stmtsBinders stmts) : z ∈ f.binders := by
  unfold File.binders
  rw [h]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact hz

/-- The refusals of a project, with the template of its entry. -/
theorem refusals_shape (p : Project) (fs : List File) (h : closure p p.entry = fs) :
    projectRefusals p =
      p.files.flatMap (·.refusals) ++
        (p.files.flatMap (fun f => (f.uses.filter (fun u => (p.file? u.file).isNone)).map
          (fun u => s!"a use of {u.file}, which is not a file of the project"))) ++
        (if (fs.map (·.specs)).foldl (· + ·) 0 > 1 then ["two specs"] else []) ++
        (if !(fs.flatMap (·.params)).isEmpty then
          ["a param of the entry (a scenario is not read)"] else []) ++
        (fs.flatMap (·.fairs)).filterMap fairErr ++
        fs.flatMap (fun f => f.fairs.filterMap (fairDeclErr p f)) ++
        constraintRefusals p fs := by
  subst h
  rfl

/-- The test of a declared name at a fair index gives nothing in a file with no `inst` line,
as the flat file is. -/
theorem fairDeclErr_noinst (q : Project) (f : File) (h : f.insts = []) (fl : Fair) :
    fairDeclErr q f fl = none := by
  unfold fairDeclErr
  split
  · simp [h]
  · rfl

/-- The rename of a fair line of the entry keeps the test on the fair line: the line of a
plain instance has no index before and after. -/
theorem fairErr_flat (f : Fair) :
    fairErr (match f.path with
      | [⟨a, none⟩] => { path := [], name := flatName a f.name, args := f.args }
      | _ => f) = fairErr f := by
  split
  · rename_i a h
    simp [fairErr, h]
  · rfl

/-- THE FLAT PROJECT IS REFUSED WHOLE EXACTLY WHEN THE PROJECT IS: the flat file carries the
refusals of the project. -/
theorem refusals_flat (p : Project) (e : File) (plans : List Plan)
    (hclp : closure p p.entry = [e])
    (hclq : closure { files := [flatOf true {} p e plans], entry := e.name } e.name =
      [flatOf true {} p e plans]) :
    projectRefusals { files := [flatOf true {} p e plans], entry := e.name } = [] ↔
      projectRefusals p = [] := by
  have hq := refusals_shape { files := [flatOf true {} p e plans], entry := e.name } _ hclq
  have hp := refusals_shape p _ hclp
  constructor
  · intro h0
    rw [hq] at h0
    simp only [List.append_eq_nil_iff] at h0
    obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h0
    exact (List.append_eq_nil_iff.mp (show projectRefusals p ++ [] = [] from h1)).1
  · intro h0
    rw [hq]
    have h0' := h0
    rw [hp] at h0'
    simp only [List.append_eq_nil_iff] at h0'
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩ := h0'
    have hF : ([flatOf true {} p e plans] : List File).flatMap (·.refusals) = [] := by
      show projectRefusals p ++ [] = []
      rw [h0]
      rfl
    have h6 : ([flatOf true {} p e plans].flatMap (·.fairs)).filterMap fairErr = [] := by
      have e1 : [flatOf true {} p e plans].flatMap (·.fairs) = e.fairs.map (fun f =>
          match f.path with
          | [⟨a, none⟩] => { path := [], name := flatName a f.name, args := f.args }
          | _ => f) := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rfl
      have e2 : [e].flatMap (·.fairs) = e.fairs := by simp
      rw [e2] at h5
      rw [e1, List.filterMap_map]
      have e3 : (fairErr ∘ fun f : Fair =>
          match f.path with
          | [⟨a, none⟩] => { path := [], name := flatName a f.name, args := f.args }
          | _ => f) = fairErr := funext fairErr_flat
      rw [e3]
      exact h5
    -- The flat file has no `inst` line: the test of a declared name at a fair index gives nothing.
    have h7 : [flatOf true {} p e plans].flatMap (fun f => f.fairs.filterMap
        (fairDeclErr { files := [flatOf true {} p e plans], entry := e.name } f)) = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.filterMap_eq_nil_iff]
      intro fl _
      exact fairDeclErr_noinst _ _ rfl fl
    -- The flat file has no action constraint (`assemble`), so the static test of the
    -- constraints gives nothing there.
    have h8 : constraintRefusals { files := [flatOf true {} p e plans], entry := e.name }
        [flatOf true {} p e plans] = [] := by
      simp [constraintRefusals, flatOf_constraints]
    simp only [List.append_eq_nil_iff]
    exact ⟨⟨⟨⟨⟨⟨hF, rfl⟩, h3⟩, h4⟩, h6⟩, h7⟩, h8⟩

/-- The `step` block of a project whose entry is one file. -/
theorem stepBlock_one (p : Project) (f : File) (h : closure p p.entry = [f]) :
    stepBlock p = match f.step with
      | some st => pure st
      | none => throw "refused: the entry has no step block" := by
  simp only [stepBlock, h, List.filterMap_cons, List.filterMap_nil]
  cases f.step <;> rfl

/-- S1, THE MODEL. For a project of stage S1 that `flatten` accepts: the model of the project
and the model of the flat project are related (`ModelRel`): the layout, the initial state,
the reachable graph of the `step` block and the dead states are the same, with the names of
the steps under their flat names; or the two sides are refused; or one side is a refusal for
depth. -/
theorem s1_model {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      namesOk e plans (flatOf true {} p e plans) = true ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → ∀ budget,
        AgreeR (ModelRel p e plans) (checkModel p budget) (checkModel q budget)) := by
  obtain ⟨e, plans, he, hplan, hn, hq⟩ := flatten_parts h
  refine ⟨e, plans, he, hplan, hn, hq, fun hF budget => ?_⟩
  have hu := flatten_uses h he
  subst hq
  simp only [stageS1Full, Bool.and_eq_true] at hF
  obtain ⟨⟨hS, hI⟩, hSt⟩ := hF
  have hclp := closure_entry he hplan hu
  have hclq := closure_flat p e plans
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan)
  have hEp : entryCtx p = entryCtxOf e := by
    simp only [entryCtx, hclp]
    rfl
  have hEq : entryCtx { files := [flatOf true {} p e plans], entry := e.name } =
      flatCtx [flatOf true {} p e plans] := by
    simp only [entryCtx, hclq]
    rfl
  cases hr : projectRefusals p with
  | cons r rest =>
    cases hr' : projectRefusals { files := [flatOf true {} p e plans], entry := e.name } with
    | nil =>
      have h0 := (refusals_flat p e plans hclp hclq).mp hr'
      rw [hr] at h0
      cases h0
    | cons r' rest' =>
      simp only [checkModel, hr, hr']
      exact AgreeR.err _ _
  | nil =>
    have hr' := (refusals_flat p e plans hclp hclq).mpr hr
    simp only [checkModel, hr, hr', pure_bind, layout_ref he hplan hu hS, layout_flat p e plans,
      stepBlock_one p e hclp, stepBlock_one _ _ hclq]
    refine AgreeR.bind (AgreeR.with (init_s1 he hplan hn hu hS hI)
      (P := InvS1 e plans) (fun s hs => initState_size _ s hs)) (fun s0 s0' hs0 => ?_)
    obtain ⟨h0, hsz⟩ := hs0
    subst h0
    have hFs : (flatOf true {} p e plans).step =
        e.step.map (flStmts (entryPass e plans).r []) := rfl
    rw [hFs]
    cases hst : e.step with
    | none => exact AgreeR.err _ _
    | some stmts =>
      simp only [Option.map_some, pure_bind]
      have hstage : stmtsS1 (okW (entryCtxOf e) (entryOki plans)) (entryOkc e plans) []
          stmts = true := by
        simpa [stageStep, hst] using hSt
      have hsucc : ∀ s, InvS1 e plans s → AgreeR (SuccRel mapLabel id (InvS1 e plans))
          (succOf (refWorld p e plans) stmts s)
          (succOf (flatWorld p e plans) (flStmts (entryPass e plans).r [] stmts) s) :=
        fun s hs => by
          have h1 := succ_sim hcopy (entryCtxOf e) (entryPass e plans) (Or.inl ⟨rfl, rfl⟩) stmts
            (fun z hz => binders_step e stmts hst z hz) hstage _ s hs
          rw [show (entryPass e plans).β = id from rfl, bpStmts_id] at h1
          rw [succOf_plain (refWorld p e plans) _ _ (noConstraint_ref hplan hclp),
            succOf_plain (flatWorld p e plans) _ _ (noConstraint_flat p e plans)]
          show AgreeR _ (succFrom _ (entryCtx p) [] stmts s)
            (succFrom _ (entryCtx { files := [flatOf true {} p e plans], entry := e.name }) []
              _ s)
          rw [hEp, hEq]
          exact h1
      refine AgreeR.bind (explore_agree mapLabel id (InvS1 e plans) budget [s0] _ _
        (fun s hs => by rw [List.mem_singleton.mp hs]; exact hsz) hsucc) (fun g g' hg => ?_)
      refine AgreeR.ok ⟨rfl, rfl, hg, ?_⟩
      show (closure _ e.name).any _ = (closure p p.entry).any _
      rw [hclq, hclp]
      rfl

/-- STAGE S1, THE THEOREM. For a project of stage S1 that `flatten` accepts, the flat project
and the reference are one transition system, and each property has one verdict:
`checkModel` gives two related models (the same reachable states at the same places, the
same steps under the flat names, the same dead states), and the lines of the properties of
the entry and of each copy (`stageLines`, `stageLines_lines`) are related one by one to the
lines of the properties of the flat module: the flat name, and for each property that passes
the check of the stage (`propS1`: an invariant or a `reach` over states of its module, or of
the plain instances for the entry) verdicts that agree (`VAgree`). When the reference refuses the
project, the flat side refuses it too. -/
theorem s1_check {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → ∀ budget,
        AgreeR (fun m m' => ModelRel p e plans m m' ∧
            Each2 LineRel (stageLines m e plans)
              (propLines m' (flatCtx [flatOf true {} p e plans])))
          (checkModel p budget) (checkModel q budget)) := by
  obtain ⟨e, plans, he, hplan, hn, hq, hmod⟩ := s1_model h
  refine ⟨e, plans, he, hplan, hq, fun hF budget => ?_⟩
  have hF' := hF
  simp only [stageS1Full, Bool.and_eq_true] at hF'
  obtain ⟨⟨hS, _⟩, _⟩ := hF'
  rcases hmod hF budget with ⟨m, m', h1, h2, hr⟩ | hbad
  · exact Or.inl ⟨m, m', h1, h2, hr, s1_lines hplan hn hS hr⟩
  · exact Or.inr hbad

end Talia.Ref
