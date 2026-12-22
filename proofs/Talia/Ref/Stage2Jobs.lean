import Talia.Ref.Stage2Props
import Talia.Ref.Named
import Talia.Ref.EntryAct
import Talia.Ref.Owner
import Talia.Ref.OwnerAct
import Talia.Ref.ActDepth

/-!
# Stage S2: the verdicts of the temporal properties, and the theorem on `check`

Limit first. The theorem covers the temporal properties that pass `propS2`
(`Stage2Props.lean`): for a copy a test of an action with no parameter of its own module by
name is covered; no test with arguments, no test of an action in a property of the entry, no
read of a step invariant by name, no formula of the owner. The depth twin of a test of an
action needs the check `depthS2` (`ActDepth.lean`).

- `propVerdict_agree_t`: the verdict of a temporal property from its readings.
- `prop_copy_t`, `prop_entry_t`, with their twins "no verdict `depth`"; `s2_lines`.
- `s2_state_jobs`: the theorem on `check` with the temporal jobs in the list.
-/

namespace Talia.Ref

/-! ## The verdict of a temporal property -/

/-- THE VERDICT OF A TEMPORAL PROPERTY ON THE TWO SIDES, from its readings: a temporal
property of one shape on the two sides, with the same answers to "is a step formula", has
verdicts that agree when the readings agree in the mode of the shape on each pair of states
of the graph, and the fair actions of the second model are the fair actions of the first
under the map of the step names (`units_s1`). -/
theorem propVerdict_agree_t {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {m m' : Model} (hg : GraphRel φ ψ Inv m.g m'.g) (hd : m'.allowDeadlock = m.allowDeadlock)
    (w w' : World) (hw : m.w = w) (hw' : m'.w = w')
    (c c' : Ctx) (pr pr' : Property) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hk' : pr'.kind = pr.kind)
    (hst : isStep w'.proj c'.files pr'.body = isStep w.proj c.files pr.body)
    (hgst : isStep w'.proj c'.files pr'.goal = isStep w.proj c.files pr.goal)
    (hrf : ∀ s t, Inv s → Inv t →
      Agree ((reading w deepFuel c [] pr.body).rd (readMode (.temporal sh)) s t)
        ((reading w' deepFuel c' [] pr'.body).rd (readMode (.temporal sh)) s t))
    (hgoal : ∀ s, Inv s → Agree ((reading w deepFuel c [] pr.goal).rd .framed s s)
      ((reading w' deepFuel c' [] pr'.goal).rd .framed s s))
    (hu : m'.units = m.units.map φ ∧
      ∀ a b, LabelOf m a → LabelOf m b → φ a = φ b → a = b) :
    VAgree (propVerdictR m c pr) (propVerdictR m' c' pr') := by
  subst hw
  subst hw'
  simp only [propVerdictR]
  rw [hk', hst, hgst, hk]
  simp only [show (PropKind.temporal sh == PropKind.invariant) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact verdictOf_agree hg hd (.temporal sh) _ _ _ _ _ _ hrf hgoal (fun _ => hu)

/-- S2, A TEMPORAL PROPERTY OF A COPY THAT READS NO STEP: in the flat model, under its flat
name, it has a verdict that agrees. -/
theorem prop_copy_t0 {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hs : pr.body.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hp : pr.body.hasPrime = false)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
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
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hsf := state_formula_copy hc pr.body hb hs hp
  have hgf := state_formula_copy hc pr.goal hbg hgs hgp
  rw [instProp_state e pl pr hargs hplN sh hk (s1_mono (fun _ _ h => okW_none h) _ _ hs) hp
    (s1_mono (fun _ _ h => okW_none h) _ _ hgs) hgp]
  exact propVerdict_agree_t hg hd _ _ hw hw' _ _ pr _ sh hk rfl
    (hsf.2.1.trans hsf.1.symm) (hgf.2.1.trans hgf.1.symm)
    (fun s t _ _ => hsf.2.2 deepFuel _ s t) (fun s _ => hgf.2.2 deepFuel .framed s s) hU

/-- S2, A TEMPORAL PROPERTY OF A COPY THAT READS A STEP (primed names, tests of actions of its
module by name), in a step shape: in the flat model, under its flat name, it has a verdict
that agrees. The readings come from `tw_reading` (`instProp_prime`); the verdict from
`propVerdict_agree_t`. -/
theorem prop_copy_tp {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hsh : stepShape sh = true)
    (hs : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
    VAgree (propVerdictR m (copyCtx e pl) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  obtain ⟨Tb, hI, hsb, hpb, _, hAb⟩ := instProp_prime hplan hn hS pl hpl pr hpr sh hk hs hgs hgp
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hgf := state_formula_copy hc pr.goal hbg hgs hgp
  have hstR := isStep_x (refWorld p e plans).proj (copyCtx e pl) _ (fun _ _ h => okX_nil h)
    (static2_copy hc) pr.body hs
  have hstF := isStep_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
    (okF [flatOf true {} p e plans]) (fun _ _ h => okX_nil h) (static2_own _ _) _ hsb
  rw [hI]
  refine propVerdict_agree_t hg hd _ _ hw hw' _ _ pr _ sh hk rfl
    (hstF.trans (hpb.trans hstR.symm)) (hgf.2.1.trans hgf.1.symm) (fun s t hs' ht' => ?_)
    (fun s _ => hgf.2.2 deepFuel .framed s s) hU
  have h := hAb s t (slots_copy p e plans pl hpl s hs') (slots_copy p e plans pl hpl t ht')
    deepFuel deepFuel
  rw [mode_shape sh hsh] at h
  exact h

/-- A verdict is a refusal. -/
def Verdict.isRef : Verdict → Bool
  | .refused _ => true
  | _ => false

/-- Two refusals agree. -/
theorem VAgree_ref {v v' : Verdict} (h : v.isRef = true) (h' : v'.isRef = true) :
    VAgree v v' := by
  cases v <;> cases v' <;>
    first
    | (simp [Verdict.isRef] at h; done)
    | (simp [Verdict.isRef] at h'; done)
    | exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)

/-- A STEP FORMULA IN A SHAPE THAT READS NO STEP IS REFUSED: a temporal property whose body is
a step formula, in the shapes `always`, `eventually` and leads-to, has a refusal as its
verdict, for each reading. -/
theorem verdictOf_step_refused (m : Model) (sh : TShape) (hsh : stepShape sh = false)
    (goalStep : Bool) (rf rfg : RF) :
    (verdictOf m (.temporal sh) true goalStep rf rfg).isRef = true := by
  cases hb : m.blocked <;> cases sh <;>
    first
    | (simp [stepShape] at hsh; done)
    | (unfold verdictOf
       simp only [hb]
       rfl)

/-- S2, A TEMPORAL PROPERTY OF A COPY THAT READS A STEP IN A SHAPE THAT READS NO STEP (`always`,
`eventually`, leads-to): the two sides refuse it. The flat body is the walked body, which
reads a step as the body does (`instProp_prime`), so the flat module refuses it too. -/
theorem prop_copy_tq {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model} (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hsh : stepShape sh = false)
    (hs : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hst : pr.body.stepC (copyCtx e pl) [] = true)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
    VAgree (propVerdictR m (copyCtx e pl) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  obtain ⟨Tb, hI, hsb, hpb, _, _⟩ := instProp_prime hplan hn hS pl hpl pr hpr sh hk hs hgs hgp
  have hstR := isStep_x (refWorld p e plans).proj (copyCtx e pl) _ (fun _ _ h => okX_nil h)
    (static2_copy hc) pr.body hs
  have hstF := isStep_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
    (okF [flatOf true {} p e plans]) (fun _ _ h => okX_nil h) (static2_own _ _) _ hsb
  have h1 : isStep m.w.proj (copyCtx e pl).files pr.body = true := by
    rw [hw]
    exact hstR.trans hst
  have h2 : isStep m'.w.proj (flatCtx [flatOf true {} p e plans]).files
      (Tb.fl (instPass pl).r []) = true := by
    rw [hw']
    exact (hstF.trans hpb).trans hst
  rw [hI]
  refine VAgree_ref ?_ ?_
  · simp only [propVerdictR]
    rw [hk, h1]
    exact verdictOf_step_refused m sh hsh _ _ _
  · simp only [propVerdictR]
    rw [hk, h2]
    exact verdictOf_step_refused m' sh hsh _ _ _

/-- S2, A TEMPORAL PROPERTY OF A COPY WHOSE BODY READS A STEP INVARIANT OF ITS TEMPLATE BY NAME
(`Term.s2w`, and no term of the wider stage): in the flat model, under its flat name, it has a
verdict that agrees. In a step shape the readings come from `tw_named` (`instProp_named`); in
the three other shapes the two sides refuse the property, which is a step formula on the two
sides. -/
theorem prop_copy_tn {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hk : pr.kind = .temporal sh)
    (hw2 : pr.body.s2w (copyCtx e pl) (fun _ _ => false) = true)
    (hnb : (pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] &&
      pr.body.letHeadC (copyCtx e pl) []) = false)
    (hdep : 3 * pr.body.depth + (copyCtx e pl).states.length + 7 ≤ 100000)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
    VAgree (propVerdictR m (copyCtx e pl) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  obtain ⟨Tb, hI, hdT, hRd, _, hNN, _⟩ :=
    instProp_named hplan hn hS pl hpl pr hpr sh hk hw2 hnb (by omega) hgs hgp 0 0
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hgf := state_formula_copy hc pr.goal hbg hgs hgp
  have hF : deepFuel = 100000 := rfl
  have hstR : isStep (refWorld p e plans).proj (copyCtx e pl).files pr.body = true := by
    simp only [isStep, hNN.1 deepFuel (by rw [hF]; omega), Bool.or_true]
  have hstF : isStep (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      (Tb.fl (instPass pl).r []) = true := by
    simp only [isStep, hNN.2 deepFuel (by rw [hF]; omega), Bool.or_true]
  rw [hI]
  cases hsh : stepShape sh with
  | true =>
    refine propVerdict_agree_t hg hd _ _ hw hw' _ _ pr _ sh hk rfl (hstF.trans hstR.symm)
      (hgf.2.1.trans hgf.1.symm) (fun s t hs' ht' => ?_)
      (fun s _ => hgf.2.2 deepFuel .framed s s) hU
    have h := hRd s t (slots_copy p e plans pl hpl s hs') (slots_copy p e plans pl hpl t ht')
      deepFuel deepFuel (by rw [hF]; omega) (by rw [hF]; omega)
    rw [mode_shape sh hsh] at h
    exact h
  | false =>
    have h1 : isStep m.w.proj (copyCtx e pl).files pr.body = true := by
      rw [hw]
      exact hstR
    have h2 : isStep m'.w.proj (flatCtx [flatOf true {} p e plans]).files
        (Tb.fl (instPass pl).r []) = true := by
      rw [hw']
      exact hstF
    refine VAgree_ref ?_ ?_
    · simp only [propVerdictR]
      rw [hk, h1]
      exact verdictOf_step_refused m sh hsh _ _ _
    · simp only [propVerdictR]
      rw [hk, h2]
      exact verdictOf_step_refused m' sh hsh _ _ _

/-- S2, A TEMPORAL PROPERTY OF A COPY that passes `propS2`: in the flat model, under its flat
name, it has a verdict that agrees. -/
theorem prop_copy_t {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (hpS : propS2 (copyCtx e pl) (fun _ _ => false) pr = true) :
    VAgree (propVerdictR m (copyCtx e pl) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) := by
  obtain ⟨sh, hk, hgs, hgp, hcase⟩ := propS2_parts hpS
  have hold : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true →
      (pr.body.stepC (copyCtx e pl) [] = false ∨ pr.body.letHeadC (copyCtx e pl) [] = true) →
      VAgree (propVerdictR m (copyCtx e pl) pr)
        (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) := by
    intro hs _
    cases hst : pr.body.stepC (copyCtx e pl) [] with
    | false =>
      obtain ⟨hs1, hp⟩ := s1_down _ _ pr.body [] hs hst
      exact prop_copy_t0 hplan hn hS hg hd hw hw' hU pl hpl pr hpr sh hk hs1 hp hgs hgp
    | true =>
      cases hsh : stepShape sh with
      | true =>
        exact prop_copy_tp hplan hn hS hg hd hw hw' hU pl hpl pr hpr sh hk hsh hs hgs hgp
      | false =>
        exact prop_copy_tq hplan hn hS hw hw' pl hpl pr hpr sh hk hsh hs hst hgs hgp
  rcases hcase with ⟨h0, _⟩ | ⟨_, hs, hcase2⟩ | ⟨_, hw2, hdep⟩
  · exact absurd h0 (by simp [copyCtx, Ctx.path])
  · exact hold hs hcase2
  · cases hnb : (pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] &&
        pr.body.letHeadC (copyCtx e pl) []) with
    | true =>
      simp only [Bool.and_eq_true] at hnb
      exact hold hnb.1 (Or.inr hnb.2)
    | false =>
      exact prop_copy_tn hplan hn hS hg hd hw hw' hU pl hpl pr hpr sh hk hw2 hnb hdep hgs hgp

/-- S2, A TEMPORAL PROPERTY OF THE ENTRY that passes `propS2` (with or without a primed name):
in the flat model, under its name, it has a verdict that agrees. The body may test an action
with no parameter of the entry by name. The entry has the frame of the flat module, so the
readings agree on each step (`reading_simA` with `atomOk_entry`). -/
theorem prop_entry_t {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pr : Property) (hpr : pr ∈ e.props)
    (hpS : propS2 (entryCtxOf e) (entryOki plans) pr = true) :
    VAgree (propVerdictR m (entryCtxOf e) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sh, hk, hgs, hgp, hcase⟩ := propS2_parts hpS
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  have hs : pr.body.s1 (okX (entryCtxOf e) (entryOki plans)) [] = true := by
    rcases hcase with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h
    · exact absurd rfl h0
    · exact absurd rfl h0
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
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hT : ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okF [flatOf true {} p e plans]) [] = true ∧
      ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).stepC
        (flatCtx [flatOf true {} p e plans]) [] = pr.body.stepC (entryCtxOf e) [] :=
    tr_x hA pr.body [] hnil hb hs
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧
      ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).hasPrime =
        pr.goal.hasPrime := tr_s1 hc pr.goal [] hnil hbg hgs
  have hgf := state_formula_copy hc pr.goal hbg hgs hgp
  rw [hTb] at hT
  rw [hTg] at hTG hgf
  have hstR := isStep_xp (refWorld p e plans).proj (entryCtxOf e) _ (xpath_copy hc)
    (static2_copy hc) pr.body hs
  have hstF := isStep_x (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
    (okF [flatOf true {} p e plans]) (fun _ _ h => okX_nil h) (static2_own _ _) _ hT.1
  rw [entryProp_primeA hfN pr sh hk hT.1 (s1_wideX (s1_wide hTG.1))]
  refine propVerdict_agree_t hg hd _ _ hw hw' _ _ pr (entryPropS plans pr) sh hk rfl
    (hstF.trans (hT.2.trans hstR.symm)) (hgf.2.1.trans hgf.1.symm) (fun s t _ _ => ?_)
    (fun s _ => hgf.2.2 deepFuel .framed s s) hU
  have h : Agree ((reading (refWorld p e plans) deepFuel (entryCtxOf e) [] pr.body).rd
        (readMode (.temporal sh)) s t)
      ((reading (flatWorld p e plans) deepFuel (flatCtx [flatOf true {} p e plans]) []
        ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r [])).rd
        (readMode (.temporal sh)) s t) :=
    reading_simA hA s t (atomOk_entry _ _ _ _ rfl s t) deepFuel deepFuel pr.body [] _ hnil hb hs
  rw [hTb] at h
  exact h

/-- S2, A TEMPORAL PROPERTY OF THE OWNER WHOSE BODY READS A STEP INVARIANT OF AN INSTANCE
(`ownS`): in the flat model, under its name, it has a verdict that agrees. In a step shape the
readings come from `tw_ownerN` (`entryProp_owner`); in the three other shapes the two sides
refuse the property, which is a step formula on the two sides. -/
theorem prop_entry_to {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pr : Property) (hpr : pr ∈ e.props) (hO : ownS e plans pr = true) :
    VAgree (propVerdictR m (entryCtxOf e) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sh, hk, hso, hnb, hdep, hgs, hgp⟩ := ownS_parts hO
  obtain ⟨Tb, hI, hdT, hRd, _, hNN, _⟩ :=
    entryProp_owner hplan hn hS pr hpr sh hk hso hnb hdep hgs 0 0
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hgf := state_formula_copy hc pr.goal hbg hgs hgp
  rw [hTg] at hgf
  have hF : deepFuel = 100000 := rfl
  have hstR : isStep (refWorld p e plans).proj (entryCtxOf e).files pr.body = true := by
    simp only [isStep, hNN.1 deepFuel (by rw [hF]; omega), Bool.or_true]
  have hstF : isStep (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      Tb = true := by
    simp only [isStep, hNN.2.1 deepFuel (by rw [hF]; omega), Bool.or_true]
  rw [hI]
  cases hsh : stepShape sh with
  | true =>
    refine propVerdict_agree_t hg hd _ _ hw hw' _ _ pr _ sh hk rfl (hstF.trans hstR.symm)
      (hgf.2.1.trans hgf.1.symm) (fun s t hs' ht' => ?_)
      (fun s _ => hgf.2.2 deepFuel .framed s s) hU
    have h := hRd s t hs' ht' deepFuel deepFuel (by rw [hF]; omega) (by rw [hF]; omega)
    rw [mode_shape sh hsh] at h
    exact h
  | false =>
    have h1 : isStep m.w.proj (entryCtxOf e).files pr.body = true := by
      rw [hw]
      exact hstR
    have h2 : isStep m'.w.proj (flatCtx [flatOf true {} p e plans]).files Tb = true := by
      rw [hw']
      exact hstF
    refine VAgree_ref ?_ ?_
    · simp only [propVerdictR]
      rw [hk, h1]
      exact verdictOf_step_refused m sh hsh _ _ _
    · simp only [propVerdictR]
      rw [hk, h2]
      exact verdictOf_step_refused m' sh hsh _ _ _

/-- S2, A TEMPORAL PROPERTY OF THE OWNER WHOSE BODY READS A STEP INVARIANT OF AN INSTANCE HAS
NO VERDICT `depth`, ON EITHER SIDE, under the two static depth bounds: the read `a.P` needs
the depth of the body of `P` (`propMaxAll`), and the walked read is `!unchanged_a && a__P` over
the flat declaration `unchanged_a || P` (`depthS2`, `tw_ownerN`). -/
theorem prop_entry_to_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true)
    (hD2 : depthS2 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pr : Property)
    (hpr : pr ∈ e.props) (hO : ownS e plans pr = true) :
    (propVerdictR m (entryCtxOf e) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)).isDepth =
        false := by
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk0
  obtain ⟨sh, hkk, hso, hnb, hdep, hgs, hgp⟩ := ownS_parts hO
  have hdb := depthS2_entry2 hD2 pr hpr
  obtain ⟨_, hdg⟩ := depthS2_entry hD2 pr hpr
  obtain ⟨Tb, hI, hdT, _, hNd, _⟩ := entryProp_owner hplan hn hS pr hpr sh hkk hso hnb hdep hgs
    (costMax e plans + 4) (propMaxAll plans + 3)
  have hSR := known_safeA hplan hn hS hD hk0
  have hSC : ∀ pl, pl ∈ plans → SafeN (refWorld p e plans) (copyCtx e pl)
      (okX (copyCtx e pl) (fun _ _ => false)) (costMax e plans + 4) :=
    fun pl hpl => known_safeA hplan hn hS hD (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  have hSF := flat_safeA hplan hn hS hD
  have hM : ∀ pl, pl ∈ plans → ∀ x q, (copyCtx e pl).find x = .prop q → q.kind = .invariant →
      q.body.depth + 3 ≤ propMaxAll plans + 3 :=
    fun pl hpl x q hq _ => Nat.add_le_add_right
      (Nat.le_trans (le_propMax (find_prop pl.file x q hq).1) (le_propMaxAll hpl)) 3
  obtain ⟨hndR, hndF⟩ := hNd hSR hSC hSF hM (by omega)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    (tr_s1 hc pr.goal [] hnil hbg hgs).1
  have hr0 := known_ren hk0
  have hT : termFuel = 100000 := rfl
  have hdTg : (entryPropS plans pr).goal.depth + (costMax e plans + 4) ≤ 99999 := by
    rw [← hTg, depth_fl _ hr0, depth_bp]
    omega
  have hdTg2 : (entryPropS plans pr).goal.depth < termFuel := by
    rw [← hTg, depth_fl _ hr0, depth_bp, hT]
    omega
  rw [hTg] at hTG
  have hkb : (PropKind.temporal sh == PropKind.invariant) = false := rfl
  constructor
  · simp only [propVerdictR]
    rw [hkk, hw]
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    refine verdictOf_nd m _ _ _ _ _ ?_ ?_
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact hndR 99999 (by omega)
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact reading_ndN hSR 99999 pr.goal [] (by omega) (by rw [hT]; omega) (s1_wideX hgs)
  · rw [hI]
    simp only [propVerdictR]
    rw [hkk, hw']
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    refine verdictOf_nd m' _ _ _ _ _ ?_ ?_
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact hndF 99999 (by omega)
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact reading_ndN hSF 99999 _ [] hdTg hdTg2 (s1_wideX (s1_wide hTG))

/-- S2, A TEMPORAL PROPERTY OF THE OWNER WHOSE BODY TESTS AN ACTION OF AN INSTANCE (`ownA`): in
the flat model, under its name, it has a verdict that agrees. The flat property is the
property after the rename of the owner (the walk keeps it); the two bodies read a step in
their own text; the readings agree on each step (`tw_ownerA`). -/
theorem prop_entry_ta {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model}
    (hg : GraphRel mapLabel id (InvS1 e plans) m.g m'.g)
    (hd : m'.allowDeadlock = m.allowDeadlock) (hw : m.w = refWorld p e plans)
    (hw' : m'.w = flatWorld p e plans)
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b)
    (pr : Property) (hpr : pr ∈ e.props) (hO : ownA e plans pr = true) :
    VAgree (propVerdictR m (entryCtxOf e) pr)
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)) := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sh, hk, hsa, hnb, hgs, hgp⟩ := ownA_parts hO
  have hb : ∀ z, z ∈ pr.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hfN : (flatOf true {} p e plans).allNames.Nodup := by
    have h := hn
    simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  obtain ⟨hsF, hRd, hpp, _, _⟩ := tw_ownerA hplan hn hS 0 (refWorld p e plans)
    (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e) (entryPass e plans)
    rfl rfl rfl rfl rfl pr.body hb hsa
  have hsF' : (entryPropS plans pr).body.s1 (okF [flatOf true {} p e plans]) [] = true := hsF
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧
      ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).hasPrime =
        pr.goal.hasPrime := tr_s1 hc pr.goal [] hnil hbg hgs
  have hgf := state_formula_copy hc pr.goal hbg hgs hgp
  rw [hTg] at hTG hgf
  have hP : primT (refWorld p e plans).proj (entryCtxOf e).files [] pr.body = true ∧
      primT (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files []
        (entryPropS plans pr).body = true := by
    rcases hpp with h | h
    · exact Bool.noConfusion (h.symm.trans hnb)
    · exact h
  have hstR : isStep (refWorld p e plans).proj (entryCtxOf e).files pr.body = true := by
    simp only [isStep, hP.1, Bool.true_or]
  have hstF : isStep (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
      (entryPropS plans pr).body = true := by
    simp only [isStep, hP.2, Bool.true_or]
  rw [entryProp_primeA hfN pr sh hk hsF' (s1_wideX (s1_wide hTG.1))]
  refine propVerdict_agree_t hg hd _ _ hw hw' _ _ pr (entryPropS plans pr) sh hk rfl
    (hstF.trans hstR.symm) (hgf.2.1.trans hgf.1.symm) (fun s t _ _ => ?_)
    (fun s _ => hgf.2.2 deepFuel .framed s s) hU
  exact hRd s t deepFuel deepFuel (readMode (.temporal sh))

/-- S2, A TEMPORAL PROPERTY OF THE OWNER WHOSE BODY TESTS AN ACTION OF AN INSTANCE HAS NO
VERDICT `depth`, ON EITHER SIDE, under the two static depth bounds: the test `a.go` runs the
action in the copy, two levels below the read of the owner, and the flat body is a term of the
wider stage of the flat module (`tw_ownerA`). -/
theorem prop_entry_ta_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true)
    (hD2 : depthS2 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pr : Property)
    (hpr : pr ∈ e.props) (hO : ownA e plans pr = true) :
    (propVerdictR m (entryCtxOf e) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)).isDepth =
        false := by
  have hk0 : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk0
  obtain ⟨sh, hkk, hsa, _, hgs, _⟩ := ownA_parts hO
  obtain ⟨hdb, hdg⟩ := depthS2_entry hD2 pr hpr
  have hb : ∀ z, z ∈ pr.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hfN : (flatOf true {} p e plans).allNames.Nodup := by
    have h := hn
    simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  obtain ⟨hsF, _, _, hNd, _⟩ := tw_ownerA hplan hn hS (costMax e plans + 4)
    (refWorld p e plans) (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e)
    (entryPass e plans) rfl rfl rfl rfl rfl pr.body hb hsa
  have hsF' : (entryPropS plans pr).body.s1 (okF [flatOf true {} p e plans]) [] = true := hsF
  have hSR := known_safeA hplan hn hS hD hk0
  have hSC : ∀ pl, pl ∈ plans → SafeN (refWorld p e plans) (copyCtx e pl)
      (okX (copyCtx e pl) (fun _ _ => false)) (costMax e plans + 4) :=
    fun pl hpl => known_safeA hplan hn hS hD (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    (tr_s1 hc pr.goal [] hnil hbg hgs).1
  have hr0 := known_ren hk0
  have hT : termFuel = 100000 := rfl
  have hdB : (entryPropS plans pr).body.depth = pr.body.depth := depth_fl _ hr0 pr.body []
  have hdT1 : (entryPropS plans pr).body.depth + (costMax e plans + 4) + 2 ≤ 100000 := by
    rw [hdB]
    omega
  have hdT2 : (entryPropS plans pr).goal.depth + (costMax e plans + 4) + 2 ≤ 100000 := by
    rw [← hTg, depth_fl _ hr0, depth_bp]
    omega
  rw [hTg] at hTG
  have hkb : (PropKind.temporal sh == PropKind.invariant) = false := rfl
  constructor
  · simp only [propVerdictR]
    rw [hkk, hw]
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    refine verdictOf_nd m _ _ _ _ _ ?_ ?_
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact hNd hSR hSC 99999 (by omega) (by rw [hT]; omega)
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact reading_ndN hSR 99999 pr.goal [] (by omega) (by rw [hT]; omega) (s1_wideX hgs)
  · rw [entryProp_primeA hfN pr sh hkk hsF' (s1_wideX (s1_wide hTG))]
    exact propVerdict_ndN m' _ _ (costMax e plans + 4)
      (by rw [hw']; exact flat_safeA hplan hn hS hD) _ hsF' (s1_wideX (s1_wide hTG)) hdT1 hdT2

/-! ## No static refusal for a property of the stage -/

/-- A TERM THAT READS NO STEP INVARIANT BY NAME HAS NO FORMULA OF THE OWNER AT AN ANGLE PLACE:
`formErr` stops only at the name of an invariant whose body is a formula over reads, and such a
name is a read of a step invariant by name (`namedT`). -/
theorem formErr_named (p : Project) (files : List File) :
    ∀ (m : Nat) (inside bs : List String) (ev neg : Bool) (tm : Term),
    (∀ n, namedT p n files bs tm = false) → formErr p files m inside bs ev neg tm = none := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _; rfl
  | succ m ih =>
    intro inside bs ev neg tm h
    cases tm with
    | ref path x primed =>
      cases path with
      | cons _ _ => rfl
      | nil =>
        cases primed with
        | true => rfl
        | false =>
          simp only [formErr]
          split
          · rfl
          · rename_i hc
            have hx : bs.contains x = false := by
              cases hb : bs.contains x
              · rfl
              · exact absurd (by rw [hb]; rfl) hc
            cases hl : lookupStatic p files [] x
            case prop pr =>
              dsimp only
              split
              · rename_i hk
                exfalso
                cases hkd : pr.kind with
                | invariant =>
                  rw [hkd] at hk
                  have hnb : namedT p deepFuel files [] pr.body = true := by
                    simp only [formulaT, Bool.and_eq_true] at hk
                    exact hk.2.1
                  have h1 := h (deepFuel + 1)
                  simp [namedT, hl, hkd, tmplAt, hnb, show x ∉ bs by simpa using hx] at h1
                | reach =>
                  rw [hkd, show (PropKind.reach == PropKind.invariant) = false from rfl] at hk
                  simp at hk
                | temporal sh =>
                  rw [hkd, show (PropKind.temporal sh == PropKind.invariant) = false from rfl] at hk
                  simp at hk
                | refused r =>
                  rw [hkd, show (PropKind.refused r == PropKind.invariant) = false from rfl] at hk
                  simp at hk
              · rfl
            all_goals rfl
    | un op a =>
      cases op with
      | not =>
        exact ih inside bs ev (!neg) a (fun n => by
          have h1 : namedT p n files bs a = false := h (n + 1)
          exact h1)
      | neg => rfl
    | bin op a b =>
      have ha : ∀ n, namedT p n files bs a = false := fun n => by
        have h1 : (namedT p n files bs a || namedT p n files bs b) = false := h (n + 1)
        simp only [Bool.or_eq_false_iff] at h1
        exact h1.1
      have hb : ∀ n, namedT p n files bs b = false := fun n => by
        have h1 : (namedT p n files bs a || namedT p n files bs b) = false := h (n + 1)
        simp only [Bool.or_eq_false_iff] at h1
        exact h1.2
      have iha : ∀ inside ev neg, formErr p files m inside bs ev neg a = none :=
        fun inside ev neg => ih inside bs ev neg a ha
      have ihb : ∀ inside ev neg, formErr p files m inside bs ev neg b = none :=
        fun inside ev neg => ih inside bs ev neg b hb
      cases op <;> simp [formErr, iha, ihb]
    | ite c a b =>
      have h3 : ∀ n, namedT p n files bs a = false ∧ namedT p n files bs b = false := fun n => by
        have h1 : (namedT p n files bs c || namedT p n files bs a || namedT p n files bs b) =
            false := h (n + 1)
        simp only [Bool.or_eq_false_iff] at h1
        exact ⟨h1.1.2, h1.2⟩
      have iha : ∀ inside ev neg, formErr p files m inside bs ev neg a = none :=
        fun inside ev neg => ih inside bs ev neg a (fun n => (h3 n).1)
      have ihb : ∀ inside ev neg, formErr p files m inside bs ev neg b = none :=
        fun inside ev neg => ih inside bs ev neg b (fun n => (h3 n).2)
      simp [formErr, iha, ihb]
    | letE x v b =>
      exact ih inside (x :: bs) ev neg b (fun n => by
        have h1 : (namedT p n files bs v || namedT p n files (x :: bs) b) = false := h (n + 1)
        simp only [Bool.or_eq_false_iff] at h1
        exact h1.2)
    | quant all x dom body =>
      exact ih inside (x :: bs) ev neg body (fun n => by
        have h1 : (namedT p n files bs dom || namedT p n files (x :: bs) body) = false :=
          h (n + 1)
        simp only [Bool.or_eq_false_iff] at h1
        exact h1.2)
    | _ => rfl

/-- What a formula of `Term.s2a` with `!` at its head is. -/
theorem s2a_un {e : File} {plans : List Plan} {c : Ctx} {oki : Path → String → Bool} {op : Op1}
    {a : Term} (h : (Term.un op a).s2a e plans c oki = true) :
    (Term.un op a).s1 (okX c oki) [] = true ∨ (op = .not ∧ a.s2a e plans c oki = true) := by
  cases op with
  | not =>
    simp only [Term.s2a, Bool.or_eq_true] at h
    exact h.elim Or.inl (fun h' => Or.inr ⟨rfl, h'⟩)
  | neg =>
    simp only [Term.s2a] at h
    exact Or.inl h

/-- What a formula of `Term.s2a` with an operator of two operands at its head is. -/
theorem s2a_bin {e : File} {plans : List Plan} {c : Ctx} {oki : Path → String → Bool} {op : Op2}
    {a b : Term} (h : (Term.bin op a b).s2a e plans c oki = true) :
    (Term.bin op a b).s1 (okX c oki) [] = true ∨
      ((op = .and ∨ op = .or ∨ op = .imp) ∧ a.s2a e plans c oki = true ∧
        b.s2a e plans c oki = true) := by
  cases op
  all_goals simp only [Term.s2a, Bool.or_eq_true, Bool.and_eq_true] at h
  all_goals first
    | exact Or.inl h
    | exact h.elim Or.inl (fun h' => Or.inr ⟨by simp, h'.1, h'.2⟩)

/-- `formErr` passes `!`, `&&`, `||`, `=>`: none on the operands is none. -/
theorem formErr_conn (p : Project) (files : List File) (m : Nat) (inside bs : List String)
    (ev neg : Bool) (op : Op2) (hop : op = .and ∨ op = .or ∨ op = .imp) (a b : Term)
    (ha : ∀ neg', formErr p files m inside bs ev neg' a = none)
    (hb : ∀ neg', formErr p files m inside bs ev neg' b = none) :
    formErr p files (m + 1) inside bs ev neg (.bin op a b) = none := by
  rcases hop with rfl | rfl | rfl <;> simp [formErr, ha, hb]

/-- A FORMULA OF `Term.s2a` (a term of the wider stage, a test `a.go`, and `!`, `&&`, `||`, `=>`
over them) HAS NO FORMULA OF THE OWNER AT AN ANGLE PLACE. -/
theorem formErr_s2a (p : Project) (e : File) (plans : List Plan) (c : Ctx)
    (oki : Path → String → Bool) (hst : StaticOk2 p c.files (okX c oki)) :
    ∀ (tm : Term), tm.s2a e plans c oki = true →
      ∀ m inside ev neg, formErr p c.files m inside [] ev neg tm = none := by
  have base : ∀ (tm : Term), tm.s1 (okX c oki) [] = true →
      ∀ m inside ev neg, formErr p c.files m inside [] ev neg tm = none :=
    fun tm h m inside ev neg =>
      formErr_named p c.files m inside [] ev neg tm (fun n => namedT_g2 p c.files _ hst n tm [] h)
  intro tm
  induction tm with
  | un op a iha =>
    intro h m inside ev neg
    rcases s2a_un h with h1 | ⟨hop, h2⟩
    · exact base _ h1 m inside ev neg
    · subst hop
      cases m with
      | zero => rfl
      | succ m => exact iha h2 m inside ev (!neg)
  | bin op a b iha ihb =>
    intro h m inside ev neg
    rcases s2a_bin h with h1 | ⟨hop, ha, hb⟩
    · exact base _ h1 m inside ev neg
    · cases m with
      | zero => rfl
      | succ m =>
        exact formErr_conn p c.files m inside [] ev neg op hop a b (fun neg' => iha ha m inside ev neg')
          (fun neg' => ihb hb m inside ev neg')
  | ref path x primed =>
    intro h m inside ev neg
    cases path with
    | cons _ _ => cases m <;> rfl
    | nil =>
      have h1 : (Term.ref [] x primed).s1 (okX c oki) [] = true := by
        simpa [Term.s2a, actO] using h
      exact base _ h1 m inside ev neg
  | int _ | bool _ | call _ _ _ | enabled _ _ _ | ite _ _ _ | letE _ _ _ | range _ _ | setNil
    | setCons _ _ | quant _ _ _ _ | refuse _ | unreachable _ =>
    intro h m inside ev neg
    exact base _ (by simpa [Term.s2a] using h) m inside ev neg

/-- What a formula of `Term.s2o` with `!` at its head is. -/
theorem s2o_un {e : File} {plans : List Plan} {c : Ctx} {oki : Path → String → Bool} {op : Op1}
    {a : Term} (h : (Term.un op a).s2o e plans c oki = true) :
    (Term.un op a).s2a e plans c oki = true ∨ (op = .not ∧ a.s2o e plans c oki = true) := by
  cases op with
  | not =>
    simp only [Term.s2o, Bool.or_eq_true] at h
    exact h.elim Or.inl (fun h' => Or.inr ⟨rfl, h'⟩)
  | neg =>
    simp only [Term.s2o] at h
    exact Or.inl h

/-- What a formula of `Term.s2o` with an operator of two operands at its head is. -/
theorem s2o_bin {e : File} {plans : List Plan} {c : Ctx} {oki : Path → String → Bool} {op : Op2}
    {a b : Term} (h : (Term.bin op a b).s2o e plans c oki = true) :
    (Term.bin op a b).s2a e plans c oki = true ∨
      ((op = .and ∨ op = .or ∨ op = .imp) ∧ a.s2o e plans c oki = true ∧
        b.s2o e plans c oki = true) := by
  cases op
  all_goals simp only [Term.s2o, Bool.or_eq_true, Bool.and_eq_true] at h
  all_goals first
    | exact Or.inl h
    | exact h.elim Or.inl (fun h' => Or.inr ⟨by simp, h'.1, h'.2⟩)

/-- A FORMULA OF `Term.s2o` (a formula of `Term.s2a`, a read `a.P`, and `!`, `&&`, `||`, `=>`
over them) HAS NO FORMULA OF THE OWNER AT AN ANGLE PLACE: a read `a.P` has a path. -/
theorem formErr_s2o (p : Project) (e : File) (plans : List Plan) (c : Ctx)
    (oki : Path → String → Bool) (hst : StaticOk2 p c.files (okX c oki)) :
    ∀ (tm : Term), tm.s2o e plans c oki = true →
      ∀ m inside ev neg, formErr p c.files m inside [] ev neg tm = none := by
  have base := formErr_s2a p e plans c oki hst
  intro tm
  induction tm with
  | un op a iha =>
    intro h m inside ev neg
    rcases s2o_un h with h1 | ⟨hop, h2⟩
    · exact base _ h1 m inside ev neg
    · subst hop
      cases m with
      | zero => rfl
      | succ m => exact iha h2 m inside ev (!neg)
  | bin op a b iha ihb =>
    intro h m inside ev neg
    rcases s2o_bin h with h1 | ⟨hop, ha, hb⟩
    · exact base _ h1 m inside ev neg
    · cases m with
      | zero => rfl
      | succ m =>
        exact formErr_conn p c.files m inside [] ev neg op hop a b (fun neg' => iha ha m inside ev neg')
          (fun neg' => ihb hb m inside ev neg')
  | ref path x primed =>
    intro h m inside ev neg
    cases path with
    | cons _ _ => cases m <;> rfl
    | nil =>
      have h1 : (Term.ref [] x primed).s2a e plans c oki = true := by
        simpa [Term.s2o, invO] using h
      exact base _ h1 m inside ev neg
  | int _ | bool _ | call _ _ _ | enabled _ _ _ | ite _ _ _ | letE _ _ _ | range _ _ | setNil
    | setCons _ _ | quant _ _ _ _ | refuse _ | unreachable _ =>
    intro h m inside ev neg
    exact base _ (by simpa [Term.s2o] using h) m inside ev neg

/-- `formErr` at the name of an invariant whose body has no `let` at its head and is read with
no binder around the place: the walk goes into the body, or stops. -/
theorem formErr_name (p : Project) (files : List File) (m : Nat) (inside : List String)
    (ev neg : Bool) (x : String) (q : Property) (hl : lookupStatic p files [] x = .prop q)
    (hb : ∀ y v b, q.body ≠ .letE y v b)
    (hq : ∀ m' inside', formErr p files m' inside' [] ev neg q.body = none) :
    formErr p files (m + 1) inside [] ev neg (.ref [] x false) = none := by
  cases hqb : q.body
  case letE y v b => exact absurd hqb (hb y v b)
  all_goals
    rw [hqb] at hq
    simp [formErr, hl, hqb, hq]

/-- A FORMULA OF `Term.s2f` OF THE ENTRY (a formula of `Term.s2o`, the name of a formula of the
owner or of an alias of one, and `!`, `&&`, `||`, `=>`, `==`, `!=`, `<=>` over them) HAS NO
FORMULA OF THE OWNER WITH A `let` AT AN ANGLE PLACE: the body of a formula of the stage is a
formula of `Term.s2o` and no term of the wider stage, so no `let` is at its head, and no binder
is around the name. -/
theorem formErr_s2f (p : Project) (e : File) (plans : List Plan)
    (hst : StaticOk2 p (entryCtxOf e).files (okX (entryCtxOf e) (entryOki plans))) :
    ∀ (tm : Term), tm.s2f e plans (entryCtxOf e) (entryOki plans) = true →
      ∀ m inside ev neg, formErr p (entryCtxOf e).files m inside [] ev neg tm = none := by
  have base := formErr_s2o p e plans (entryCtxOf e) (entryOki plans) hst
  -- The name of a formula of the owner.
  have hform : ∀ x, formO e plans x = true → ∀ m inside ev neg,
      formErr p (entryCtxOf e).files m inside [] ev neg (.ref [] x false) = none := by
    intro x hx m inside ev neg
    obtain ⟨q, hf, _, hs, hna⟩ := formO_parts hx
    cases m with
    | zero => rfl
    | succ m =>
      refine formErr_name p _ m inside ev neg x q ((lookup_own p _ x).trans hf) (fun y v b hb => ?_)
        (fun m' inside' => base q.body hs m' inside' ev neg)
      rw [hb] at hs hna
      have h1 : (Term.letE y v b).s2o e plans (entryCtxOf e) (entryOki plans) =
          (Term.letE y v b).s2a e plans (entryCtxOf e) (entryOki plans) := by
        simp [Term.s2o]
      rw [h1, hna] at hs
      cases hs
  intro tm
  induction tm with
  | un op a iha =>
    intro h m inside ev neg
    cases op with
    | not =>
      simp only [Term.s2f, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact base _ h1 m inside ev neg
      · cases m with
        | zero => rfl
        | succ m => exact iha h2 m inside ev (!neg)
    | neg =>
      simp only [Term.s2f] at h
      exact base _ h m inside ev neg
  | bin op a b iha ihb =>
    intro h m inside ev neg
    have hb' : (Term.bin op a b).s2o e plans (entryCtxOf e) (entryOki plans) = true ∨
        (a.s2f e plans (entryCtxOf e) (entryOki plans) = true ∧
          b.s2f e plans (entryCtxOf e) (entryOki plans) = true ∧
          (op = .and ∨ op = .or ∨ op = .imp ∨ op = .eq ∨ op = .ne ∨ op = .iff)) := by
      cases op
      all_goals simp only [Term.s2f, Bool.or_eq_true, Bool.and_eq_true] at h
      all_goals first
        | exact Or.inl h
        | exact h.elim Or.inl (fun h2 => Or.inr ⟨h2.1, h2.2, by simp⟩)
        | exact h.elim Or.inl (fun h2 => Or.inr ⟨h2.1.1.1.1, h2.1.1.1.2, by simp⟩)
    rcases hb' with h1 | ⟨ha, hb, hop⟩
    · exact base _ h1 m inside ev neg
    · cases m with
      | zero => rfl
      | succ m =>
        have iha' : ∀ neg', formErr p (entryCtxOf e).files m inside [] ev neg' a = none :=
          fun neg' => iha ha m inside ev neg'
        have ihb' : ∀ neg', formErr p (entryCtxOf e).files m inside [] ev neg' b = none :=
          fun neg' => ihb hb m inside ev neg'
        rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [formErr, iha', ihb']
  | ref path x primed =>
    intro h m inside ev neg
    simp only [Term.s2f, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff,
      Bool.not_eq_true'] at h
    rcases h with h1 | ⟨⟨hp, hpr⟩, h2⟩
    · exact base _ h1 m inside ev neg
    · subst hp
      subst hpr
      rcases h2 with h3 | h3
      · exact hform x h3 m inside ev neg
      · obtain ⟨r, y, hf, _, hrb, hy⟩ := aliasO_parts h3
        cases m with
        | zero => rfl
        | succ m =>
          refine formErr_name p _ m inside ev neg x r ((lookup_own p _ x).trans hf)
            (fun y' v b hb => by rw [hrb] at hb; cases hb) (fun m' inside' => ?_)
          rw [hrb]
          exact hform y hy m' inside' ev neg
  | int _ | bool _ | call _ _ _ | enabled _ _ _ | ite _ _ _ | letE _ _ _ | range _ _ | setNil
    | setCons _ _ | quant _ _ _ _ | refuse _ | unreachable _ =>
    intro h m inside ev neg
    exact base _ (by simpa [Term.s2f] using h) m inside ev neg

/-- A property whose body and goal have no read with no sign has no static refusal, when it is
no invariant of an owner (an invariant of an owner has the test `formErr` too), and, for a
temporal property of an owner, when `formErr` gives nothing at the place of its shape (since
the twenty-second part; before, the statement had no hypothesis `hf`). -/
theorem signRefusal_none (p : Project) (files : List File) (pr : Property)
    (hk : pr.kind = .invariant → ownerCtx files = false)
    (hb : signErr p files [] pr.body = none) (hg : signErr p files [] pr.goal = none)
    (hf : ∀ sh, pr.kind = .temporal sh → ownerCtx files = true →
      formErr p files deepFuel [] [] (shapePlace sh).1.1 (shapePlace sh).1.2 pr.body = none ∧
      formErr p files deepFuel [] [] (shapePlace sh).2.1 (shapePlace sh).2.2 pr.goal = none) :
    signRefusal p files pr = none := by
  unfold signRefusal
  split
  · rename_i sh hks
    rw [hb, hg]
    cases ho : ownerCtx files with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := hf sh hks ho
      simp only [↓reduceIte, h1, h2, Option.or]
  · rename_i hki
    simp only [hk hki, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- No formula of the owner can stop a property in a template that declares no instance (a copy,
the flat module): the test `formErr` runs only in an owner. -/
theorem hf_noowner (p : Project) (files : List File) (pr : Property)
    (ho : ownerCtx files = false) :
    ∀ sh, pr.kind = .temporal sh → ownerCtx files = true →
      formErr p files deepFuel [] [] (shapePlace sh).1.1 (shapePlace sh).1.2 pr.body = none ∧
      formErr p files deepFuel [] [] (shapePlace sh).2.1 (shapePlace sh).2.2 pr.goal = none :=
  fun _ _ h => by rw [ho] at h; cases h

/-- No formula of the owner stops a property whose body and goal read no step invariant by
name. -/
theorem hf_named (p : Project) (files : List File) (pr : Property)
    (hb : ∀ n, namedT p n files [] pr.body = false) (hg : ∀ n, namedT p n files [] pr.goal = false) :
    ∀ sh, pr.kind = .temporal sh → ownerCtx files = true →
      formErr p files deepFuel [] [] (shapePlace sh).1.1 (shapePlace sh).1.2 pr.body = none ∧
      formErr p files deepFuel [] [] (shapePlace sh).2.1 (shapePlace sh).2.2 pr.goal = none :=
  fun _ _ _ => ⟨formErr_named p files _ _ _ _ _ pr.body hb, formErr_named p files _ _ _ _ _ pr.goal hg⟩

/-- S2, NO STATIC REFUSAL FOR A TEMPORAL PROPERTY OF A COPY that passes `propS2`: none for the
property in the copy, and none for its flat property in the flat module. A term of the wider
stage reads no step invariant by name; a formula of `Term.s2w` reads a name only under `!`,
`&&`, `||`, `=>`, and the walk keeps these operators (`tw_named`, `SgN`). -/
theorem sign_copy {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pl : Plan) (hpl : pl ∈ plans) (pr : Property) (hpr : pr ∈ pl.file.props)
    (hpS : propS2 (copyCtx e pl) (fun _ _ => false) pr = true) :
    signRefusal (refWorld p e plans).proj (copyCtx e pl).files pr = none ∧
      signRefusal (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
        (instProp pl pr) = none := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (copyCtx e pl) (instPass pl)
    (Or.inr ⟨pl, hpl, rfl, rfl⟩)
  obtain ⟨sh, hk, hgs, hgp, hcase⟩ := propS2_parts hpS
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, _⟩, hpls⟩, _⟩, _⟩ := hn'
  have hplN := (hpls pl hpl).1.1
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs := (hS'.1.2 pl hpl).1.1.1
  have hb : ∀ z, z ∈ pr.body.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z := fun z hz => by simp [keys] at hz
  have hSR := static2_copy hc
  have hSF := static2_own (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
  have hRg : signErr (refWorld p e plans).proj (copyCtx e pl).files [] pr.goal = none :=
    signErr_s1 _ _ _ hSR pr.goal [] (s1_wideX hgs)
  have hFg : signErr (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files []
      ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []) = none :=
    signErr_s1 _ _ _ hSF _ [] (s1_wideX (s1_wide (tr_s1 hc pr.goal [] hnil hbg hgs).1))
  have hbody : signErr (refWorld p e plans).proj (copyCtx e pl).files [] pr.body = none ∧
      ∃ Tb, instProp pl pr =
          { name := flatName pl.inst.name pr.name, kind := pr.kind, body := Tb,
            goal := (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] } ∧
        signErr (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files [] Tb =
          none := by
    have hold : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true →
        (pr.body.stepC (copyCtx e pl) [] = false ∨ pr.body.letHeadC (copyCtx e pl) [] = true) →
        signErr (refWorld p e plans).proj (copyCtx e pl).files [] pr.body = none ∧
        ∃ Tb, instProp pl pr =
            { name := flatName pl.inst.name pr.name, kind := pr.kind, body := Tb,
              goal := (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] } ∧
          signErr (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files [] Tb =
            none := by
      intro hs _
      refine ⟨signErr_s1 _ _ _ hSR pr.body [] hs, ?_⟩
      cases hst : pr.body.stepC (copyCtx e pl) [] with
      | false =>
        obtain ⟨hs1, hp⟩ := s1_down _ _ pr.body [] hs hst
        refine ⟨_, instProp_state e pl pr hargs hplN sh hk
          (s1_mono (fun _ _ h => okW_none h) _ _ hs1) hp
          (s1_mono (fun _ _ h => okW_none h) _ _ hgs) hgp, ?_⟩
        exact signErr_s1 _ _ _ hSF _ [] (s1_wideX (s1_wide (tr_s1 hc pr.body [] hnil hb hs1).1))
      | true =>
        obtain ⟨Tb, hI, hWalk⟩ := instProp_prime hplan hn hS pl hpl pr hpr sh hk hs hgs hgp
        exact ⟨_, hI, signErr_s1 _ _ _ hSF _ [] hWalk.1⟩
    rcases hcase with ⟨h0, _⟩ | ⟨_, hs, hcase2⟩ | ⟨_, hw2, hdep⟩
    · exact absurd h0 (by simp [copyCtx, Ctx.path])
    · exact hold hs hcase2
    · cases hnb : (pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] &&
          pr.body.letHeadC (copyCtx e pl) []) with
      | true =>
        simp only [Bool.and_eq_true] at hnb
        exact hold hnb.1 (Or.inr hnb.2)
      | false =>
        obtain ⟨Tb, hI, _, _, _, _, hsg⟩ :=
          instProp_named hplan hn hS pl hpl pr hpr sh hk hw2 hnb (by omega) hgs hgp 0 0
        exact ⟨hsg.1, _, hI, hsg.2⟩
  obtain ⟨hRb, Tb, hI, hFb⟩ := hbody
  have hoc : ownerCtx (copyCtx e pl).files = false := by
    simp [ownerCtx, copyCtx, Ctx.files, (plan_facts hplan hn hS pl hpl).2.2]
  refine ⟨signRefusal_none _ _ pr (fun h => by rw [hk] at h; cases h) hRb hRg
    (hf_noowner _ _ _ hoc), ?_⟩
  rw [hI]
  exact signRefusal_none _ _ _ (fun _ => rfl) hFb hFg (hf_noowner _ _ _ rfl)

/-- S2, NO STATIC REFUSAL FOR A TEMPORAL PROPERTY OF THE ENTRY that passes `propS2`: its body
and its goal read no step invariant by name, in the entry and after the rename in the flat
module. -/
theorem sign_entry {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pr : Property) (hpr : pr ∈ e.props)
    (hpS : propS2 (entryCtxOf e) (entryOki plans) pr = true) :
    signRefusal (refWorld p e plans).proj (entryCtxOf e).files pr = none ∧
      signRefusal (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
        (entryProp plans e pr) = none := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sh, hk, hgs, hgp, hcase⟩ := propS2_parts hpS
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  have hs : pr.body.s1 (okX (entryCtxOf e) (entryOki plans)) [] = true := by
    rcases hcase with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h
    · exact absurd rfl h0
    · exact absurd rfl h0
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
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hT : ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okF [flatOf true {} p e plans]) [] = true := (tr_x hA pr.body [] hnil hb hs).1
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    (tr_s1 hc pr.goal [] hnil hbg hgs).1
  rw [hTb] at hT
  rw [hTg] at hTG
  have hSF := static2_own (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
  refine ⟨signRefusal_none _ _ pr (fun h => by rw [hk] at h; cases h) (signErr_s1 _ _ _ (static2_copy hc) pr.body [] hs)
    (signErr_s1 _ _ _ (static2_copy hc) pr.goal [] (s1_wideX hgs))
    (hf_named _ _ pr (fun n => namedT_g2 _ _ _ (static2_copy hc) n pr.body [] hs)
      (fun n => namedT_g2 _ _ _ (static2_copy hc) n pr.goal [] (s1_wideX hgs))), ?_⟩
  rw [entryProp_primeA hfN pr sh hk hT (s1_wideX (s1_wide hTG))]
  exact signRefusal_none _ _ _ (fun _ => rfl) (signErr_s1 _ _ _ hSF _ [] hT)
    (signErr_s1 _ _ _ hSF _ [] (s1_wideX (s1_wide hTG))) (hf_noowner _ _ _ rfl)

/-- S2, NO STATIC REFUSAL FOR A TEMPORAL PROPERTY OF THE OWNER that reads a step invariant of
an instance or a formula of the owner by name (`ownS`): the formula reads a name only under
`!`, `&&`, `||`, `=>`, and so does its walked term (`tw_ownerF`, `SgO`). -/
theorem sign_owner {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pr : Property) (hpr : pr ∈ e.props) (hO : ownS e plans pr = true) :
    signRefusal (refWorld p e plans).proj (entryCtxOf e).files pr = none ∧
      signRefusal (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
        (entryProp plans e pr) = none := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sh, hk, hso, hnb, hdep, hgs, hgp⟩ := ownS_parts hO
  obtain ⟨Tb, hI, _, _, _, _, hsg⟩ :=
    entryProp_owner hplan hn hS pr hpr sh hk hso hnb hdep hgs 0 0
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    (tr_s1 hc pr.goal [] hnil hbg hgs).1
  rw [hTg] at hTG
  have hSF := static2_own (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
  refine ⟨signRefusal_none _ _ pr (fun h => by rw [hk] at h; cases h) hsg.1
    (signErr_s1 _ _ _ (static2_copy hc) pr.goal [] (s1_wideX hgs))
    (fun _ _ _ => ⟨formErr_s2f _ e plans (static2_copy hc) pr.body hso _ _ _ _,
      formErr_named _ _ _ _ _ _ _ pr.goal
        (fun n => namedT_g2 _ _ _ (static2_copy hc) n pr.goal [] (s1_wideX hgs))⟩), ?_⟩
  rw [hI]
  exact signRefusal_none _ _ _ (fun _ => rfl) hsg.2 (signErr_s1 _ _ _ hSF _ [] (s1_wideX (s1_wide hTG)))
    (hf_noowner _ _ _ rfl)

/-- S2, NO STATIC REFUSAL FOR A TEMPORAL PROPERTY OF THE OWNER that tests an action of an
instance (`ownA`): the formula reads no step invariant by name, and its flat formula is a term
of the wider stage of the flat module (`tw_ownerA`). -/
theorem sign_ownerA {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (pr : Property) (hpr : pr ∈ e.props) (hO : ownA e plans pr = true) :
    signRefusal (refWorld p e plans).proj (entryCtxOf e).files pr = none ∧
      signRefusal (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
        (entryProp plans e pr) = none := by
  have hc := flatten_copy hplan hn hS (plan_closed hplan) (entryCtxOf e) (entryPass e plans)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨sh, hk, hsa, _, hgs, _⟩ := ownA_parts hO
  have hb : ∀ z, z ∈ pr.body.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_left _ hz)
  have hbg : ∀ z, z ∈ pr.goal.binders → (entryPass e plans).B z :=
    fun z hz => binders_prop e pr hpr z (List.mem_append_right _ hz)
  have hTg : (pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r [] =
      (entryPropS plans pr).goal := by
    show (pr.goal.bp id []).fl _ [] = _
    rw [term_bp_id]
    rfl
  have hfN : (flatOf true {} p e plans).allNames.Nodup := by
    have h := hn
    simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  obtain ⟨hsF, _, _, _, hsg⟩ := tw_ownerA hplan hn hS 0 (refWorld p e plans)
    (flatWorld p e plans) [flatOf true {} p e plans] (entryCtxOf e) (entryPass e plans)
    rfl rfl rfl rfl rfl pr.body hb hsa
  have hsF' : (entryPropS plans pr).body.s1 (okF [flatOf true {} p e plans]) [] = true := hsF
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true :=
    (tr_s1 hc pr.goal [] hnil hbg hgs).1
  rw [hTg] at hTG
  have hSF := static2_own (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans])
  refine ⟨signRefusal_none _ _ pr (fun h => by rw [hk] at h; cases h) hsg
    (signErr_s1 _ _ _ (static2_copy hc) pr.goal [] (s1_wideX hgs))
    (fun _ _ _ => ⟨formErr_s2a _ e plans _ _ (static2_copy hc) pr.body hsa _ _ _ _,
      formErr_named _ _ _ _ _ _ _ pr.goal
        (fun n => namedT_g2 _ _ _ (static2_copy hc) n pr.goal [] (s1_wideX hgs))⟩), ?_⟩
  rw [entryProp_primeA hfN pr sh hk hsF' (s1_wideX (s1_wide hTG))]
  exact signRefusal_none _ _ _ (fun _ => rfl) (signErr_s1 _ _ _ hSF _ [] hsF')
    (signErr_s1 _ _ _ hSF _ [] (s1_wideX (s1_wide hTG))) (hf_noowner _ _ _ rfl)

/-! ## The lines and the theorem on `check` -/

/-- S2, THE LINES: for two related models with the fair actions related, the lines of the
properties of the entry and of each copy are related one by one to the lines of the flat
module: the flat name for each line, and a verdict that agrees for each property that passes
the check of stage S1 or of stage S2 (`propS2P`: `propS12`, or a property of the owner that
reads a step invariant of an instance, `ownS`). -/
theorem s2_lines {p : Project} {e : File} {plans : List Plan}
    (he : p.files.filter (·.name == p.entry) = [e]) (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {m m' : Model} (hm : ModelRel p e plans m m')
    (hU : m'.units = m.units.map mapLabel ∧
      ∀ a b, LabelOf m a → LabelOf m b → mapLabel a = mapLabel b → a = b) :
    Each2 LineRel (stageLinesBy (propS2P p) m e plans)
      (propLines m' (flatCtx [flatOf true {} p e plans])) := by
  obtain ⟨hw, hw', hg, hd⟩ := hm
  unfold stageLinesBy
  rw [propLines_one m' (flatCtx [flatOf true {} p e plans]) _ rfl, flat_props, List.map_append,
    List.map_map, List.map_flatMap]
  refine forall2_append (forall2_map _ _ _ (fun pr hpr => ?_))
    (forall2_flatMap _ _ _ (fun pl hpl => ?_))
  · refine ⟨⟨[], pr.name, rfl, ?_⟩, fun hpS => ?_⟩
    · show fullName [] (entryProp plans e pr).name = _
      rw [entryProp_name]
      rfl
    · have hpP : (propS12 (entryCtxOf e) (entryOki plans) pr ||
          ((entryCtxOf e).path.isEmpty && ownChk p pr)) = true := hpS
      have hlift : ∀ (_ : signRefusal (refWorld p e plans).proj (entryCtxOf e).files pr = none ∧
          signRefusal (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
            (entryProp plans e pr) = none)
          (_ : VAgree (propVerdictR m (entryCtxOf e) pr)
            (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr))),
          VAgree (propVerdict m (entryCtxOf e) pr)
            (propVerdict m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)) :=
        fun hsg hv => propVerdict_lift m m' _ _ pr _ (by rw [hw]; exact hsg.1)
          (by rw [hw']; exact hsg.2) hv
      rcases (Bool.or_eq_true _ _).mp hpP with hpS' | hO
      · have hpS'' : (propS1 (entryCtxOf e) (entryOki plans) pr ||
            propS2 (entryCtxOf e) (entryOki plans) pr) = true := hpS'
        rcases (Bool.or_eq_true _ _).mp hpS'' with h1 | h2
        · exact hlift ⟨signRefusal_s1 _ _ _ (static_copy (flatten_copy hplan hn hS
              (plan_closed hplan) (entryCtxOf e) (entryPass e plans) (Or.inl ⟨rfl, rfl⟩))) pr
              (propS1_parts h1).2.1 (propS1_nt h1),
            signRefusal_noinst _ _ _ rfl (entryProp_kind_nt plans e pr (propS1_nt h1))⟩
            (prop_entry hplan hn hS hg hd hw hw' pr hpr h1)
        · exact hlift (sign_entry hplan hn hS pr hpr h2)
            (prop_entry_t hplan hn hS hg hd hw hw' hU pr hpr h2)
      · have hO' := ((Bool.and_eq_true _ _).mp hO).2
        rw [ownChk_eq he hplan] at hO'
        rcases (Bool.or_eq_true _ _).mp hO' with hOs | hOa
        · exact hlift (sign_owner hplan hn hS pr hpr hOs)
            (prop_entry_to hplan hn hS hg hd hw hw' hU pr hpr hOs)
        · exact hlift (sign_ownerA hplan hn hS pr hpr hOa)
            (prop_entry_ta hplan hn hS hg hd hw hw' hU pr hpr hOa)
  · rw [List.map_map]
    refine forall2_map _ _ _ (fun pr hpr => ?_)
    refine ⟨⟨[(pl.inst.name, none)], pr.name, rfl, ?_⟩, fun hpS => ?_⟩
    · show fullName [] (instProp pl pr).name = _
      rw [instProp_name]
      rfl
    · have hpP : (propS12 (copyCtx e pl) (fun _ _ => false) pr ||
          ((copyCtx e pl).path.isEmpty && ownChk p pr)) = true := hpS
      have hlift : ∀ (_ : signRefusal (refWorld p e plans).proj (copyCtx e pl).files pr = none ∧
          signRefusal (flatWorld p e plans).proj (flatCtx [flatOf true {} p e plans]).files
            (instProp pl pr) = none)
          (_ : VAgree (propVerdictR m (copyCtx e pl) pr)
            (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr))),
          VAgree (propVerdict m (copyCtx e pl) pr)
            (propVerdict m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)) :=
        fun hsg hv => propVerdict_lift m m' _ _ pr _ (by rw [hw]; exact hsg.1)
          (by rw [hw']; exact hsg.2) hv
      rcases (Bool.or_eq_true _ _).mp hpP with hpS' | hO
      · have hpS'' : (propS1 (copyCtx e pl) (fun _ _ => false) pr ||
            propS2 (copyCtx e pl) (fun _ _ => false) pr) = true := hpS'
        rcases (Bool.or_eq_true _ _).mp hpS'' with h1 | h2
        · exact hlift ⟨signRefusal_s1 _ _ _ (static_copy (flatten_copy hplan hn hS
              (plan_closed hplan) (copyCtx e pl) (instPass pl) (Or.inr ⟨pl, hpl, rfl, rfl⟩))) pr
              (propS1_parts h1).2.1 (propS1_nt h1),
            signRefusal_noinst _ _ _ rfl (instProp_kind_nt pl pr (propS1_nt h1))⟩
            (prop_copy hplan hn hS hg hd hw hw' pl hpl pr hpr h1)
        · exact hlift (sign_copy hplan hn hS pl hpl pr hpr h2)
            (prop_copy_t hplan hn hS hg hd hw hw' hU pl hpl pr hpr h2)
      · have hO' := ((Bool.and_eq_true _ _).mp hO).1
        simp [copyCtx, Ctx.path] at hO'

/-- S2, A TEMPORAL PROPERTY OF A COPY THAT READS NO STEP HAS NO VERDICT `depth`, ON EITHER
SIDE, under the static depth bound. -/
theorem prop_copy_t0_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (pl : Plan) (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hkk : pr.kind = .temporal sh)
    (hs : pr.body.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hp : pr.body.hasPrime = false)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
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
  have hdTb : ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []).depth + 6 ≤ 100000 := by
    rw [depth_fl _ hr, depth_bp]
    omega
  have hdTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).depth + 6 ≤ 100000 := by
    rw [depth_fl _ hr, depth_bp]
    omega
  constructor
  · exact propVerdict_nd m _ _ (by rw [hw]; exact known_safe hplan hn hS hk) pr hs hgs
      (by omega) (by omega)
  · rw [instProp_state e pl pr hargs hplN sh hkk (s1_mono (fun _ _ h => okW_none h) _ _ hs) hp
      (s1_mono (fun _ _ h => okW_none h) _ _ hgs) hgp]
    exact propVerdict_nd m' _ _ (safe_own _ _ rfl (Or.inl rfl)) _ hTb hTg hdTb hdTg

/-- S2, A TEMPORAL PROPERTY OF A COPY THAT READS A STEP (primed names, tests of actions of its
module by name) HAS NO VERDICT `depth`, ON EITHER SIDE, under the two static depth bounds: the
walked body is a term of the wider stage of the flat module, at most `unchanged` and two
levels deeper than the body; a test of an action by name needs the cost of the action
(`depthS2`, `known_safeA`, `flat_safeA`). -/
theorem prop_copy_tp_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true)
    (hD2 : depthS2 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pl : Plan)
    (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hkk : pr.kind = .temporal sh)
    (hs : pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
    (propVerdictR m (copyCtx e pl) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)).isDepth = false := by
  have hk : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk
  obtain ⟨hdb, hdg⟩ := depthS2_parts hD2 pl hpl pr hpr
  obtain ⟨Tb, hI, hsb, _, hdT, _⟩ :=
    instProp_prime hplan hn hS pl hpl pr hpr sh hkk hs hgs hgp
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z := fun z hz => by simp [keys] at hz
  have hTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true := (tr_s1 hc pr.goal [] hnil hbg hgs).1
  have hr := known_ren hk
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hUd := unch_depth ((copyCtx e pl).states.map (·.name))
  have hlen : ((copyCtx e pl).states.map (·.name)).length = pl.file.states.length := by
    rw [List.length_map, hcs]
  have hlay := lay_len e plans pl hpl
  have hdTb : (Tb.fl (instPass pl).r []).depth + (costMax e plans + 4) + 2 ≤ 100000 := by
    rw [depth_fl _ hr]
    omega
  have hdTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).depth +
      (costMax e plans + 4) + 2 ≤ 100000 := by
    rw [depth_fl _ hr, depth_bp]
    omega
  constructor
  · exact propVerdict_ndN m _ _ (costMax e plans + 4)
      (by rw [hw]; exact known_safeA hplan hn hS hD hk) pr hs (s1_wideX hgs) (by omega) (by omega)
  · rw [hI]
    exact propVerdict_ndN m' _ _ (costMax e plans + 4)
      (by rw [hw']; exact flat_safeA hplan hn hS hD) _ hsb (s1_wideX (s1_wide hTg)) hdTb hdTg

/-- S2, A TEMPORAL PROPERTY OF A COPY WHOSE BODY READS A STEP INVARIANT OF ITS TEMPLATE BY NAME
HAS NO VERDICT `depth`, ON EITHER SIDE, under the two static depth bounds: a read of an
invariant by name needs the depth of its body (`propMax`), and the walked name is
`!unchanged && name` over the flat declaration `unchanged || P` (`depthS2`, `tw_named`). -/
theorem prop_copy_tn_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true)
    (hD2 : depthS2 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pl : Plan)
    (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (sh : TShape) (hkk : pr.kind = .temporal sh)
    (hw2 : pr.body.s2w (copyCtx e pl) (fun _ _ => false) = true)
    (hnb : (pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] &&
      pr.body.letHeadC (copyCtx e pl) []) = false)
    (hdep : 3 * pr.body.depth + (copyCtx e pl).states.length + 4 ≤ 100000)
    (hgs : pr.goal.s1 (okW (copyCtx e pl) (fun _ _ => false)) [] = true)
    (hgp : pr.goal.hasPrime = false) :
    (propVerdictR m (copyCtx e pl) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)).isDepth = false := by
  have hk : Known e plans (copyCtx e pl) (instPass pl) := Or.inr ⟨pl, hpl, rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk
  obtain ⟨_, hdg⟩ := depthS2_parts hD2 pl hpl pr hpr
  have hdb := depthS2_parts2 hD2 pl hpl pr hpr
  obtain ⟨Tb, hI, hdT, _, hNd, _⟩ := instProp_named hplan hn hS pl hpl pr hpr sh hkk hw2 hnb
    hdep hgs hgp (costMax e plans + 4) (propMax pl.file + 3)
  have hbg : ∀ z, z ∈ pr.goal.binders → (instPass pl).B z :=
    fun z hz => binders_prop pl.file pr hpr z (List.mem_append_right _ hz)
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (instPass pl).B z := fun z hz => by simp [keys] at hz
  have hTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true := (tr_s1 hc pr.goal [] hnil hbg hgs).1
  have hr := known_ren hk
  have hcs : (copyCtx e pl).states = pl.file.states := by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hUd := unch_depth ((copyCtx e pl).states.map (·.name))
  have hlen : ((copyCtx e pl).states.map (·.name)).length = pl.file.states.length := by
    rw [List.length_map, hcs]
  have hlen2 : (copyCtx e pl).states.length = pl.file.states.length := by rw [hcs]
  have hlay := lay_len e plans pl hpl
  have hSR := known_safeA hplan hn hS hD hk
  have hSF := flat_safeA hplan hn hS hD
  have hM : ∀ x q, (copyCtx e pl).find x = .prop q → q.kind = .invariant →
      q.body.depth + 3 ≤ propMax pl.file + 3 :=
    fun x q hq _ => Nat.add_le_add_right (le_propMax (find_prop pl.file x q hq).1) 3
  obtain ⟨hndR, hndF⟩ := hNd hSR hSF hM (by omega)
  have hT : termFuel = 100000 := rfl
  have hdTg : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).depth +
      (costMax e plans + 4) ≤ 99999 := by
    rw [depth_fl _ hr, depth_bp]
    omega
  have hdTg2 : ((pr.goal.bp (instPass pl).β []).fl (instPass pl).r []).depth < termFuel := by
    rw [depth_fl _ hr, depth_bp, hT]
    omega
  have hkb : (PropKind.temporal sh == PropKind.invariant) = false := rfl
  constructor
  · simp only [propVerdictR]
    rw [hkk, hw]
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    refine verdictOf_nd m _ _ _ _ _ ?_ ?_
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact hndR 99999 (by omega)
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact reading_ndN hSR 99999 pr.goal [] (by omega) (by rw [hT]; omega) (s1_wideX hgs)
  · rw [hI]
    simp only [propVerdictR]
    rw [hkk, hw']
    simp only [hkb, Bool.false_eq_true, ↓reduceIte]
    refine verdictOf_nd m' _ _ _ _ _ ?_ ?_
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact hndF 99999 (by omega)
    · rw [show deepFuel = 99999 + 1 from rfl]
      exact reading_ndN hSF 99999 _ [] hdTg hdTg2 (s1_wideX (s1_wide hTg))

/-- S2, A TEMPORAL PROPERTY OF A COPY that passes `propS2` HAS NO VERDICT `depth`, ON EITHER
SIDE, under the two static depth bounds. -/
theorem prop_copy_t_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true)
    (hD2 : depthS2 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pl : Plan)
    (hpl : pl ∈ plans) (pr : Property)
    (hpr : pr ∈ pl.file.props) (hpS : propS2 (copyCtx e pl) (fun _ _ => false) pr = true) :
    (propVerdictR m (copyCtx e pl) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (instProp pl pr)).isDepth = false := by
  obtain ⟨sh, hk, hgs, hgp, hcase⟩ := propS2_parts hpS
  rcases hcase with ⟨h0, _⟩ | ⟨_, hs, h1 | _⟩ | ⟨_, hw2, hdep⟩
  · exact absurd h0 (by simp [copyCtx, Ctx.path])
  · obtain ⟨hs1, hp⟩ := s1_down _ _ pr.body [] hs h1
    exact prop_copy_t0_nd hplan hn hS hD hw pl hpl pr hpr sh hk hs1 hp hgs hgp
  · exact prop_copy_tp_nd hplan hn hS hD hD2 hw hw' pl hpl pr hpr sh hk hs hgs hgp
  · cases hnb : (pr.body.s1 (okX (copyCtx e pl) (fun _ _ => false)) [] &&
        pr.body.letHeadC (copyCtx e pl) []) with
    | true =>
      simp only [Bool.and_eq_true] at hnb
      exact prop_copy_tp_nd hplan hn hS hD hD2 hw hw' pl hpl pr hpr sh hk hnb.1 hgs hgp
    | false =>
      exact prop_copy_tn_nd hplan hn hS hD hD2 hw hw' pl hpl pr hpr sh hk hw2 hnb (by omega) hgs hgp

/-- S2, A TEMPORAL PROPERTY OF THE ENTRY that passes `propS2` HAS NO VERDICT `depth`, ON EITHER
SIDE, under the static depth bound. -/
theorem prop_entry_t_nd {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true)
    (hD2 : depthS2 e plans = true) {m m' : Model}
    (hw : m.w = refWorld p e plans) (hw' : m'.w = flatWorld p e plans) (pr : Property)
    (hpr : pr ∈ e.props)
    (hpS : propS2 (entryCtxOf e) (entryOki plans) pr = true) :
    (propVerdictR m (entryCtxOf e) pr).isDepth = false ∧
      (propVerdictR m' (flatCtx [flatOf true {} p e plans]) (entryProp plans e pr)).isDepth =
        false := by
  have hk : Known e plans (entryCtxOf e) (entryPass e plans) := Or.inl ⟨rfl, rfl⟩
  have hc := flatten_copy hplan hn hS (plan_closed hplan) _ _ hk
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) _ _ hk
  obtain ⟨hdb, hdg⟩ := depthS2_entry hD2 pr hpr
  obtain ⟨sh, hkk, hgs, hgp, hcase⟩ := propS2_parts hpS
  have hs : pr.body.s1 (okX (entryCtxOf e) (entryOki plans)) [] = true := by
    rcases hcase with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h
    · exact absurd rfl h0
    · exact absurd rfl h0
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
  have hnil : ∀ z, z ∈ keys ([] : Scope) → (entryPass e plans).B z :=
    fun z hz => by simp [keys] at hz
  have hT : ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okF [flatOf true {} p e plans]) [] = true ∧
      ((pr.body.bp (entryPass e plans).β []).fl (entryPass e plans).r []).stepC
        (flatCtx [flatOf true {} p e plans]) [] = pr.body.stepC (entryCtxOf e) [] :=
    tr_x hA pr.body [] hnil hb hs
  have hTG : ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).s1
      (okS (flatCtx [flatOf true {} p e plans])) [] = true ∧
      ((pr.goal.bp (entryPass e plans).β []).fl (entryPass e plans).r []).hasPrime =
        pr.goal.hasPrime := tr_s1 hc pr.goal [] hnil hbg hgs
  have hr := known_ren hk
  have hdT1 : (entryPropS plans pr).body.depth + (costMax e plans + 4) + 2 ≤ 100000 := by
    rw [← hTb, depth_fl _ hr, depth_bp]
    omega
  have hdT2 : (entryPropS plans pr).goal.depth + (costMax e plans + 4) + 2 ≤ 100000 := by
    rw [← hTg, depth_fl _ hr, depth_bp]
    omega
  rw [hTb] at hT
  rw [hTg] at hTG
  constructor
  · exact propVerdict_ndN m _ _ (costMax e plans + 4)
      (by rw [hw]; exact known_safeA hplan hn hS hD hk) pr hs (s1_wideX hgs) (by omega) (by omega)
  · rw [entryProp_primeA hfN pr sh hkk hT.1 (s1_wideX (s1_wide hTG.1))]
    exact propVerdict_ndN m' _ _ (costMax e plans + 4)
      (by rw [hw']; exact flat_safeA hplan hn hS hD) _ hT.1 (s1_wideX (s1_wide hTG.1)) hdT1 hdT2

/-- STAGE S2, THE THEOREM ON `check` AS A WHOLE, WITH THE STATIC DEPTH BOUNDS. For a project
that `flatten` accepts, that passes the checks of stage S1 on the model (`stageS1Full`), on
the ranges (`stageRange`), on the names of the jobs (`stageNames`), on the fair lines
(`stageFair`) and the two static depth bounds (`depthS1`, `depthS2`): `check` of the project
and `check` of the flat project agree STRICTLY, for each budget. Both fail, or both give the
same count of reachable states and the same list of jobs up to the flat names, with one
verdict for each property that passes the check of stage S1 (`propS1`) or is a temporal
property of stage S2 (`propS2P`: `propS2`, bound names, states, primed names, a test of an
action with no parameter of the own module by name, for a copy a read of a step invariant of
its template by name; and `ownS`, for the entry a read `a.P` of a step invariant of a plain
instance). No hypothesis on a run is left. -/
theorem s2_state_jobs {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → stageRange e plans = true → stageNames e plans = true →
        stageFair e plans = true → depthS1 e plans = true → depthS2 e plans = true →
        ∀ budget, AgreeS (JobsRelBy (propS2P p) e plans) (check p budget) (check q budget)) := by
  obtain ⟨e, plans, he, hplan, hn, hq, H⟩ := jobs_by (propS2P p) h
  obtain ⟨e', plans', he', hplan', hq', HU⟩ := units_s1 h
  have hee : e' = e := by
    have h1 := he'.symm.trans he
    simpa using h1
  subst hee
  have hpp : plans' = plans := by
    have h1 := hplan'.symm.trans hplan
    cases h1
    rfl
  subst hpp
  refine ⟨e', plans', he, hplan, hq, fun hF hR hN hFair hD hD2 budget => ?_⟩
  have hF' := hF
  simp only [stageS1Full, Bool.and_eq_true] at hF'
  obtain ⟨⟨hS, _⟩, _⟩ := hF'
  obtain ⟨h1, h2⟩ := model_nd h he hplan hn hq hF hD budget
  refine H hF hR hN budget
    (fun m m' hm hm' hr => s2_lines he hplan hn hS hr (HU hF hFair budget m m' hm hm')) h1 h2
    (fun m m' _ _ hr => ?_)
  obtain ⟨h3, h4⟩ := range_nd hplan hn hS hR hD hr
  refine ⟨h3, h4, ?_⟩
  obtain ⟨hw, hw', _, _⟩ := hr
  refine lines_nd_by (propS2P p) (fun pr hpr hpS => ?_) (fun pl hpl pr hpr hpS => ?_)
  · have hpP : (propS12 (entryCtxOf e') (entryOki plans') pr ||
        ((entryCtxOf e').path.isEmpty && ownChk p pr)) = true := hpS
    rcases (Bool.or_eq_true _ _).mp hpP with hpS' | hO
    · have hpS'' : (propS1 (entryCtxOf e') (entryOki plans') pr ||
          propS2 (entryCtxOf e') (entryOki plans') pr) = true := hpS'
      rcases (Bool.or_eq_true _ _).mp hpS'' with a | b
      · exact prop_entry_nd hplan hn hS hD hw hw' pr hpr a
      · exact prop_entry_t_nd hplan hn hS hD hD2 hw hw' pr hpr b
    · have hO' := ((Bool.and_eq_true _ _).mp hO).2
      rw [ownChk_eq he hplan] at hO'
      rcases (Bool.or_eq_true _ _).mp hO' with hOs | hOa
      · exact prop_entry_to_nd hplan hn hS hD hD2 hw hw' pr hpr hOs
      · exact prop_entry_ta_nd hplan hn hS hD hD2 hw hw' pr hpr hOa
  · have hpP : (propS12 (copyCtx e' pl) (fun _ _ => false) pr ||
        ((copyCtx e' pl).path.isEmpty && ownChk p pr)) = true := hpS
    rcases (Bool.or_eq_true _ _).mp hpP with hpS' | hO
    · have hpS'' : (propS1 (copyCtx e' pl) (fun _ _ => false) pr ||
          propS2 (copyCtx e' pl) (fun _ _ => false) pr) = true := hpS'
      rcases (Bool.or_eq_true _ _).mp hpS'' with a | b
      · exact prop_copy_nd hplan hn hS hD hw pl hpl pr hpr a
      · exact prop_copy_t_nd hplan hn hS hD hD2 hw hw' pl hpl pr hpr b
    · have hO' := ((Bool.and_eq_true _ _).mp hO).1
      simp [copyCtx, Ctx.path] at hO'

/-- STAGE S2, THE THEOREM OF THE STAGE (`s2_jobs`). For a project that `flatten` accepts, that
passes the checks of stage S1 on the model (`stageS1Full`), on the ranges (`stageRange`), on
the names of the jobs (`stageNames`), on the fair lines (`stageFair`) and the two static depth
bounds (`depthS1`, `depthS2`): `check` of the project and `check` of the flat project agree
STRICTLY, for each budget; each job that passes the check of the stage (`propS2P`) has one
verdict on the two sides, and no such job has the verdict `depth`. `propS2P` holds for: a
property of stage S1; a temporal property of the entry or of a plain copy over bound names,
states, primed names and tests of actions with no parameter of the own module by name
(`propS2`), for a copy also a read of a step invariant of its template by name under `!`,
`&&`, `||`, `=>` (its body may test an action, or be the name of another such invariant:
`invS`, `invS2`); and for the entry a read `a.P` of such a step invariant of a plain instance,
the name of a formula of the owner or of an alias of one (`ownS`), and a test `a.go` of an
action with no parameter of a plain instance (`ownA`). Limit: the theorem gives no verdict
for a property outside `propS2P`; the forms that are outside it are listed with their counts
(a read by name at a side of `==`, `!=`, `<=>`, a test with
arguments, a name in the scope of a binder of a step value or in the body of a quantifier, the
module alone that reads its own step invariant by name, a longer chain of names). The statement is
the statement of `s2_state_jobs` with the check of the stage as it stands. -/
theorem s2_jobs {p q : Project} (h : flatten p = .ok q) :
    ∃ e plans, p.files.filter (·.name == p.entry) = [e] ∧ plan p e = .ok plans ∧
      q = { files := [flatOf true {} p e plans], entry := e.name } ∧
      (stageS1Full e plans = true → stageRange e plans = true → stageNames e plans = true →
        stageFair e plans = true → depthS1 e plans = true →
        depthS2 e plans = true →
        ∀ budget, AgreeS (JobsRelBy (propS2P p) e plans) (check p budget) (check q budget)) :=
  s2_state_jobs h

end Talia.Ref
