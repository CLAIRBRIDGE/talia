import Talia.Ref.System

/-!
# Stage S1: the job "types and ranges"

The job `<structural>` (`rangeVerdict`) says that each state with a range is inside it in each
reachable state. The reference asks it for each context and each state of the context; the
flat module asks it for each of its states. `range_s1` states: for two related models
(`ModelRel`, the conclusion of `s1_model`) the two verdicts agree, when each bound of a range
is a term of stage S1 with no binder (`stageRange`, a check that Lean decides).

The parts: the flat states in the order of the reference (`flat_states`), one state on the
two sides (`rangeState_agree`), and `allM` over the contexts of the reference against `allM`
over the states of the flat module (`allM_app_agree`).
-/

namespace Talia.Ref

/-! ## `allM` on the two sides -/

/-- Agreement passes through `allM` over one list. -/
theorem allM_same {α : Type} (f g : α → Res Bool) : ∀ l : List α,
    (∀ a, a ∈ l → Agree (f a) (g a)) → Agree (l.allM f) (l.allM g)
  | [], _ => by
    simp only [List.allM]
    exact Agree.rfl
  | a :: l, h => by
    simp only [List.allM]
    refine Agree.bind (h a (by simp)) (fun b => ?_)
    cases b
    · exact Agree.rfl
    · exact allM_same f g l (fun x hx => h x (by simp [hx]))

/-- `allM` with two functions that are equal on the list. -/
theorem allM_congr {α : Type} (f g : α → Res Bool) : ∀ l : List α,
    (∀ a, a ∈ l → f a = g a) → l.allM f = l.allM g
  | [], _ => by simp only [List.allM]
  | a :: l, h => by
    simp only [List.allM]
    rw [h a (by simp), allM_congr f g l (fun x hx => h x (by simp [hx]))]

/-- `allM` over one context is the check of that context. -/
theorem allM_single {α : Type} (f : α → Res Bool) (a : α) {X : Res Bool} (h : Agree X (f a)) :
    Agree X ([a].allM f) := by
  simp only [List.allM]
  rcases h with ⟨u, v, h1, h2, huv⟩ | ⟨e, e', h1, h2⟩ | ⟨e, he, h1 | h1⟩
  · rw [h1, h2]
    subst huv
    cases u <;> exact AgreeR.ok rfl
  · rw [h1, h2]
    exact AgreeR.err _ _
  · rw [h1]
    exact AgreeR.deepL he _
  · rw [h1]
    exact AgreeR.deepR he _

/-- THE STATES OF ONE CONTEXT, THEN THE REST, against one list: `allM` over the states of a
context and then `k`, and `allM` over the flat states of that context followed by the flat
states of the rest. -/
theorem allM_app_agree {α α' : Type} (φ : α → α') (f : α → Res Bool) (g' : α' → Res Bool)
    (k : Bool → Res Bool) (rest : List α') (hk : Agree (k true) (rest.allM g'))
    (hf : k false = pure false) :
    ∀ l : List α, (∀ a, a ∈ l → Agree (f a) (g' (φ a))) →
      Agree (l.allM f >>= k) ((l.map φ ++ rest).allM g')
  | [], _ => by
    simp only [List.allM, List.map_nil, List.nil_append, pure_bind]
    exact hk
  | a :: l, h => by
    simp only [List.allM, List.map_cons, List.cons_append, bind_assoc]
    refine Agree.bind (h a (by simp)) (fun b => ?_)
    cases b
    · show Agree (k false) (pure false)
      rw [hf]
      exact Agree.rfl
    · exact allM_app_agree φ f g' k rest hk hf l (fun x hx => h x (by simp [hx]))

/-! ## The flat states -/

/-- The range of a state after the two passes. -/
def rangeOf (π : Pass) (rg : Option (Term × Term)) : Option (Term × Term) :=
  rg.map (fun r => ((r.1.bp π.β []).fl π.r [], (r.2.bp π.β []).fl π.r []))

/-- THE FLAT STATE of a state of a context: its flat name, and its range after the two
passes. -/
def flatState (c : Ctx) (π : Pass) (d : StateDecl) : StateDecl :=
  { name := fl2 c.path d.name, range := rangeOf π d.range, kind := d.kind }

/-- `flatMap` with two functions that are equal on the list. -/
theorem flatMap_ext {α β : Type} (F G : α → List β) : ∀ l : List α,
    (∀ a, a ∈ l → F a = G a) → l.flatMap F = l.flatMap G
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_ext F G l (fun x hx => h x (by simp [hx]))]

/-- The states of the file of an instance. -/
theorem inst_states (e : File) (pl : Plan) (hargs : pl.args = []) :
    (instFile true {} pl.inst.name pl.args pl.file).states =
      pl.file.states.map (flatState (copyCtx e pl) (instPass pl)) := by
  show ((bpFile pl.file).states.map _) = _
  rw [show (bpFile pl.file).states = pl.file.states.map (fun d =>
      ({ d with range := d.range.map (fun r => (r.1.bp (bName pl.file.declNames) [],
        r.2.bp (bName pl.file.declNames) [])) } : StateDecl)) from rfl, List.map_map, hargs]
  refine List.map_congr_left (fun d _ => ?_)
  cases hr : d.range <;> simp [flatState, rangeOf, hr, instPass, copyCtx, Ctx.path, fl2]

/-- THE STATES OF THE FLAT FILE: those of the entry, then those of each instance, each as
the flat state of its state. -/
theorem flat_states (p : Project) (e : File) (plans : List Plan)
    (hargs : ∀ pl, pl ∈ plans → pl.args = []) :
    (flatOf true {} p e plans).states =
      e.states.map (flatState (entryCtxOf e) (entryPass e plans)) ++
        plans.flatMap (fun pl => pl.file.states.map (flatState (copyCtx e pl) (instPass pl))) := by
  have h : (flatOf true {} p e plans).states = (entryFile true {} plans e).states ++
      (plans.map (fun pl => instFile true {} pl.inst.name pl.args pl.file)).flatMap
        (·.states) := rfl
  rw [h, List.flatMap_map]
  congr 1
  · show e.states.map _ = _
    refine List.map_congr_left (fun d _ => ?_)
    cases hr : d.range <;>
      simp [flatState, rangeOf, hr, entryPass, term_bp_id, entryCtxOf, Ctx.path, fl2]
  · exact flatMap_ext _ _ plans (fun pl hpl => inst_states e pl (hargs pl hpl))

/-! ## One state on the two sides -/

/-- The check of the range of one state of a context (the inner part of `rangeVerdict`). -/
def rangeState (m : Model) (c : Ctx) (d : StateDecl) : Res Bool :=
  match d.range with
  | none => pure true
  | some (lo, hi) => do
    let D := decls m.w deepFuel c
    let l ← eval .scopeFirst D termFuel [] #[] #[] lo >>= asInt
    let h ← eval .scopeFirst D termFuel [] #[] #[] hi >>= asInt
    m.g.states.toList.allM (fun s => do
      let v ← curState m.w deepFuel c d.name s
      pure (decide (l ≤ v) && decide (v ≤ h)))

/-- The check of the ranges of one context. -/
def rangeCtx (m : Model) (c : Ctx) : Res Bool :=
  if c.maps.isSome then pure true else c.states.allM (rangeState m c)

/-- `rangeVerdict` in parts. -/
theorem rangeVerdict_eq (m : Model) (cs : List Ctx) :
    rangeVerdict m cs =
      match cs.allM (rangeCtx m) with
      | .ok true => if m.blocked then .deadlock else .holds
      | .ok false => .counterexample
      | .error e => refusal e := rfl

/-- THE RANGE OF ONE STATE AGREES: for a linked copy and a state of it whose bounds are terms
of the stage with no binder, the check of the range in the reference and the check of the
range of the flat state give one answer, on one list of reachable states. -/
theorem rangeState_agree {K : Ctx → Pass → Prop} {w w' : World} {fs : List File} {c : Ctx}
    {π : Pass} (hc : Copy K w w' fs c π) {m m' : Model} (hw : m.w = w) (hw' : m'.w = w')
    (hst : m'.g.states = m.g.states) (d : StateDecl) (hok : okS c [] d.name = true)
    (hrg : ∀ rg, d.range = some rg →
      rg.1.s1 (okW c π.oki) [] = true ∧ rg.2.s1 (okW c π.oki) [] = true ∧
        rg.1.binders = [] ∧ rg.2.binders = []) :
    Agree (rangeState m c d) (rangeState m' (flatCtx fs) (flatState c π d)) := by
  unfold rangeState
  cases hr : d.range with
  | none =>
    simp only [flatState, rangeOf, hr, Option.map_none]
    exact Agree.rfl
  | some rg =>
    obtain ⟨lo, hi⟩ := rg
    obtain ⟨hslo, hshi, hblo, hbhi⟩ := hrg (lo, hi) hr
    simp only [flatState, rangeOf, hr, Option.map_some]
    rw [hw, hw', hst]
    have hnil : ∀ z, z ∈ keys ([] : Scope) → π.B z := fun z hz => by simp [keys] at hz
    refine Agree.bind (Agree.bind (eval_ctx2 hc deepFuel deepFuel termFuel [] #[] #[] lo hnil
      (fun z hz => by rw [hblo] at hz; cases hz) hslo) (fun _ => Agree.rfl)) (fun l => ?_)
    refine Agree.bind (Agree.bind (eval_ctx2 hc deepFuel deepFuel termFuel [] #[] #[] hi hnil
      (fun z hz => by rw [hbhi] at hz; cases hz) hshi) (fun _ => Agree.rfl)) (fun h => ?_)
    refine allM_same _ _ _ (fun s _ => ?_)
    refine Agree.bind ?_ (fun _ => Agree.rfl)
    rw [show deepFuel = 99999 + 1 from rfl, curState_plain w _ c _ _ hc.nomaps,
      curState_plain w' _ (flatCtx fs) _ _ rfl]
    have hs : w'.lay.findIdx? (· == ((flatCtx fs).path, fl2 c.path d.name)) =
        w.lay.findIdx? (· == (c.path, d.name)) := hc.slot d.name hok
    rw [hs]
    exact slotRead_agree _ _ _ _

/-! ## The job -/

/-- The check on the ranges of one file: each bound is a term of the stage with no binder. -/
def rangeS1 (c : Ctx) (oki : Path → String → Bool) (f : File) : Bool :=
  f.states.all (fun d =>
    match d.range with
    | none => true
    | some rg => rg.1.s1 (okW c oki) [] && rg.2.s1 (okW c oki) [] &&
        rg.1.binders.isEmpty && rg.2.binders.isEmpty)

/-- THE CHECK OF STAGE S1 ON THE RANGES of the entry and of each module. -/
def stageRange (e : File) (plans : List Plan) : Bool :=
  rangeS1 (entryCtxOf e) (entryOki plans) e &&
    plans.all (fun pl => rangeS1 (copyCtx e pl) (fun _ _ => false) pl.file)

/-- What `rangeS1` says of one state. -/
theorem rangeS1_facts {c : Ctx} {oki : Path → String → Bool} {f : File}
    (h : rangeS1 c oki f = true) (d : StateDecl) (hd : d ∈ f.states) :
    ∀ rg, d.range = some rg →
      rg.1.s1 (okW c oki) [] = true ∧ rg.2.s1 (okW c oki) [] = true ∧
        rg.1.binders = [] ∧ rg.2.binders = [] := by
  intro rg hr
  have h1 := List.all_eq_true.mp h d hd
  simp only [hr, Bool.and_eq_true, List.isEmpty_iff] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- S1, THE JOB "TYPES AND RANGES". For two related models of a project of stage S1 that
`flatten` accepts, whose range bounds pass `stageRange`: the verdict of `<structural>` over
the contexts of the reference (the entry and each copy) and its verdict over the flat module
agree. -/
theorem range_s1 {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (hR : stageRange e plans = true) {m m' : Model} (hm : ModelRel p e plans m m') :
    VAgree (rangeVerdict m (entryCtxOf e :: plans.map (copyCtx e)))
      (rangeVerdict m' [flatCtx [flatOf true {} p e plans]]) := by
  obtain ⟨hw, hw', hg, hd⟩ := hm
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan)
  have hn' := hn
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hn'
  obtain ⟨⟨⟨⟨_, heN⟩, hpls⟩, _⟩, _⟩ := hn'
  have hS' := hS
  simp only [stageS1, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hS'
  have hargs : ∀ pl, pl ∈ plans → pl.args = [] := fun pl hpl => (hS'.1.2 pl hpl).1.1.1
  simp only [stageRange, Bool.and_eq_true, List.all_eq_true] at hR
  obtain ⟨hRe, hRp⟩ := hR
  have hst : m'.g.states = m.g.states := hg.1
  have hblk : m'.blocked = m.blocked := by
    simp only [Model.blocked, hd, hg.2.2.2.1]
  have hes : (entryCtxOf e).states = e.states := by simp [Ctx.states, entryCtxOf, Ctx.files]
  have hcs : ∀ pl : Plan, (copyCtx e pl).states = pl.file.states := fun pl => by
    simp [Ctx.states, copyCtx, Ctx.files]
  have hfs : (flatCtx [flatOf true {} p e plans]).states = (flatOf true {} p e plans).states := by
    simp [Ctx.states, flatCtx, Ctx.files]
  have key : Agree ((entryCtxOf e :: plans.map (copyCtx e)).allM (rangeCtx m))
      ([flatCtx [flatOf true {} p e plans]].allM (rangeCtx m')) := by
    refine allM_single _ _ ?_
    have hL : (entryCtxOf e :: plans.map (copyCtx e)).allM (rangeCtx m) =
        (entryCtxOf e :: plans.map (copyCtx e)).allM (fun c => c.states.allM (rangeState m c)) := by
      refine allM_congr _ _ _ (fun c hc => ?_)
      rcases List.mem_cons.mp hc with h1 | h1
      · subst h1
        rfl
      · obtain ⟨pl, _, h2⟩ := List.mem_map.mp h1
        subst h2
        rfl
    rw [hL]
    show Agree _ ((flatCtx [flatOf true {} p e plans]).states.allM
      (rangeState m' (flatCtx [flatOf true {} p e plans])))
    rw [hfs, flat_states p e plans hargs]
    have htail : ∀ ps : List Plan, (∀ pl, pl ∈ ps → pl ∈ plans) →
        Agree ((ps.map (copyCtx e)).allM (fun c => c.states.allM (rangeState m c)))
          ((ps.flatMap (fun pl => pl.file.states.map
            (flatState (copyCtx e pl) (instPass pl)))).allM
              (rangeState m' (flatCtx [flatOf true {} p e plans]))) := by
      intro ps
      induction ps with
      | nil =>
        intro _
        simp only [List.map_nil, List.allM, List.flatMap_nil]
        exact Agree.rfl
      | cons pl ps ih =>
        intro hps
        have hpl : pl ∈ plans := hps pl (by simp)
        have hc := hcopy (copyCtx e pl) (instPass pl) (Or.inr ⟨pl, hpl, rfl, rfl⟩)
        have hplN := (hpls pl hpl).1.1
        simp only [List.map_cons, List.allM, List.flatMap_cons]
        rw [hcs pl]
        refine allM_app_agree (flatState (copyCtx e pl) (instPass pl))
          (rangeState m (copyCtx e pl)) _ _ _ ?_ ?_ pl.file.states (fun d hd => ?_)
        · exact ih (fun q hq => hps q (by simp [hq]))
        · rfl
        · have hf : (copyCtx e pl).find d.name = .state d :=
            find_of_mem pl.file d.name (.state d) hplN (kinds_state pl.file d hd)
          exact rangeState_agree hc hw hw' hst d (by simp [okS, hf])
            (rangeS1_facts (hRp pl hpl) d hd)
    have hc := hcopy (entryCtxOf e) (entryPass e plans) (Or.inl ⟨rfl, rfl⟩)
    simp only [List.allM]
    rw [hes]
    refine allM_app_agree (flatState (entryCtxOf e) (entryPass e plans))
      (rangeState m (entryCtxOf e)) _ _ _ ?_ ?_ e.states (fun d hd => ?_)
    · exact htail plans (fun _ h => h)
    · rfl
    · have hf : (entryCtxOf e).find d.name = .state d :=
        find_of_mem e d.name (.state d) heN (kinds_state e d hd)
      exact rangeState_agree hc hw hw' hst d (by simp [okS, hf]) (rangeS1_facts hRe d hd)
  rw [rangeVerdict_eq, rangeVerdict_eq, hblk]
  rcases key with ⟨a, b, h1, h2, hab⟩ | ⟨e1, e2, h1, h2⟩ | ⟨e1, he, h1 | h1⟩
  · rw [h1, h2]
    subst hab
    exact Or.inl rfl
  · rw [h1, h2]
    show VAgree (refusal e1) (refusal e2)
    rcases refusal_cases e1 with k1 | ⟨r1, k1⟩
    · exact Or.inr (Or.inr (Or.inl k1))
    · rcases refusal_cases e2 with k2 | ⟨r2, k2⟩
      · exact Or.inr (Or.inr (Or.inr k2))
      · exact Or.inr (Or.inl ⟨r1, r2, k1, k2⟩)
  · rw [h1]
    exact Or.inr (Or.inr (Or.inl (refusal_deep he)))
  · rw [h1]
    exact Or.inr (Or.inr (Or.inr (refusal_deep he)))

end Talia.Ref
