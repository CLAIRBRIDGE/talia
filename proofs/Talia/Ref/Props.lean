import Talia.Ref.Steps
import Talia.Ref.Temporal

/-!
# The properties of stage S1 in the flat module

For a project of stage S1 that `flatten` accepts, each property of the entry and of each copy
(a state invariant, a step invariant, a `reach`) has in the flat module a property of the same
kind, and the verdicts agree on each pair of models with related graphs (`prop_entry`,
`prop_copy`). The verdict comes from `verdictOf_agree` (`Graph.lean`); the readings come from
`step_invariant_copy`, `declared_same_frame` (`Frame.lean`) and `state_formula_copy`
(`Stage1.lean`).
-/

namespace Talia.Ref

/-- THE PROPERTIES OF STAGE S1: an invariant (a state invariant or a step invariant), or a
`reach` that reads no step; the body is a term of stage S1; the goal is a term of stage S1
that reads no step. -/
def propS1 (c : Ctx) (oki : Path → String → Bool) (pr : Property) : Bool :=
  (pr.kind == .invariant || (pr.kind == .reach && !pr.body.hasPrime)) &&
    pr.body.s1 (okW c oki) [] && pr.goal.s1 (okW c oki) [] && !pr.goal.hasPrime

/-- What `propS1` says. -/
theorem propS1_parts {c : Ctx} {oki : Path → String → Bool} {pr : Property}
    (h : propS1 c oki pr = true) :
    ((pr.kind = .invariant) ∨ (pr.kind = .reach ∧ pr.body.hasPrime = false)) ∧
      pr.body.s1 (okW c oki) [] = true ∧ pr.goal.s1 (okW c oki) [] = true ∧
      pr.goal.hasPrime = false := by
  simp only [propS1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hk, hs⟩, hg⟩, hgp⟩ := h
  refine ⟨?_, hs, hg, hgp⟩
  cases hkk : pr.kind with
  | invariant => exact Or.inl rfl
  | reach =>
    refine Or.inr ⟨rfl, ?_⟩
    rcases hk with hk | hk
    · rw [hkk] at hk
      cases hk
    · exact hk.2
  | temporal sh =>
    rw [hkk] at hk
    rcases hk with hk | hk
    · cases hk
    · cases hk.1
  | refused r =>
    rw [hkk] at hk
    rcases hk with hk | hk
    · cases hk
    · cases hk.1

/-- The binders of a property are binders of its file. -/
theorem binders_prop (f : File) (pr : Property) (h : pr ∈ f.props) (z : String)
    (hz : z ∈ pr.body.binders ++ pr.goal.binders) : z ∈ f.binders := by
  unfold File.binders
  repeat apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨pr, h, hz⟩

/-- For a term of a stage, "is a step formula" is "reads a primed name". -/
theorem isStep_g (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk p files ok) (tm : Term) (hs : tm.s1 ok [] = true) :
    isStep p files tm = tm.hasPrime := by
  simp only [isStep, primT_g p files ok hst tm [] hs, namedT_g p files ok hst deepFuel tm [] hs,
    Bool.or_false]

/-- For a term of stage S1 that reads only states of its module, "is a step formula" is
"reads a primed name". -/
theorem isStep_s1 (p : Project) (c : Ctx) (tm : Term) (hs : tm.s1 (okS c) [] = true) :
    isStep p c.files tm = tm.hasPrime :=
  isStep_g p c.files (okS c) (static_own p c) tm hs

/-- The table of the owner, for each column: the entry of a plan is found by its name. -/
theorem lookup_plans_g {α : Type} (f : Plan → α) : ∀ (plans : List Plan),
    (plans.map (·.inst.name)).Nodup → ∀ pl, pl ∈ plans →
      (plans.map (fun pl => (pl.inst.name, f pl))).lookup pl.inst.name = some (f pl)
  | [], _, pl, h => by simp at h
  | q :: plans, hn, pl, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      simp
    · have hne : (pl.inst.name == q.inst.name) = false := by
        cases hk : (pl.inst.name == q.inst.name) with
        | false => rfl
        | true =>
          exfalso
          have e : pl.inst.name = q.inst.name := by simpa using hk
          exact hn.1 (e ▸ List.mem_map.mpr ⟨pl, h1, rfl⟩)
      simp only [List.map_cons, List.lookup_cons, hne]
      exact lookup_plans_g f plans hn.2 pl h1

/-! ## A step invariant is a step name -/

/-- The walk of `step_names` finds a primed name after the binder pass. -/
theorem stepT_prime (β : String → String) (steps : List String) : ∀ (tm : Term)
    (bs bs0 : List String), tm.hasPrime = true → stepT true steps bs (tm.bp β bs0) = true := by
  intro tm
  induction tm with
  | ref path x primed =>
    intro bs bs0 hp
    simp only [Term.hasPrime] at hp
    subst hp
    simp [Term.bp, stepT]
  | call path x args => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | enabled path x args => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | refuse r => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | unreachable r => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | int v => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | bool b => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | setNil => intro bs bs0 hp; simp [Term.hasPrime] at hp
  | un op a ih =>
    intro bs bs0 hp
    simp only [Term.hasPrime] at hp
    simp only [Term.bp, stepT, ih bs bs0 hp]
  | bin op a b iha ihb =>
    intro bs bs0 hp
    simp only [Term.hasPrime, Bool.or_eq_true] at hp
    simp only [Term.bp, stepT, Bool.or_eq_true]
    rcases hp with h | h
    · exact Or.inl (iha bs bs0 h)
    · exact Or.inr (ihb bs bs0 h)
  | ite c0 a b ihc iha ihb =>
    intro bs bs0 hp
    simp only [Term.hasPrime, Bool.or_eq_true] at hp
    simp only [Term.bp, stepT, Bool.or_eq_true]
    rcases hp with (h | h) | h
    · exact Or.inl (Or.inl (ihc bs bs0 h))
    · exact Or.inl (Or.inr (iha bs bs0 h))
    · exact Or.inr (ihb bs bs0 h)
  | letE x v b ihv ihb =>
    intro bs bs0 hp
    simp only [Term.hasPrime, Bool.or_eq_true] at hp
    simp only [Term.bp, stepT, Bool.or_eq_true]
    rcases hp with h | h
    · exact Or.inl (ihv bs bs0 h)
    · exact Or.inr (ihb _ _ h)
  | range lo hi iha ihb =>
    intro bs bs0 hp
    simp only [Term.hasPrime, Bool.or_eq_true] at hp
    simp only [Term.bp, stepT, Bool.or_eq_true]
    rcases hp with h | h
    · exact Or.inl (iha bs bs0 h)
    · exact Or.inr (ihb bs bs0 h)
  | setCons e r iha ihb =>
    intro bs bs0 hp
    simp only [Term.hasPrime, Bool.or_eq_true] at hp
    simp only [Term.bp, stepT, Bool.or_eq_true]
    rcases hp with h | h
    · exact Or.inl (iha bs bs0 h)
    · exact Or.inr (ihb bs bs0 h)
  | quant all x dom body iha ihb =>
    intro bs bs0 hp
    simp only [Term.hasPrime, Bool.or_eq_true] at hp
    simp only [Term.bp, stepT, Bool.or_eq_true]
    rcases hp with h | h
    · exact Or.inl (iha bs bs0 h)
    · exact Or.inr (ihb _ _ h)

/-- One round of `step_names` keeps each name. -/
theorem stepRound_mono (props : List Property) : ∀ (acc : List String) (x : String),
    x ∈ acc → x ∈ stepRound true props acc := by
  unfold stepRound
  induction props with
  | nil => intro acc x h; exact h
  | cons q qs ih =>
    intro acc x h
    simp only [List.foldl_cons]
    refine ih _ x ?_
    split
    · exact List.mem_append_left _ h
    · exact h

/-- One round of `step_names` adds each invariant whose body reads a primed name. -/
theorem stepRound_adds (props : List Property) : ∀ (acc : List String) (q : Property),
    q ∈ props → q.kind = .invariant → (∀ steps, stepT true steps [] q.body = true) →
    q.name ∈ stepRound true props acc := by
  induction props with
  | nil => intro acc q h; simp at h
  | cons q0 qs ih =>
    intro acc q h hk hst
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      have hm : q.name ∈ (if q.kind == .invariant && !acc.contains q.name && stepT true acc [] q.body
          then acc ++ [q.name] else acc) := by
        by_cases hin : q.name ∈ acc
        · split
          · exact List.mem_append_left _ hin
          · exact hin
        · have hc : (q.kind == .invariant && !acc.contains q.name && stepT true acc [] q.body) =
              true := by
            rw [hk, hst acc]
            simp [hin, show (PropKind.invariant == PropKind.invariant) = true from rfl]
          rw [if_pos hc]
          simp
      have := stepRound_mono qs _ q.name hm
      simpa only [stepRound, List.foldl_cons] using this
    · have := ih (if q0.kind == .invariant && !acc.contains q0.name && stepT true acc [] q0.body
        then acc ++ [q0.name] else acc) q h1 hk hst
      simpa only [stepRound, List.foldl_cons] using this

/-- The rounds of `step_names` keep each name. -/
theorem iter_mono (props : List Property) (x : String) : ∀ (n : Nat) (acc : List String),
    x ∈ acc → x ∈ iter (stepRound true props) n acc
  | 0, _, h => h
  | n + 1, acc, h => iter_mono props x n _ (stepRound_mono props acc x h)

/-- A STEP INVARIANT IS A STEP NAME: an invariant of the template whose body reads a primed
name is in `stepNames` of the template after the binder pass. So it gets its frame. -/
theorem stepNames_has (m : File) (pr : Property) (hpr : pr ∈ m.props)
    (hk : pr.kind = .invariant) (hp : pr.body.hasPrime = true) :
    pr.name ∈ stepNames true (bpFile m) := by
  have hq : bpProp (bName m.declNames) pr ∈ (bpFile m).props :=
    List.mem_map.mpr ⟨pr, hpr, rfl⟩
  have h1 := stepRound_adds (bpFile m).props ((bpFile m).actions.map (·.name))
    (bpProp (bName m.declNames) pr) hq hk
    (fun steps => stepT_prime (bName m.declNames) steps pr.body [] [] hp)
  exact iter_mono (bpFile m).props pr.name (bpFile m).props.length
    (stepRound true (bpFile m).props ((bpFile m).actions.map (·.name))) h1

/-! ## The flat property of a property -/

/-- The flat property of a property of the module of an instance that is no temporal
property: the binder pass, the frame of a step invariant, the rename. -/
def instPropS (pl : Plan) (pr : Property) : Property :=
  let q := frameProp (stepNames true (bpFile pl.file)) ((bpFile pl.file).states.map (·.name))
    (bpProp (bName pl.file.declNames) pr)
  { name := flatName pl.inst.name q.name, kind := q.kind,
    body := q.body.fl (tmplRen pl.inst.name pl.file.declNames pl.args) [],
    goal := q.goal.fl (tmplRen pl.inst.name pl.file.declNames pl.args) [] }

/-- THE FLAT PROPERTY of a property of the module of an instance (`instFile`): the binder
pass; then the walk for a temporal property, the frame of a step invariant for each other
kind; then the rename. -/
def instProp (pl : Plan) (pr : Property) : Property :=
  match pr.kind with
  | .temporal _ =>
    let q := twProp (copyTW true {} (bpFile pl.file)) (bpProp (bName pl.file.declNames) pr)
    { name := flatName pl.inst.name q.name, kind := q.kind,
      body := q.body.fl (tmplRen pl.inst.name pl.file.declNames pl.args) [],
      goal := q.goal.fl (tmplRen pl.inst.name pl.file.declNames pl.args) [] }
  | _ => instPropS pl pr

/-- A property that is no temporal property has the flat property of stage S1. -/
theorem instProp_nt (pl : Plan) (pr : Property) (hk : ∀ sh, pr.kind ≠ .temporal sh) :
    instProp pl pr = instPropS pl pr := by
  unfold instProp
  split
  · rename_i sh heq
    exact absurd heq (hk sh)
  · rfl

/-- The properties of the file of an instance. -/
theorem inst_props (pl : Plan) :
    (instFile true {} pl.inst.name pl.args pl.file).props = pl.file.props.map (instProp pl) := by
  show ((bpFile pl.file).props.map _) = _
  rw [show (bpFile pl.file).props = pl.file.props.map (bpProp (bName pl.file.declNames)) from rfl,
    List.map_map]
  rfl

/-- The property of the entry after the rename of the owner alone: the flat property of a
property of stage S1 (`entryProp_s1`). -/
def entryPropS (plans : List Plan) (pr : Property) : Property :=
  renProp (entryRen (plans.map (fun pl => (pl.inst.name, pl.file.declNames)))) pr

/-- The walk of the owner for an entry and its plans. -/
def entryW (plans : List Plan) (e : File) : TW :=
  ownerTW true {} plans (e.props.map (entryPropS plans))

/-- THE FLAT PROPERTY of a property of the entry (`entryFile`): the rename of the owner;
then, when an instance has a framed step invariant, the walk of a temporal property or of an
invariant. -/
def entryProp (plans : List Plan) (e : File) (pr : Property) : Property :=
  if (entryW plans e).names.isEmpty then entryPropS plans pr
  else
    match pr.kind with
    | .temporal _ => twProp (entryW plans e) (entryPropS plans pr)
    | .invariant => twInv (entryW plans e) (entryPropS plans pr)
    | _ => entryPropS plans pr

/-- The properties of the flat file: those of the entry, then those of each instance. -/
theorem flat_props (p : Project) (e : File) (plans : List Plan) :
    (flatOf true {} p e plans).props =
      e.props.map (entryProp plans e) ++
        plans.flatMap (fun pl => pl.file.props.map (instProp pl)) := by
  have h : (flatOf true {} p e plans).props = (entryFile true {} plans e).props ++
      (plans.map (fun pl => instFile true {} pl.inst.name pl.args pl.file)).flatMap (·.props) := rfl
  rw [h, List.flatMap_map]
  simp only [inst_props]
  rfl

/-- The name of a property after the frame. -/
theorem frameProp_name (steps states : List String) (pr : Property) :
    (frameProp steps states pr).name = pr.name := by
  unfold frameProp
  split <;> rfl

/-- The flat name of a property of a copy. -/
theorem instProp_name (pl : Plan) (pr : Property) :
    (instProp pl pr).name = flatName pl.inst.name pr.name := by
  unfold instProp
  split
  · exact congrArg (flatName pl.inst.name) (twProp_name _ _)
  · show flatName _ (frameProp _ _ _).name = _
    rw [frameProp_name]
    rfl

/-- The name of a property of the entry in the flat file. -/
theorem entryProp_name (plans : List Plan) (e : File) (pr : Property) :
    (entryProp plans e pr).name = pr.name := by
  unfold entryProp
  split
  · rfl
  · split
    · exact twProp_name _ _
    · exact twInv_name _ _
    · rfl

/-- The names of the properties of the flat file: the names of the entry, then the flat names
of each instance. -/
theorem flat_prop_names (p : Project) (e : File) (plans : List Plan) :
    (flatOf true {} p e plans).props.map (·.name) =
      e.props.map (·.name) ++
        plans.flatMap (fun pl => pl.file.props.map (fun pr => flatName pl.inst.name pr.name)) := by
  rw [flat_props, List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · exact List.map_congr_left (fun pr _ => entryProp_name plans e pr)
  · congr 1
    funext pl
    rw [List.map_map]
    exact List.map_congr_left (fun pr _ => instProp_name pl pr)

/-! ## The walk of the owner on a property of stage S1 -/

/-- A name with no entry in a table. -/
theorem lookup_absent {β : Type} : ∀ (l : List (String × β)) (x : String),
    (∀ kv, kv ∈ l → kv.1 ≠ x) → l.lookup x = none
  | [], _, _ => rfl
  | (k, v) :: l, x, h => by
    have hne : (x == k) = false := by simpa using (h (k, v) (by simp)).symm
    simp only [List.lookup_cons, hne]
    exact lookup_absent l x (fun kv hkv => h kv (by simp [hkv]))

/-- A state of a file with distinct names is no property of the file. -/
theorem state_not_prop (f : File) (hn : f.allNames.Nodup) (x : String)
    (hx : x ∈ f.states.map (·.name)) : x ∉ f.props.map (·.name) := by
  have h1 := nodup_left _ _ (nodup_left _ _ hn)
  have h2 := List.nodup_append.mp h1
  intro hp
  refine h2.2.2 x ?_ x hp rfl
  repeat apply List.mem_append_left
  exact hx

/-- One round of the formulas of the owner adds only names of the properties. -/
theorem formRound_keys (names : List String) (P : String → Prop) :
    ∀ (props : List Property) (acc : List (String × Term)),
      (∀ q, q ∈ props → P q.name) → (∀ kv, kv ∈ acc → P kv.1) →
      ∀ kv, kv ∈ formRound names props acc → P kv.1 := by
  intro props
  induction props with
  | nil => intro acc _ ha kv h; exact ha kv h
  | cons q qs ih =>
    intro acc hp ha kv h
    have h' : kv ∈ formRound names qs
        (if q.kind == .invariant && (acc.lookup q.name).isNone &&
            (freeNames [] q.body).any (fun x => names.contains x || (acc.lookup x).isSome)
          then acc ++ [(q.name, q.body)] else acc) := h
    refine ih _ (fun q' hq' => hp q' (List.mem_cons_of_mem _ hq')) ?_ kv h'
    intro kv2 hkv2
    split at hkv2
    · rcases List.mem_append.mp hkv2 with h1 | h1
      · exact ha kv2 h1
      · have e1 : kv2 = (q.name, q.body) := by simpa using h1
        subst e1
        exact hp q (by simp)
    · exact ha kv2 hkv2

/-- The rounds of the formulas of the owner add only names of the properties. -/
theorem formIter_keys (names : List String) (P : String → Prop) (props : List Property)
    (hp : ∀ q, q ∈ props → P q.name) : ∀ (n : Nat) (acc : List (String × Term)),
    (∀ kv, kv ∈ acc → P kv.1) → ∀ kv, kv ∈ iter (formRound names props) n acc → P kv.1
  | 0, _, ha => ha
  | n + 1, acc, ha => formIter_keys names P props hp n _ (formRound_keys names P props acc hp ha)

/-- Each framed step invariant that the walk of the owner knows is the flat name of a
property of an instance. -/
theorem entryW_names (plans : List Plan) (e : File) (y : String)
    (hy : y ∈ (entryW plans e).names) :
    y ∈ plans.flatMap (fun pl => pl.file.props.map (fun pr => flatName pl.inst.name pr.name)) := by
  have hy' : y ∈ (plans.flatMap (fun pl =>
      (framedNames true (bpFile pl.file)).map (fun x => (flatName pl.inst.name x,
        unchOf ((bpFile pl.file).states.map (fun d => flatName pl.inst.name d.name)))))).map
          (·.1) := hy
  obtain ⟨yu, hm, rfl⟩ := List.mem_map.mp hy'
  obtain ⟨pl, hpl, hm2⟩ := List.mem_flatMap.mp hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm2
  have hx' : x ∈ ((bpFile pl.file).props.filter (fun q => q.kind == .invariant &&
      (stepNames true (bpFile pl.file)).contains q.name)).map (·.name) := hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx'
  have hq' : q ∈ pl.file.props.map (bpProp (bName pl.file.declNames)) :=
    (List.mem_filter.mp hq).1
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq'
  exact List.mem_flatMap.mpr ⟨pl, hpl, List.mem_map.mpr ⟨pr, hpr, rfl⟩⟩

/-- Each formula of the owner has the name of a property of the entry. -/
theorem entryW_formulas (plans : List Plan) (e : File) (kv : String × Term)
    (h : kv ∈ (entryW plans e).formulas) : kv.1 ∈ e.props.map (·.name) := by
  refine formIter_keys (entryW plans e).names (fun k => k ∈ e.props.map (·.name))
    (e.props.map (entryPropS plans)) (fun q hq => ?_) _ [] (fun kv h => by simp at h) kv h
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨pr, hpr, rfl⟩

/-- THE WALK OF THE OWNER KEEPS A PROPERTY OF STAGE S1: an invariant or a `reach` of the entry
whose body, after the rename, reads only bound names and states of the flat file is in the
flat file the property after the rename. A state of the flat file is no framed step
invariant and no formula of the owner: the names of the flat file are distinct. -/
theorem entryProp_s1 {p : Project} {e : File} {plans : List Plan}
    (hfN : (flatOf true {} p e plans).allNames.Nodup) (pr : Property)
    (hk : pr.kind = .invariant ∨ pr.kind = .reach)
    (hs : (entryPropS plans pr).body.s1 (okS (flatCtx [flatOf true {} p e plans])) [] = true) :
    entryProp plans e pr = entryPropS plans pr := by
  have hok : ∀ path x, okS (flatCtx [flatOf true {} p e plans]) path x = true →
      (entryW plans e).names.contains x = false ∧ (entryW plans e).formulas.lookup x = none := by
    intro path x hx
    have hp := okS_nil hx
    subst hp
    obtain ⟨d, hd⟩ := okS_state hx
    obtain ⟨hdm, hdn⟩ := find_state (flatOf true {} p e plans) x d hd
    have hnp := state_not_prop _ hfN x (List.mem_map.mpr ⟨d, hdm, hdn⟩)
    rw [flat_prop_names] at hnp
    refine ⟨?_, lookup_absent _ x (fun kv hkv hkx => ?_)⟩
    · cases hc : (entryW plans e).names.contains x with
      | false => rfl
      | true =>
        exact absurd (List.mem_append_right _ (entryW_names plans e x (by simpa using hc))) hnp
    · exact hnp (List.mem_append_left _ (hkx ▸ entryW_formulas plans e kv hkv))
  unfold entryProp
  split
  · rfl
  · rcases hk with hk | hk
    · rw [hk]
      exact twInv_plain (entryW plans e) rfl _ hok _ hs
    · rw [hk]

/-- The names of the states of a file after the binder pass. -/
theorem bp_state_names (m : File) :
    (bpFile m).states.map (·.name) = m.states.map (·.name) := by
  simp [bpFile, List.map_map]

/-- `unchanged` after the rename of a copy: each state under its flat name. -/
theorem unch_fl (a : String) (ds : List String) : ∀ xs : List String,
    (∀ x, x ∈ xs → ds.contains x = true) →
    (unchOf xs).fl (tmplRen a ds []) [] = unchOf (xs.map (flatName a))
  | [], _ => rfl
  | [x], h => by
    have hx : x ∈ ds := by simpa using h x (by simp)
    simp [unchOf, Term.fl, tmplRen, hx]
  | x :: x2 :: rest, h => by
    have ih := unch_fl a ds (x2 :: rest) (fun z hz => h z (by simp [hz]))
    rw [unchOf_cons, List.map_cons, List.map_cons, unchOf_cons, ← List.map_cons]
    have hx : x ∈ ds := by simpa using h x (by simp)
    simp only [Term.fl, ih]
    simp [tmplRen, hx]

/-- A state of a file is a declared name of the file. -/
theorem state_decl (m : File) (d : StateDecl) (hd : d ∈ m.states) :
    m.declNames.contains d.name = true := by
  have h : d.name ∈ m.declNames := by
    unfold File.declNames
    repeat apply List.mem_append_left
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  simpa using h

/-- THE FLAT PROPERTY OF A STEP INVARIANT of a copy: `unchanged || P'` under the flat name. -/
theorem instProp_step (pl : Plan) (pr : Property) (hargs : pl.args = [])
    (hk : pr.kind = .invariant) (hin : pr.name ∈ stepNames true (bpFile pl.file)) :
    (instProp pl pr).kind = .invariant ∧
      (instProp pl pr).body = .bin .or
        (unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name)))
        ((pr.body.bp (instPass pl).β []).fl (instPass pl).r []) ∧
      (instProp pl pr).goal = (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] := by
  rw [instProp_nt pl pr (fun sh h => by rw [hk] at h; cases h)]
  have hU : (unchOf (pl.file.states.map (·.name))).fl
      (tmplRen pl.inst.name pl.file.declNames []) [] =
      unchOf (pl.file.states.map (fun d => flatName pl.inst.name d.name)) := by
    have h := unch_fl pl.inst.name pl.file.declNames (pl.file.states.map (·.name))
      (fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        exact state_decl pl.file d hd)
    rw [List.map_map] at h
    exact h
  have hf : frameProp (stepNames true (bpFile pl.file)) ((bpFile pl.file).states.map (·.name))
      (bpProp (bName pl.file.declNames) pr) =
      { bpProp (bName pl.file.declNames) pr with
        body := .bin .or (unchOf ((bpFile pl.file).states.map (·.name)))
          (pr.body.bp (bName pl.file.declNames) []) } := by
    unfold frameProp
    rw [if_pos]
    · rfl
    · show (pr.kind == .invariant && (stepNames true (bpFile pl.file)).contains pr.name) = true
      rw [hk]
      simp [hin, show (PropKind.invariant == PropKind.invariant) = true from rfl]
  have hI : instPropS pl pr =
      { name := flatName pl.inst.name pr.name, kind := pr.kind,
        body := (Term.bin .or (unchOf ((bpFile pl.file).states.map (·.name)))
          (pr.body.bp (bName pl.file.declNames) [])).fl
            (tmplRen pl.inst.name pl.file.declNames pl.args) [],
        goal := (pr.goal.bp (bName pl.file.declNames) []).fl
          (tmplRen pl.inst.name pl.file.declNames pl.args) [] } := by
    unfold instPropS
    rw [hf]
    rfl
  rw [hI, hargs, hk]
  refine ⟨rfl, ?_, rfl⟩
  simp only [Term.fl]
  rw [bp_state_names, hU]
  rfl

/-- THE FLAT PROPERTY OF A STATE INVARIANT OR A `reach` of a copy: the property after the two
passes, with no frame. -/
theorem instProp_plain (pl : Plan) (pr : Property) (hargs : pl.args = [])
    (hk : (pr.kind = .invariant ∧ pr.name ∉ stepNames true (bpFile pl.file)) ∨ pr.kind = .reach) :
    (instProp pl pr).kind = pr.kind ∧
      (instProp pl pr).body = (pr.body.bp (instPass pl).β []).fl (instPass pl).r [] ∧
      (instProp pl pr).goal = (pr.goal.bp (instPass pl).β []).fl (instPass pl).r [] := by
  rw [instProp_nt pl pr (fun sh h => by rcases hk with ⟨hk, _⟩ | hk <;> rw [hk] at h <;> cases h)]
  have hf : frameProp (stepNames true (bpFile pl.file)) ((bpFile pl.file).states.map (·.name))
      (bpProp (bName pl.file.declNames) pr) = bpProp (bName pl.file.declNames) pr := by
    unfold frameProp
    rw [if_neg]
    show ¬ (pr.kind == .invariant && (stepNames true (bpFile pl.file)).contains pr.name) = true
    rcases hk with ⟨_, hnot⟩ | hk
    · simp [hnot]
    · rw [hk]
      simp [show (PropKind.reach == PropKind.invariant) = false from rfl]
  have hI : instPropS pl pr =
      { name := flatName pl.inst.name pr.name, kind := pr.kind,
        body := (pr.body.bp (bName pl.file.declNames) []).fl
          (tmplRen pl.inst.name pl.file.declNames pl.args) [],
        goal := (pr.goal.bp (bName pl.file.declNames) []).fl
          (tmplRen pl.inst.name pl.file.declNames pl.args) [] } := by
    unfold instPropS
    rw [hf]
    rfl
  rw [hI, hargs]
  refine ⟨?_, rfl, rfl⟩
  rcases hk with ⟨hk, _⟩ | hk <;> rw [hk] <;> rfl

/-! ## The verdict of a property on the two sides -/

/-- The declaration of a state invariant is the reading of its body. -/
theorem declared_state (w : World) (n : Nat) (c : Ctx) (pr : Property)
    (h : isStep w.proj c.files pr.body = false) :
    declared w (n + 1) c pr = reading w n c [] pr.body := by
  simp only [declared, h, Bool.false_eq_true, ↓reduceIte]

/-- THE VERDICT OF A PROPERTY ON THE TWO SIDES, from its readings: an invariant or a `reach`
of one kind on the two sides, with the same answer to "is a step formula", has verdicts that
agree when the framed readings agree on each pair of states of the graph. -/
theorem propVerdict_agree {φ : Label → Label} {ψ : String → String} {Inv : St → Prop}
    {m m' : Model} (hg : GraphRel φ ψ Inv m.g m'.g) (hd : m'.allowDeadlock = m.allowDeadlock)
    (w w' : World) (hw : m.w = w) (hw' : m'.w = w')
    (c c' : Ctx) (pr pr' : Property) (hk : pr'.kind = pr.kind)
    (hkk : pr.kind = .invariant ∨ pr.kind = .reach)
    (hst : isStep w'.proj c'.files pr'.body = isStep w.proj c.files pr.body)
    (hgst : isStep w'.proj c'.files pr'.goal = isStep w.proj c.files pr.goal)
    (hinv : pr.kind = .invariant → ∀ s t, Inv s → Inv t →
      Agree ((declared w deepFuel c pr).rd .framed s t)
        ((declared w' deepFuel c' pr').rd .framed s t))
    (hreach : pr.kind = .reach → ∀ s t, Inv s → Inv t →
      Agree ((reading w deepFuel c [] pr.body).rd .framed s t)
        ((reading w' deepFuel c' [] pr'.body).rd .framed s t))
    (hgoal : ∀ s, Inv s → Agree ((reading w deepFuel c [] pr.goal).rd .framed s s)
      ((reading w' deepFuel c' [] pr'.goal).rd .framed s s)) :
    VAgree (propVerdictR m c pr) (propVerdictR m' c' pr') := by
  subst hw
  subst hw'
  simp only [propVerdictR]
  rw [hk, hst, hgst]
  rcases hkk with h | h
  · rw [h]
    simp only [show (PropKind.invariant == PropKind.invariant) = true from rfl, ↓reduceIte]
    exact verdictOf_agree hg hd .invariant _ _ _ _ _ _ (hinv h) hgoal
      (fun hf => by simp [readsFair] at hf)
  · rw [h]
    simp only [show (PropKind.reach == PropKind.invariant) = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    exact verdictOf_agree hg hd .reach _ _ _ _ _ _ (hreach h) hgoal
      (fun hf => by simp [readsFair] at hf)

/-! ## The static refusal and the verdict from the readings -/

/-- A PROPERTY OF STAGE S1 HAS NO STATIC REFUSAL: it is no temporal property, and its body
reads only states, so it reads no step invariant of an instance (`ownerT`). -/
theorem signRefusal_s1 (p : Project) (files : List File) (ok : Path → String → Bool)
    (hst : StaticOk p files ok) (pr : Property) (hs : pr.body.s1 ok [] = true)
    (h : ∀ sh, pr.kind ≠ .temporal sh) : signRefusal p files pr = none := by
  unfold signRefusal
  split
  · rename_i sh hk
    exact absurd hk (h sh)
  · simp only [ownerT_g p files ok hst deepFuel pr.body [] hs, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- A property that is no temporal property has no static refusal in a template that declares
no instance (`ownerCtx`; the flat module is one). -/
theorem signRefusal_noinst (p : Project) (files : List File) (pr : Property)
    (ho : ownerCtx files = false) (h : ∀ sh, pr.kind ≠ .temporal sh) :
    signRefusal p files pr = none := by
  unfold signRefusal
  split
  · rename_i sh hk
    exact absurd hk (h sh)
  · simp only [ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- THE VERDICTS OF TWO PROPERTIES WITH NO STATIC REFUSAL AGREE when the verdicts of their
readings agree. -/
theorem propVerdict_lift (m m' : Model) (c c' : Ctx) (pr pr' : Property)
    (h1 : signRefusal m.w.proj c.files pr = none)
    (h2 : signRefusal m'.w.proj c'.files pr' = none)
    (h : VAgree (propVerdictR m c pr) (propVerdictR m' c' pr')) :
    VAgree (propVerdict m c pr) (propVerdict m' c' pr') := by
  rw [propVerdict_none m c pr h1, propVerdict_none m' c' pr' h2]
  exact h

/-- The flat property of a property of a copy that is no temporal property is no temporal
property. -/
theorem instProp_kind_nt (pl : Plan) (pr : Property) (hk : ∀ sh, pr.kind ≠ .temporal sh) :
    ∀ sh, (instProp pl pr).kind ≠ .temporal sh := by
  intro sh
  rw [instProp_nt pl pr hk]
  show (frameProp _ _ (bpProp _ pr)).kind ≠ _
  unfold frameProp
  split
  · exact hk sh
  · exact hk sh

/-- The flat property of a property of the entry that is no temporal property is no temporal
property. -/
theorem entryProp_kind_nt (plans : List Plan) (e : File) (pr : Property)
    (hk : ∀ sh, pr.kind ≠ .temporal sh) : ∀ sh, (entryProp plans e pr).kind ≠ .temporal sh := by
  intro sh
  unfold entryProp
  split
  · exact hk sh
  · split
    · rename_i sh' heq
      exact absurd heq (hk sh')
    · unfold twInv
      split
      · exact hk sh
      · exact fun h => PropKind.noConfusion h
    · exact hk sh

/-- A property of stage S1 is no temporal property. -/
theorem propS1_nt {c : Ctx} {oki : Path → String → Bool} {pr : Property}
    (h : propS1 c oki pr = true) : ∀ sh, pr.kind ≠ .temporal sh := by
  intro sh hk
  rcases (propS1_parts h).1 with h1 | ⟨h1, _⟩
  · rw [hk] at h1
    cases h1
  · rw [hk] at h1
    cases h1

end Talia.Ref
