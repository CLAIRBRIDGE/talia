import Talia.Ref.DepthRun

/-!
# Stage S2: the static depth bound of a test of an action by name

A read of a state needs four levels. A test of an action by name runs the body of the action:
it needs the cost of the action in the cost table of `DepthS1.lean`. So a context that reads
actions by name is safe from the depth `costMax + 4` on (`SafeN`), where `costMax` is the
largest cost of an action of the model. `depthS2` is the decidable check that each property
of a module is that far below the depth bounds.

- `act_read_nd_ref`, `act_read_nd_flat`: a test of an action by name is no failure for depth,
  in the copy and in the flat module.
- `flat_act_inv`: an action with no parameter of the flat module is the flat action of an
  action of the entry or of a copy.
- `known_safeA`, `flat_safeA`: the contexts are safe for the wider names.
-/

namespace Talia.Ref

/-- THE LARGEST COST OF AN ACTION of the model, in the cost table of the check `depthS1`. -/
def costMax (e : File) (plans : List Plan) : Nat :=
  ((actTable e plans).map (fun kb => costOf (costTable e plans) kb.1)).foldl max 0

/-- A number of a list is at most the maximum of the list. -/
theorem foldl_max_le : ∀ (l : List Nat) (a x : Nat), x ∈ l ∨ x ≤ a → x ≤ l.foldl max a
  | [], a, x, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | y :: l, a, x, h => by
    simp only [List.foldl_cons]
    refine foldl_max_le l (max a y) x ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with h' | h'
      · exact Or.inr (h' ▸ Nat.le_max_right _ _)
      · exact Or.inl h'
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- The cost of an action of the model is at most `costMax`. -/
theorem le_costMax {e : File} {plans : List Plan} {kb : ActKey × List Stmt}
    (h : kb ∈ actTable e plans) : costOf (costTable e plans) kb.1 ≤ costMax e plans :=
  foldl_max_le _ 0 _ (Or.inl (List.mem_map.mpr ⟨kb, h, rfl⟩))

/-- THE LARGEST DEPTH OF THE BODY OF A PROPERTY of a file: the cost of a read of an invariant
of the file by name. -/
def propMax (f : File) : Nat := (f.props.map (·.body.depth)).foldl max 0

/-- The body of a property of a file is at most `propMax` deep. -/
theorem le_propMax {f : File} {pr : Property} (h : pr ∈ f.props) :
    pr.body.depth ≤ propMax f :=
  foldl_max_le _ 0 _ (Or.inl (List.mem_map.mpr ⟨pr, h, rfl⟩))

/-- THE LARGEST DEPTH OF THE BODY OF A PROPERTY of the module of an instance: the cost of a read
of an invariant of an instance by its owner (`a.P`). -/
def propMaxAll (plans : List Plan) : Nat := (plans.map (fun pl => propMax pl.file)).foldl max 0

/-- The largest body of a property of the module of an instance is at most `propMaxAll`. -/
theorem le_propMaxAll {plans : List Plan} {pl : Plan} (h : pl ∈ plans) :
    propMax pl.file ≤ propMaxAll plans :=
  foldl_max_le _ 0 _ (Or.inl (List.mem_map.mpr ⟨pl, h, rfl⟩))

/-- THE ROOM FOR A FORMULA OF THE OWNER READ BY ITS NAME: the deepest body of a property of the
entry, the count of the states of the model (`unchanged` of an instance) and 11 (two levels for an
alias, `r { q }`, and the floors of `RdO`). -/
def ownK (e : File) (plans : List Plan) : Nat := propMax e + (layS1 e plans).length + 11

/-- THE STATIC DEPTH BOUND OF STAGE S2, a decidable check on the project and its plans: the
body and the goal of each property of the entry, with the largest cost of an action
(`costMax`) and the room `depthSlack`, are at most the depth bounds (a test of an action of
the entry by name); for the body of a property of the entry the room `ownK` is taken two
times (a formula of the owner read by its name, on the two sides), with the count of the
states and the largest body of a property of the module of an instance (`propMaxAll`: a read
`a.P` by the owner); the body and the goal of each property of a module, with the count of the
states of the model,
the largest cost of an action (`costMax`) and the room `depthSlack`, are at most the depth
bounds; for the body the depth is taken three times (the reading of both signs of `==`, `!=`,
`<=>` makes the walked term up to three times deeper), the count of the states two times, and
the largest body of a property of the module is added (`propMax`: a read of an invariant by
name, and the walked name `!unchanged && name` over the flat `unchanged || P`). With it a test of an action by
name and a read of a step invariant by name in a temporal property of a copy do not end at
the depth bound, in the copy or in the flat module. -/
def depthS2 (e : File) (plans : List Plan) : Bool :=
  e.props.all (fun pr =>
    decide (3 * pr.body.depth + 2 * ownK e plans + (layS1 e plans).length + costMax e plans +
      propMaxAll plans + depthSlack ≤ deepFuel) &&
    decide (pr.goal.depth + costMax e plans + depthSlack ≤ deepFuel)) &&
  plans.all (fun pl => pl.file.props.all (fun pr =>
    decide (3 * pr.body.depth + 2 * (layS1 e plans).length + costMax e plans + propMax pl.file +
      depthSlack + 5 ≤ deepFuel) &&
    decide (pr.goal.depth + (layS1 e plans).length + costMax e plans + depthSlack ≤ deepFuel)))

/-- What `depthS2` says, in numbers. -/
theorem depthS2_parts {e : File} {plans : List Plan} (h : depthS2 e plans = true) (pl : Plan)
    (hpl : pl ∈ plans) (pr : Property) (hpr : pr ∈ pl.file.props) :
    pr.body.depth + (layS1 e plans).length + costMax e plans + 8 ≤ 100000 ∧
      pr.goal.depth + (layS1 e plans).length + costMax e plans + 8 ≤ 100000 := by
  simp only [depthS2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, depthSlack,
    deepFuel] at h
  have h' := h.2 pl hpl pr hpr
  exact ⟨by omega, h'.2⟩

/-- What `depthS2` says of a property of the entry, in numbers: the body and the goal with the
cost of an action (a test of an action of the entry by name). -/
theorem depthS2_entry {e : File} {plans : List Plan} (h : depthS2 e plans = true)
    (pr : Property) (hpr : pr ∈ e.props) :
    pr.body.depth + costMax e plans + 8 ≤ 100000 ∧
      pr.goal.depth + costMax e plans + 8 ≤ 100000 := by
  simp only [depthS2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, depthSlack,
    deepFuel] at h
  have h' := h.1 pr hpr
  exact ⟨by omega, h'.2⟩

/-- What `depthS2` says of a body of a property of the entry that reads step invariants of its
instances, in numbers: the room `ownK` two times, `unchanged` of an instance, the cost of an
action and the body of an invariant of an instance. -/
theorem depthS2_entry2 {e : File} {plans : List Plan} (h : depthS2 e plans = true)
    (pr : Property) (hpr : pr ∈ e.props) :
    3 * pr.body.depth + 2 * ownK e plans + (layS1 e plans).length + costMax e plans +
      propMaxAll plans + 8 ≤ 100000 := by
  simp only [depthS2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, depthSlack,
    deepFuel] at h
  exact (h.1 pr hpr).1

/-- What `depthS2` says of a body that reads invariants by name, in numbers: the walked body
(two times `unchanged`), the cost of an action and the body of an invariant of the module. -/
theorem depthS2_parts2 {e : File} {plans : List Plan} (h : depthS2 e plans = true) (pl : Plan)
    (hpl : pl ∈ plans) (pr : Property) (hpr : pr ∈ pl.file.props) :
    3 * pr.body.depth + 2 * (layS1 e plans).length + costMax e plans + propMax pl.file + 13 ≤
      100000 := by
  simp only [depthS2, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, depthSlack,
    deepFuel] at h
  exact (h.2 pl hpl pr hpr).1

/-- AN ACTION OF THE STAGE IS IN THE TABLE OF THE ACTIONS under the key of its copy. -/
theorem act_table {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    {c : Ctx} {π : Pass} (hk : Known e plans c π) (x : String) (hx : okAct c [] x = true) :
    ∃ act, c.find x = .action act ∧ act.params = [] ∧
      ((keyOf c, x), act.body) ∈ actTable e plans := by
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) c π hk
  obtain ⟨c', π', act, _, hdes, hfa, hmem, _, _⟩ :=
    known_call hplan hn hS hk [] x (hA.okc x hx)
  have hcc : c' = c := by
    have h0 : (Except.ok c : Res Ctx) = Except.ok c' := hdes 0
    exact (Except.ok.inj h0).symm
  subst hcc
  obtain ⟨a0, ha0, hp0⟩ := okAct_action hx
  have hae : a0 = act := by
    rw [hfa] at ha0
    cases ha0
    rfl
  subst hae
  exact ⟨_, hfa, hp0, hmem⟩

/-- A TEST OF AN ACTION BY NAME IN A COPY IS NO FAILURE FOR DEPTH, from the depth
`costMax + 3` on: the body runs with no failure for depth from its need on (`exec_nd_ref`),
and its need is at most the cost of the action. -/
theorem act_read_nd_ref {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true) {c : Ctx} {π : Pass}
    (hk : Known e plans c π) (x : String) (hx : okAct c [] x = true) (m : Nat)
    (hm : costMax e plans ≤ m) (primed : Bool) (s t : St) :
    NoDeep (readName (refWorld p e plans) (m + 3) c [] x primed s t) := by
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) c π hk
  obtain ⟨π', act, hk', hfa, hpar, _, _, hSb⟩ := hA.act x hx
  obtain ⟨act2, hfa2, _, hmem⟩ := act_table hplan hn hS hk x hx
  have hae : act2 = act := by
    rw [hfa] at hfa2
    cases hfa2
    rfl
  rw [hae] at hmem
  obtain ⟨_, _, hTab, _⟩ := depthS1_parts hD
  obtain ⟨hT1, hT2⟩ := hTab _ hmem
  have hle := le_costMax hmem
  have hemp : act.params.isEmpty = true := by
    rw [hpar]
    rfl
  have hl2 : (([] : List String).length != ([] : List Int).length) = false := rfl
  have hex : NoDeep (exec (refWorld p e plans) (m + 1) c [] act.body s {}) :=
    exec_nd_ref hplan hn hS _ hTab (m + 1) c π' hk' act.body [] s {} hSb hT2 (by
      have h1 : sNeed (costOf (costTable e plans)) (keyOf c) act.body ≤
          costOf (costTable e plans) (keyOf c, x) := hT1
      have h2 : costOf (costTable e plans) (keyOf c, x) ≤ costMax e plans := hle
      omega)
  cases primed with
  | true =>
    simp only [readName, hfa, ↓reduceIte]
    nd_leaf
  | false =>
    simp only [readName, hfa, hemp, Bool.false_eq_true, ↓reduceIte]
    refine NoDeep.bind ?_ (fun _ _ => NoDeep.ok _)
    simp only [actionTest, descend, pure_bind, hfa, hl2, hpar, Bool.false_eq_true, ↓reduceIte]
    refine NoDeep.bind hex (fun ps _ => ?_)
    refine anyM_nd _ _ (fun q => ?_)
    simp only [stepMatches, hA.base.nomaps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact NoDeep.bind (applyLoop_nd _ _ _ _) (fun _ _ => NoDeep.ok _)

/-- A TEST OF THE FLAT ACTION OF AN ACTION OF A COPY IS NO FAILURE FOR DEPTH, from the depth
`costMax + 3` on: the flat body is the body after the two passes, and it runs with no failure
for depth from the need of the body of the PROJECT on (`exec_nd_flat`). -/
theorem act_read_nd_flat {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (hD : depthS1 e plans = true) {c : Ctx} {π : Pass}
    (hk : Known e plans c π) (x : String) (hx : okAct c [] x = true) (m : Nat)
    (hm : costMax e plans ≤ m) (primed : Bool) (s t : St) :
    NoDeep (readName (flatWorld p e plans) (m + 3) (flatCtx [flatOf true {} p e plans]) []
      (fl2 c.path x) primed s t) := by
  have hA := flatten_copyA hplan hn hS (plan_closed hplan) c π hk
  obtain ⟨π', act, hk', hfa, hpar, hfq, hBb, hSb⟩ := hA.act x hx
  obtain ⟨act2, hfa2, _, hmem⟩ := act_table hplan hn hS hk x hx
  have hae : act2 = act := by
    rw [hfa] at hfa2
    cases hfa2
    rfl
  rw [hae] at hmem
  obtain ⟨_, _, hTab, _⟩ := depthS1_parts hD
  obtain ⟨hT1, hT2⟩ := hTab _ hmem
  have hle := le_costMax hmem
  have hl2 : (([] : List String).length != ([] : List Int).length) = false := rfl
  have hfm : (flatCtx [flatOf true {} p e plans]).maps = none := rfl
  have hex : NoDeep (exec (flatWorld p e plans) (m + 1) (flatCtx [flatOf true {} p e plans])
      (mapSc π'.β []) (flStmts π'.r (keys (mapSc π'.β []))
        (bpStmts π'.β (keys ([] : Scope)) act.body)) s {}) :=
    exec_nd_flat hplan hn hS _ hTab (m + 1) c π' hk' act.body [] s {}
      (fun z hz => by simp [keys] at hz) hBb hSb hT2 (by
        have h1 : sNeed (costOf (costTable e plans)) (keyOf c) act.body ≤
            costOf (costTable e plans) (keyOf c, x) := hT1
        have h2 : costOf (costTable e plans) (keyOf c, x) ≤ costMax e plans := hle
        omega)
  cases primed with
  | true =>
    simp only [readName, hfq, ↓reduceIte]
    nd_leaf
  | false =>
    simp only [readName, hfq, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte]
    refine NoDeep.bind ?_ (fun _ _ => NoDeep.ok _)
    simp only [actionTest, descend, pure_bind, hfq, hl2, Bool.false_eq_true, ↓reduceIte]
    refine NoDeep.bind hex (fun ps _ => ?_)
    refine anyM_nd _ _ (fun q => ?_)
    simp only [stepMatches, hfm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact NoDeep.bind (applyLoop_nd _ _ _ _) (fun _ _ => NoDeep.ok _)

/-- AN ACTION WITH NO PARAMETER OF THE FLAT MODULE IS THE FLAT ACTION OF AN ACTION OF THE
MODEL: an action of the entry under its name, or an action of the module of an instance under
its flat name. -/
theorem flat_act_inv {p : Project} {e : File} {plans : List Plan}
    (hplan : plan p e = .ok plans) (hn : namesOk e plans (flatOf true {} p e plans) = true)
    (hS : stageS1 e plans = true) (y : String)
    (hy : okAct (flatCtx [flatOf true {} p e plans]) [] y = true) :
    ∃ c π x, Known e plans c π ∧ okAct c [] x = true ∧ y = fl2 c.path x := by
  have hK := flatten_copy hplan hn hS (plan_closed hplan)
  obtain ⟨a', hf, hpar'⟩ := okAct_action hy
  obtain ⟨hmem, hname⟩ := find_action (flatOf true {} p e plans) y a' hf
  have hm : a' ∈ (entryFile true {} plans e).actions ++
      (plans.map (fun pl => instFile true {} pl.inst.name pl.args pl.file)).flatMap
        (·.actions) := hmem
  have key : ∀ (c : Ctx) (π : Pass) (x : String), Known e plans c π → π.okc [] x = true →
      y = fl2 c.path x → ∃ c π x, Known e plans c π ∧ okAct c [] x = true ∧ y = fl2 c.path x := by
    intro c π x hk hokc hyx
    obtain ⟨_, c', π', act, _, hdesc, hfa, hfq, _, _, _, _⟩ := (hK c π hk).call [] x hokc
    have hcc : c' = c := by
      rcases hdesc 1 with hd | ⟨er, _, hd⟩
      · have hd' : (Except.ok c : Res Ctx) = Except.ok c' := hd
        exact (Except.ok.inj hd').symm
      · have hd' : (Except.ok c : Res Ctx) = Except.error er := hd
        cases hd'
    rw [hcc] at hfa hfq
    rw [← hyx, hf] at hfq
    have hp : act.params = [] := by
      cases hfq
      have h1 : act.params.map π'.β = [] := hpar'
      exact List.map_eq_nil_iff.mp h1
    exact ⟨c, π, x, hk, by simp [okAct, hfa, hp], hyx⟩
  rcases List.mem_append.mp hm with h1 | h2
  · have h1' : a' ∈ e.actions.map (fun act =>
        (⟨act.name, act.params, flStmts (entryPass e plans).r act.params act.body⟩ :
          Action)) := h1
    obtain ⟨act, hact, rfl⟩ := List.mem_map.mp h1'
    refine key (entryCtxOf e) (entryPass e plans) act.name (Or.inl ⟨rfl, rfl⟩) ?_ hname.symm
    show e.actions.any (·.name == act.name) = true
    exact List.any_eq_true.mpr ⟨act, hact, by simp⟩
  · obtain ⟨f, hf', haf⟩ := List.mem_flatMap.mp h2
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hf'
    have haf' : a' ∈ (pl.file.actions.map (bpAction (bName pl.file.declNames))).map
        (fun act => (⟨flatName pl.inst.name act.name, act.params,
          flStmts (tmplRen pl.inst.name pl.file.declNames pl.args) act.params act.body⟩ :
            Action)) := haf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf'
    obtain ⟨act, hact, rfl⟩ := List.mem_map.mp hb
    refine key (copyCtx e pl) (instPass pl) act.name (Or.inr ⟨pl, hpl, rfl, rfl⟩) ?_ hname.symm
    show instOkc pl.file [] act.name = true
    simp only [instOkc, List.isEmpty_nil, Bool.true_and]
    exact List.any_eq_true.mpr ⟨act, hact, by simp⟩

/-- EACH COPY OF THE REFERENCE IS A SAFE CONTEXT FOR THE WIDER NAMES, with the bound
`costMax + 4` on its reads: a state is read from the depth 4 on, a test of an action by name
from the depth `costMax + 4` on. -/
theorem known_safeA {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (hD : depthS1 e plans = true) {c : Ctx} {π : Pass} (hk : Known e plans c π) :
    SafeN (refWorld p e plans) c (okX c π.oki) (costMax e plans + 4) := by
  have hsafe := known_safe hplan hn hS hk
  have hcopy := flatten_copy hplan hn hS (plan_closed hplan) c π hk
  refine { nomaps := hsafe.nomaps, noinst := hsafe.noinst, static := static2_copy hcopy,
           reads := fun n hn4 path x hok => ?_, four := by omega }
  rcases okX_cases hok with h1 | h2
  · exact hsafe.reads n (by omega) path x h1
  · have hp := okAct_nil h2
    subst hp
    refine ⟨fun seg hseg => by simp at hseg, fun primed s t => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp only [decls, plainPath, List.map_nil]
    exact act_read_nd_ref hplan hn hS hD hk x h2 k (by omega) primed s t

/-- THE FLAT MODULE IS A SAFE CONTEXT FOR ITS STATES AND ITS ACTIONS WITH NO PARAMETER, with
the bound `costMax + 4` on its reads. -/
theorem flat_safeA {p : Project} {e : File} {plans : List Plan} (hplan : plan p e = .ok plans)
    (hn : namesOk e plans (flatOf true {} p e plans) = true) (hS : stageS1 e plans = true)
    (hD : depthS1 e plans = true) :
    SafeN (flatWorld p e plans) (flatCtx [flatOf true {} p e plans])
      (okF [flatOf true {} p e plans]) (costMax e plans + 4) := by
  have hown := safe_own (flatWorld p e plans) (flatCtx [flatOf true {} p e plans]) rfl
    (Or.inl rfl)
  refine { nomaps := rfl, noinst := Or.inl rfl, static := static2_own _ _,
           reads := fun n hn4 path x hok => ?_, four := by omega }
  rcases okX_cases hok with h1 | h2
  · exact hown.reads n (by omega) path x (okW_none h1)
  · have hp := okAct_nil h2
    subst hp
    refine ⟨fun seg hseg => by simp at hseg, fun primed s t => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    obtain ⟨c, π, y, hk, hy, rfl⟩ := flat_act_inv hplan hn hS x h2
    simp only [decls, plainPath, List.map_nil]
    exact act_read_nd_flat hplan hn hS hD hk y hy k (by omega) primed s t

end Talia.Ref
