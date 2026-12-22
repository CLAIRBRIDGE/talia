import Talia.Ref.TraceCheck

/-!
# The reference: the project of one spec and one scenario

Language reference,
"Properties and specs" and "Scenarios".

THE RULE. A model has specs and scenarios; each pair (spec, scenario) that the run rule gives is
one search (the checker: `src/plan/cases.rs`). The search of the pair `(S, C)` has
- the clauses of the spec `S` only: its fair clauses, its `allow Deadlock`, its action
  constraints (the checker reads each clause by the name of the spec: `src/explore/scenario.rs`,
  `src/explore/replay_fairness.rs`, `src/explore/graph_read.rs`);
- the value of each param of the template of the entry from the scenario `C`
  (`src/explore/scenario_bindings.rs`): here the param becomes a `const` with the term of the
  scenario (`withScenario`);
- everything else of the model unchanged (`selectProject_keeps`).
A model with no spec has the one spec `main` (`src/check/pipeline.rs`). A spec that runs no
scenario has the scenario of its own name, and then the model has no param (`src/plan/cases.rs`).

`checkClaim_sound` (`Maps.lean`, after the expansion of the maps): when the check of a trace of the pair `(S, C)` accepts it, `S` is a spec of
the model with no clause that the reference does not read, `C` a scenario that `S` runs, the project
of the pair keeps the model and has exactly the clauses of `S`, and THE TRACE IS A PATH of that
project: its first state is the initial state, each next state is a step of the `step` block from
the state before it (the names of the actions are not compared), no state before the last is
stopped by an action constraint of `S`, and the end shows the property (`EndFact`).

LIMITS. The readers are programs, not proved: the reader of the text (`Read.lean`: which spec and
which scenario the text declares, and the terms of a scenario, are its reading) and the reader of
the report (`TraceRead.lean`, `JsonText.lean`: the JSON, the spec, scenario and job of each claim,
the rebuild of each state from its changes, the value of each leaf by the kind of its state, and
the `stutter` rule). The proved part starts at the integer states that the reader gives the check.
The action names of the steps are not compared. A param of a file that
an instance also loads is refused when a scenario gives it a value. A clause of a spec that the
reference does not read (a state `constraint`, `view`, `symmetric`, `strong fair`, `allow
Stuttering`) is a refusal of the selected project, so a claim under such a spec is refused.

DIFFERENCES FROM THE CHECKER (none makes a wrong acceptance):
- A model with params and a spec that runs no scenario: the checker fails the whole plan
  (`src/plan/cases.rs`); here only the pairs of that spec are refused.
- `paramsOf` leaves out a param that the reader keeps in `unread` (a param with a range or a set
  type); such a param is refused when the text is read.
- A `run` that names no scenario of the model: an error of the checker (language reference,
  "Scenarios"); here a refusal of each pair of that spec.
- Lean looks for specs in the template of the entry only. The checker counts the specs of an
  instance module too: when two specs share a name it writes each with the name of its file
  (`src/plan/selection.rs`, `shown_names`). The reader of the report takes `ENTRY.S` as the spec `S`
  of the entry; a claim under a spec of a module (`M.S`) names no spec of the template and is
  rejected: a false rejection at worst, never a false acceptance.
-/

namespace Talia.Ref

/-! ## The rule -/

/-- The names of the files of the template of the entry. -/
def tmplNames (p : Project) : List String := (closure p p.entry).map (·.name)

/-- The specs of the template of the entry. -/
def specsOf (p : Project) : List SpecDecl := (closure p p.entry).flatMap (·.specDecls)

/-- The scenarios of the template of the entry. -/
def scenariosOf (p : Project) : List ScenarioDecl := (closure p p.entry).flatMap (·.scenarios)

/-- The params of the template of the entry. -/
def paramsOf (p : Project) : List String := (closure p p.entry).flatMap (·.params)

/-- THE SPEC NAMED `S`. A model with no spec has the one spec `main`, with no clause
(`src/check/pipeline.rs`). A name that the model does not declare is a claim of a spec that the
model does not have: a rejection. -/
def findSpec (p : Project) (S : String) : Res SpecDecl :=
  match specsOf p with
  | [] =>
    if S == "main" then .ok { name := "main" }
    else .error s!"rejected: the model has no spec named {S}"
  | sps =>
    match sps.filter (·.name == S) with
    | [sp] => .ok sp
    | [] => .error s!"rejected: the model has no spec named {S}"
    | _ => .error s!"refused: the spec {S} is declared twice"

/-- THE RUN RULE (`src/plan/cases.rs`): a scenario that the spec owns always runs; a scenario
with no owner runs when the spec has no `run` clause, or when a `run` clause names it. -/
def runsScenario (sp : SpecDecl) (sc : ScenarioDecl) : Bool :=
  match sc.owner with
  | some o => o == sp.name
  | none => sp.runs.isEmpty || sp.runs.contains sc.name

/-- THE SCENARIO `C` OF THE SPEC `sp`: its bindings. When the spec runs no scenario, the scenario
has the name of the spec and binds nothing, and a model with a param is refused (the checker:
"parameterized spec needs a scenario supplying its inputs"). -/
def findScenario (p : Project) (sp : SpecDecl) (C : String) : Res (List (String × Term)) :=
  let runs := (scenariosOf p).filter (runsScenario sp)
  if runs.isEmpty then
    if C != sp.name then .error s!"rejected: the spec {sp.name} runs no scenario {C}"
    else if !(paramsOf p).isEmpty then
      .error "refused: a param and no scenario that the spec runs (the checker refuses the model)"
    else .ok []
  else
    match runs.filter (·.name == C) with
    | [sc] => .ok sc.values
    | [] =>
      if (scenariosOf p).any (·.name == C) then
        .error s!"rejected: the spec {sp.name} does not run the scenario {C}"
      else .error s!"rejected: the model has no scenario {C}"
    | _ => .error s!"refused: the scenario {C} is declared twice"

/-- The value of each param of a list, from the bindings of a scenario: each param bound exactly
once (language reference, "Scenarios"). -/
def bindParams (binds : List (String × Term)) : List String → Option (List (String × Term))
  | [] => some []
  | x :: xs =>
    match binds.filter (·.1 == x), bindParams binds xs with
    | [b], some r => some ((x, b.2) :: r)
    | _, _ => none

/-- THE FILE OF THE SELECTED PROJECT. A file of the template of the entry: each param becomes a
`const` with the term of the scenario; the spec clauses are those of the selected spec when the
file declares it (`home`), else none. Any other file is unchanged. -/
def selFile (tmpl : List String) (home : Option String) (sp : SpecDecl)
    (binds : List (String × Term)) (f : File) : Option File :=
  if tmpl.contains f.name then
    match bindParams binds f.params with
    | none => none
    | some vals =>
      let own := home == some f.name
      some { f with
        consts := f.consts ++ vals
        params := []
        fairs := if own then sp.fairs else []
        allowDeadlock := own && sp.allowDeadlock
        constraints := if own then sp.constraints else []
        specs := if own then 1 else 0
        refusals := f.refusals ++ (if own then sp.refusals else []) }
  else some f

/-- `selFile` on each file. -/
def selFiles (g : File → Option File) : List File → Option (List File)
  | [] => some []
  | f :: fs =>
    match g f, selFiles g fs with
    | some f', some r => some (f' :: r)
    | _, _ => none

/-- The file of the template that declares the spec `S`. -/
def homeOf (p : Project) (S : String) : Option String :=
  ((closure p p.entry).find? (fun f => f.specDecls.any (·.name == S))).map (·.name)

/-- THE PROJECT OF THE PAIR `(S, C)`. -/
def selectProject (p : Project) (S C : String) : Res Project :=
  match findSpec p S with
  | .error e => .error e
  | .ok sp =>
    match findScenario p sp C with
    | .error e => .error e
    | .ok binds =>
      if !binds.all (fun b => (paramsOf p).contains b.1) then
        .error s!"refused: the scenario {C} binds a name that is no param of the model"
      else if !sp.runs.all (fun r => (scenariosOf p).any (·.name == r)) then
        -- The checker: "an unknown name in `run` ... is an error" (language reference).
        .error s!"refused: the spec {S} runs a scenario that the model does not declare"
      else if !(paramsOf p).isEmpty && p.files.any (fun f => !f.insts.isEmpty) then
        .error "refused: a scenario value for a param in a project with an instance (not in the reference yet)"
      else
        match selFiles (selFile (tmplNames p) (homeOf p S) sp binds) p.files with
        | some fs => .ok { files := fs, entry := p.entry }
        | none => .error s!"refused: the scenario {C} does not bind each param exactly once"

/-- THE PAIRS of a model, in the order of its specs and of its scenarios (`src/plan/cases.rs`). -/
def pairsOf (p : Project) : List (String × String) :=
  let sps := match specsOf p with
    | [] => [({ name := "main" } : SpecDecl)]
    | sps => sps
  sps.flatMap (fun sp =>
    match (scenariosOf p).filter (runsScenario sp) with
    | [] => [(sp.name, sp.name)]
    | scs => scs.map (fun sc => (sp.name, sc.name)))

/-- THE PROJECT OF THE ONE PAIR of a model, for the programs that read one project (`--flat`,
`--stage`, `--stopped`). A model with more pairs, or whose pair the selection refuses, keeps a
refusal with the reason. -/
def selectSingle (p : Project) : Project :=
  let refuse := fun (r : String) =>
    { p with files := p.files.map (fun f =>
        if f.name == p.entry then { f with refusals := f.refusals ++ [r] } else f) }
  match pairsOf p with
  | [pr] =>
    match selectProject p pr.1 pr.2 with
    | .ok q => q
    | .error e => refuse ((e.dropPrefix? "refused: ").map (·.toString) |>.getD e)
  | _ => refuse "more than one pair of a spec and a scenario (this program reads one)"

/-! ## What the selection keeps -/

/-- WHAT A FILE OF THE SELECTED PROJECT KEEPS of the file of the model: every declaration. A file
outside the template (`tmpl`) is unchanged. In a file of the template each param becomes a const
whose term the scenario binds; the file that declares the selected spec (`home`) holds exactly the
fair clauses, the action constraints and the `allow Deadlock` of that spec, and its refusals
(each clause of the spec that the reference does not read); any other file of the template holds
no spec clause. -/
abbrev KeepsFile (tmpl : List String) (home : Option String) (sp : SpecDecl)
    (binds : List (String × Term)) (f g : File) : Prop :=
  g.name = f.name ∧ g.uses = f.uses ∧ g.states = f.states ∧ g.init = f.init ∧
    g.actions = f.actions ∧ g.fns = f.fns ∧ g.deriveds = f.deriveds ∧ g.props = f.props ∧
    g.insts = f.insts ∧ g.step = f.step ∧ g.unread = f.unread ∧ g.specDecls = f.specDecls ∧
    g.scenarios = f.scenarios ∧ g.envs = f.envs ∧ g.enums = f.enums ∧ g.maps = f.maps ∧
    ((tmpl.contains f.name = false ∧ g = f) ∨
     (tmpl.contains f.name = true ∧ g.params = [] ∧
      (∃ vals, bindParams binds f.params = some vals ∧ g.consts = f.consts ++ vals) ∧
      g.refusals = f.refusals ++ (if home == some f.name then sp.refusals else []) ∧
      g.fairs = (if home == some f.name then sp.fairs else []) ∧
      g.constraints = (if home == some f.name then sp.constraints else []) ∧
      g.allowDeadlock = ((home == some f.name) && sp.allowDeadlock)))

/-- WHAT THE SELECTED PROJECT KEEPS of the model: the entry, and a file for each file. -/
abbrev Keeps (tmpl : List String) (home : Option String) (sp : SpecDecl)
    (binds : List (String × Term)) (p q : Project) : Prop :=
  q.entry = p.entry ∧ q.files.length = p.files.length ∧
    (∀ f ∈ p.files, ∃ g ∈ q.files, KeepsFile tmpl home sp binds f g) ∧
    (∀ g ∈ q.files, ∃ f ∈ p.files, KeepsFile tmpl home sp binds f g)

/-- The bindings of a list of params: one per param, in the order of the params, each a binding
of the scenario. -/
theorem bindParams_spec (binds : List (String × Term)) :
    ∀ (xs : List String) (vals : List (String × Term)), bindParams binds xs = some vals →
      vals.map (·.1) = xs ∧ ∀ v ∈ vals, v ∈ binds
  | [], vals, h => by
    simp only [bindParams, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, vals, h => by
    simp only [bindParams] at h
    cases hf : List.filter (fun b => b.1 == x) binds with
    | nil => simp [hf] at h
    | cons b rest =>
      cases rest with
      | cons _ _ => simp [hf] at h
      | nil =>
        cases hr : bindParams binds xs with
        | none => simp [hf, hr] at h
        | some r =>
          simp only [hf, hr, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := bindParams_spec binds xs r hr
          have hb : b ∈ List.filter (fun b => b.1 == x) binds := by
            rw [hf]
            exact List.mem_singleton_self b
          rw [List.mem_filter] at hb
          have hx : b.1 = x := by simpa using hb.2
          have heq : (x, b.2) = b := by
            cases b
            simp only at hx
            rw [hx]
          refine ⟨by simp [h1], ?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with hv | hv
          · rw [hv, heq]
            exact hb.1
          · exact h2 v hv

/-- A file of the selected project keeps the file of the model. -/
theorem selFile_keeps {tmpl : List String} {home : Option String} {sp : SpecDecl}
    {binds : List (String × Term)} {f g : File} (h : selFile tmpl home sp binds f = some g) :
    KeepsFile tmpl home sp binds f g := by
  unfold selFile at h
  split at h
  · rename_i ht
    split at h
    · cases h
    · rename_i vals hv
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr ⟨ht, rfl, ⟨vals, hv, rfl⟩, rfl, rfl, rfl, rfl⟩⟩
  · rename_i ht
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨by simpa using ht, rfl⟩⟩

/-- `selFiles` gives one file for each file, in order. -/
theorem selFiles_spec (g : File → Option File) :
    ∀ (fs gs : List File), selFiles g fs = some gs →
      gs.length = fs.length ∧ (∀ f ∈ fs, ∃ f' ∈ gs, g f = some f') ∧
        (∀ f' ∈ gs, ∃ f ∈ fs, g f = some f')
  | [], gs, h => by
    simp only [selFiles, Option.some.injEq] at h
    subst h
    simp
  | f :: fs, gs, h => by
    simp only [selFiles] at h
    cases hf : g f with
    | none => simp [hf] at h
    | some f' =>
      cases hr : selFiles g fs with
      | none => simp [hf, hr] at h
      | some r =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := selFiles_spec g fs r hr
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with hx | hx
          · exact ⟨f', List.mem_cons_self, by rw [hx, hf]⟩
          · obtain ⟨y, hy, hgy⟩ := h2 x hx
            exact ⟨y, List.mem_cons_of_mem _ hy, hgy⟩
        · intro y hy
          rcases List.mem_cons.mp hy with hy | hy
          · exact ⟨f, List.mem_cons_self, by rw [hy, hf]⟩
          · obtain ⟨x, hx, hgx⟩ := h3 y hy
            exact ⟨x, List.mem_cons_of_mem _ hx, hgx⟩

/-- The parts of a selection that succeeds. -/
theorem selectProject_parts {p q : Project} {S C : String} (h : selectProject p S C = .ok q) :
    ∃ sp binds, findSpec p S = .ok sp ∧ findScenario p sp C = .ok binds ∧
      (∀ b ∈ binds, b.1 ∈ paramsOf p) ∧
      selFiles (selFile (tmplNames p) (homeOf p S) sp binds) p.files = some q.files ∧
      q.entry = p.entry := by
  unfold selectProject at h
  split at h
  · cases h
  · rename_i sp hsp
    split at h
    · cases h
    · rename_i binds hb
      split at h
      · cases h
      · rename_i hall
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rename_i fs hfs
              simp only [Except.ok.injEq] at h
              subst h
              refine ⟨sp, binds, hsp, hb, ?_, hfs, rfl⟩
              intro b hbm
              have hall' : binds.all (fun b => (paramsOf p).contains b.1) = true := by
                simpa using hall
              have := List.all_eq_true.mp hall' b hbm
              simpa [List.contains_eq_mem] using this
            · cases h

/-- THE SELECTION KEEPS THE MODEL: the project of the pair `(S, C)` has the entry of the model,
one file for each file of the model, and each file keeps every declaration of the model's file
(`KeepsFile`): a file outside the template is unchanged; in the template only the params (each a
const with a term that the scenario binds), the spec clauses (those of `S`, in the file that
declares it) and the refusals (those of `S` added) change; and each binding of the scenario names a
param of the template. A selection that changed the `step` block, dropped a refusal of `S`, or bound
a param of a file outside the template makes this statement false. -/
theorem selectProject_keeps {p q : Project} {S C : String} (h : selectProject p S C = .ok q) :
    ∃ sp binds, findSpec p S = .ok sp ∧ findScenario p sp C = .ok binds ∧
      (∀ b ∈ binds, b.1 ∈ paramsOf p) ∧ Keeps (tmplNames p) (homeOf p S) sp binds p q := by
  obtain ⟨sp, binds, hsp, hb, hbp, hfs, he⟩ := selectProject_parts h
  obtain ⟨h1, h2, h3⟩ := selFiles_spec _ _ _ hfs
  refine ⟨sp, binds, hsp, hb, hbp, he, h1, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, hfg⟩ := h2 f hf
    exact ⟨g, hg, selFile_keeps hfg⟩
  · intro g hg
    obtain ⟨f, hf, hfg⟩ := h3 g hg
    exact ⟨f, hf, selFile_keeps hfg⟩

/-! ## The spec and the scenario -/

/-- THE SPEC OF A SELECTION: the spec named `S` of the model, or the spec `main` of a model with
no spec. -/
theorem findSpec_spec {p : Project} {S : String} {sp : SpecDecl} (h : findSpec p S = .ok sp) :
    sp.name = S ∧ (sp ∈ specsOf p ∨ (specsOf p = [] ∧ sp = { name := "main" })) := by
  unfold findSpec at h
  cases hs : specsOf p with
  | nil =>
    rw [hs] at h
    by_cases hS : S = "main"
    · subst hS
      simp only [beq_self_eq_true, if_true, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · simp [hS] at h
  | cons a rest =>
    rw [hs] at h
    simp only at h
    cases hf : (a :: rest).filter (·.name == S) with
    | nil => simp [hf] at h
    | cons b more =>
      cases more with
      | cons _ _ => simp [hf] at h
      | nil =>
        simp only [hf, Except.ok.injEq] at h
        subst h
        have hm : b ∈ (a :: rest).filter (·.name == S) := by
          rw [hf]
          exact List.mem_singleton_self b
        rw [List.mem_filter] at hm
        exact ⟨by simpa using hm.2, Or.inl hm.1⟩

/-- THE RUN RULE OF A SELECTION (`src/plan/cases.rs`): the scenario `C` is a scenario of the model
that the spec runs (owned by it; or with no owner, and the spec has no `run` clause or a `run`
clause names it), and the bindings are that scenario's; or the spec runs no scenario, `C` is the
name of the spec, the model has no param and nothing is bound. -/
theorem findScenario_spec {p : Project} {sp : SpecDecl} {C : String}
    {binds : List (String × Term)} (h : findScenario p sp C = .ok binds) :
    (∃ sc ∈ scenariosOf p, sc.name = C ∧ runsScenario sp sc = true ∧ binds = sc.values) ∨
      ((scenariosOf p).filter (runsScenario sp) = [] ∧ C = sp.name ∧ paramsOf p = [] ∧
        binds = []) := by
  unfold findScenario at h
  simp only at h
  by_cases he : ((scenariosOf p).filter (runsScenario sp)).isEmpty = true
  · rw [if_pos he] at h
    by_cases hC : (C != sp.name) = true
    · rw [if_pos hC] at h
      cases h
    · rw [if_neg hC] at h
      by_cases hp : (!(paramsOf p).isEmpty) = true
      · rw [if_pos hp] at h
        cases h
      · rw [if_neg hp] at h
        simp only [Except.ok.injEq] at h
        subst h
        refine Or.inr ⟨List.isEmpty_iff.mp he, ?_, ?_, rfl⟩
        · simpa using hC
        · simpa using hp
  · rw [if_neg he] at h
    cases hf : ((scenariosOf p).filter (runsScenario sp)).filter (·.name == C) with
    | nil =>
      rw [hf] at h
      simp only at h
      split at h <;> cases h
    | cons sc more =>
      cases more with
      | cons _ _ =>
        rw [hf] at h
        simp at h
      | nil =>
        rw [hf] at h
        simp only [Except.ok.injEq] at h
        subst h
        have hm : sc ∈ ((scenariosOf p).filter (runsScenario sp)).filter (·.name == C) := by
          rw [hf]
          exact List.mem_singleton_self sc
        simp only [List.mem_filter] at hm
        exact Or.inl ⟨sc, hm.1.1, by simpa using hm.2, hm.1.2, rfl⟩

/-- THE RUN RULE IN WORDS (`src/plan/cases.rs`): a spec runs a scenario that it owns; it runs a
scenario with no owner when it has no `run` clause, or when a `run` clause names it. -/
theorem runsScenario_iff (sp : SpecDecl) (sc : ScenarioDecl) :
    runsScenario sp sc = true ↔
      sc.owner = some sp.name ∨ (sc.owner = none ∧ (sp.runs = [] ∨ sc.name ∈ sp.runs)) := by
  unfold runsScenario
  cases sc.owner with
  | some o => simp
  | none => simp [List.isEmpty_iff]

/-- THE SPEC AND THE RUN RULE OF A SELECTION, with what it keeps. -/
theorem select_run {p q : Project} {S C : String} (h : selectProject p S C = .ok q) :
    ∃ sp binds, findSpec p S = .ok sp ∧ sp.name = S ∧
      ((∃ sc ∈ scenariosOf p, sc.name = C ∧ runsScenario sp sc = true ∧ binds = sc.values) ∨
       ((scenariosOf p).filter (runsScenario sp) = [] ∧ C = sp.name ∧ paramsOf p = [] ∧
         binds = [])) ∧
      (∀ b ∈ binds, b.1 ∈ paramsOf p) ∧ Keeps (tmplNames p) (homeOf p S) sp binds p q := by
  obtain ⟨sp, binds, hsp, hb, hbp, hk⟩ := selectProject_keeps h
  exact ⟨sp, binds, hsp, (findSpec_spec hsp).1, findScenario_spec hb, hbp, hk⟩

/-! ## The template of the selected project -/

/-- A file of a selected list, by its name. -/
theorem find_sel {sel : File → Option File} (hn : ∀ f f', sel f = some f' → f'.name = f.name)
    (nm : String) : ∀ (fs gs : List File), selFiles sel fs = some gs →
      gs.find? (·.name == nm) = (fs.find? (·.name == nm)).bind sel
  | [], gs, h => by
    simp only [selFiles, Option.some.injEq] at h
    subst h
    rfl
  | f :: fs, gs, h => by
    simp only [selFiles] at h
    cases hf : sel f with
    | none => simp [hf] at h
    | some f' =>
      cases hr : selFiles sel fs with
      | none => simp [hf, hr] at h
      | some r =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        have ih := find_sel hn nm fs r hr
        have hname := hn f f' hf
        by_cases hq : f.name = nm
        · simp [hname, hq, hf]
        · simp [hname, hq, ih]

/-- The modules of the instances of a selected list. -/
theorem targets_sel {sel : File → Option File} (hi : ∀ f f', sel f = some f' → f'.insts = f.insts) :
    ∀ (fs gs : List File), selFiles sel fs = some gs →
      gs.flatMap (fun f => f.insts.map (·.module)) = fs.flatMap (fun f => f.insts.map (·.module))
  | [], gs, h => by
    simp only [selFiles, Option.some.injEq] at h
    subst h
    rfl
  | f :: fs, gs, h => by
    simp only [selFiles] at h
    cases hf : sel f with
    | none => simp [hf] at h
    | some f' =>
      cases hr : selFiles sel fs with
      | none => simp [hf, hr] at h
      | some r =>
        simp only [hf, hr, Option.some.injEq] at h
        subst h
        simp [List.flatMap_cons, hi f f' hf, targets_sel hi fs r hr]

/-- One round of `closure` reads a file only by its `use` lines. -/
theorem closeRound_same (p q : Project) (targets : List String)
    (hu : ∀ nm, (q.file? nm).map (·.uses) = (p.file? nm).map (·.uses)) :
    ∀ (cur names work : List String),
      closeRound q targets cur names work = closeRound p targets cur names work
  | [], _, _ => rfl
  | nm :: cur, names, work => by
    have h := hu nm
    simp only [closeRound]
    cases hp : p.file? nm with
    | none =>
      cases hq : q.file? nm with
      | none => simp only [closeRound_same p q targets hu cur]
      | some g => simp [hp, hq] at h
    | some f =>
      cases hq : q.file? nm with
      | none => simp [hp, hq] at h
      | some g =>
        simp only [hp, hq, Option.map_some, Option.some.injEq] at h
        simp only [h, closeRound_same p q targets hu cur]

/-- The rounds of `closure` read a file only by its `use` lines. -/
theorem closeLoop_same (p q : Project) (targets : List String)
    (hu : ∀ nm, (q.file? nm).map (·.uses) = (p.file? nm).map (·.uses)) :
    ∀ (n : Nat) (names work : List String),
      closeLoop q targets n names work = closeLoop p targets n names work
  | 0, _, _ => rfl
  | n + 1, names, work => by
    simp only [closeLoop, closeRound_same p q targets hu, closeLoop_same p q targets hu n]

/-- A file of a template is a file of the project. -/
theorem mem_closure_files {p : Project} {root : String} {f : File} (h : f ∈ closure p root) :
    f ∈ p.files := by
  unfold closure at h
  obtain ⟨_, _, hf⟩ := List.mem_filterMap.mp h
  exact List.mem_of_find?_eq_some hf

/-- THE TEMPLATE OF A SELECTED LIST: the selected file of each file of the template. -/
theorem closure_sel {p q : Project} {sel : File → Option File}
    (hfs : selFiles sel p.files = some q.files) (he : q.entry = p.entry)
    (hn : ∀ f f', sel f = some f' → f'.name = f.name)
    (hu' : ∀ f f', sel f = some f' → f'.uses = f.uses)
    (hi : ∀ f f', sel f = some f' → f'.insts = f.insts) :
    closure q q.entry = (closure p p.entry).filterMap sel := by
  have hfile : ∀ nm, q.file? nm = (p.file? nm).bind sel :=
    fun nm => find_sel hn nm p.files q.files hfs
  have hu : ∀ nm, (q.file? nm).map (·.uses) = (p.file? nm).map (·.uses) := by
    intro nm
    rw [hfile nm]
    cases hp : p.file? nm with
    | none => rfl
    | some f =>
      obtain ⟨g, _, hg⟩ := (selFiles_spec _ _ _ hfs).2.1 f (List.mem_of_find?_eq_some hp)
      simp only [Option.bind_some, hg, Option.map_some, hu' f g hg]
  have ht : q.targets = p.targets := targets_sel hi p.files q.files hfs
  have hl : q.files.length = p.files.length := (selFiles_spec _ _ _ hfs).1
  unfold closure
  rw [he, ht, hl, closeLoop_same p q p.targets hu, List.filterMap_filterMap]
  congr 1
  funext nm
  exact hfile nm

/-- A file of the template is selected as a file of the template. -/
theorem selFile_tmpl {p : Project} {home : Option String} {sp : SpecDecl}
    {binds : List (String × Term)} {f g : File} (hf : f ∈ closure p p.entry)
    (h : selFile (tmplNames p) home sp binds f = some g) :
    ∃ vals, bindParams binds f.params = some vals ∧
      g = { f with
        consts := f.consts ++ vals
        params := []
        fairs := if home == some f.name then sp.fairs else []
        allowDeadlock := (home == some f.name) && sp.allowDeadlock
        constraints := if home == some f.name then sp.constraints else []
        specs := if home == some f.name then 1 else 0
        refusals := f.refusals ++ (if home == some f.name then sp.refusals else []) } := by
  have ht : (tmplNames p).contains f.name = true := by
    simp only [tmplNames, List.contains_eq_mem, decide_eq_true_eq]
    exact List.mem_map.mpr ⟨f, hf, rfl⟩
  unfold selFile at h
  rw [if_pos ht] at h
  split at h
  · cases h
  · rename_i vals hv
    simp only [Option.some.injEq] at h
    exact ⟨vals, hv, h.symm⟩

/-- The template of the selected project, with the selection that gives it. -/
theorem closure_select {p q : Project} {S C : String} (h : selectProject p S C = .ok q) :
    ∃ sp binds, findSpec p S = .ok sp ∧ findScenario p sp C = .ok binds ∧
      selFiles (selFile (tmplNames p) (homeOf p S) sp binds) p.files = some q.files ∧
      closure q q.entry =
        (closure p p.entry).filterMap (selFile (tmplNames p) (homeOf p S) sp binds) := by
  obtain ⟨sp, binds, hsp, hb, _, hfs, he⟩ := selectProject_parts h
  refine ⟨sp, binds, hsp, hb, hfs, closure_sel hfs he ?_ ?_ ?_⟩
  · exact fun f f' hs => (selFile_keeps hs).1
  · exact fun f f' hs => (selFile_keeps hs).2.1
  · exact fun f f' hs => (selFile_keeps hs).2.2.2.2.2.2.2.2.1

/-- A spec of the template has a file that declares it. -/
theorem homeOf_some {p : Project} {sp : SpecDecl} (h : sp ∈ specsOf p) :
    (homeOf p sp.name).isSome = true := by
  obtain ⟨f, hf, hsf⟩ := List.mem_flatMap.mp h
  unfold homeOf
  cases hfind : (closure p p.entry).find? (fun f => f.specDecls.any (·.name == sp.name)) with
  | none =>
    have := List.find?_eq_none.mp hfind f hf
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
    exact absurd rfl (this sp hsf)
  | some g => rfl

/-- THE FILE THAT DECLARES THE SPEC, in the selected project: when a file of the template declares
`S`, its selected file holds the clauses and the refusals of `S`. -/
theorem home_sel {p q : Project} {S : String} {sp : SpecDecl} {binds : List (String × Term)}
    (hfs : selFiles (selFile (tmplNames p) (homeOf p S) sp binds) p.files = some q.files)
    (hcl : closure q q.entry =
      (closure p p.entry).filterMap (selFile (tmplNames p) (homeOf p S) sp binds))
    (hhome : (homeOf p S).isSome = true) :
    ∃ g ∈ closure q q.entry, g.fairs = sp.fairs ∧ g.constraints = sp.constraints ∧
      g.allowDeadlock = sp.allowDeadlock ∧ (∀ r ∈ sp.refusals, r ∈ g.refusals) ∧ g ∈ q.files := by
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hhome
  have hfind := hnm
  unfold homeOf at hfind
  obtain ⟨f, hf, hfn⟩ := Option.map_eq_some_iff.mp hfind
  have hfm : f ∈ closure p p.entry := List.mem_of_find?_eq_some hf
  obtain ⟨g, hgq, hg⟩ := (selFiles_spec _ _ _ hfs).2.1 f (mem_closure_files hfm)
  have hgc : g ∈ closure q q.entry := by
    rw [hcl]
    exact List.mem_filterMap.mpr ⟨f, hfm, hg⟩
  obtain ⟨_, _, hgeq⟩ := selFile_tmpl hfm hg
  have ho : (homeOf p S == some f.name) = true := by
    rw [hnm]
    simp [hfn]
  refine ⟨g, hgc, ?_, ?_, ?_, ?_, hgq⟩
  · rw [hgeq]
    simp [ho]
  · rw [hgeq]
    simp [ho]
  · rw [hgeq]
    simp [ho]
  · intro r hr
    rw [hgeq]
    simp [ho, hr]

/-- THE SPEC CLAUSES OF THE SELECTED PROJECT ARE EXACTLY THOSE OF THE SPEC `S`: each fair clause,
each action constraint and the `allow Deadlock` of the template of the selected project is one of
`S`, none of another spec; each clause of `S` is there; and each refusal of `S` (a clause that the
reference does not read: a state `constraint`, `view`, `symmetric`, ...) is a refusal of the
template of the selected project. (Before 2026-11-17 the reader merged the clauses of every spec
of a file, which makes this statement false; a selection that dropped the refusals of `S` makes it
false too.) -/
theorem selectSpec_clauses {p q : Project} {S C : String} (h : selectProject p S C = .ok q) :
    ∃ sp, findSpec p S = .ok sp ∧
      (∀ fl ∈ (closure q q.entry).flatMap (·.fairs), fl ∈ sp.fairs) ∧
      (∀ E ∈ entryConstraints q, E ∈ sp.constraints) ∧
      (allowsDeadlock q = true → sp.allowDeadlock = true) ∧
      (∀ fl ∈ sp.fairs, fl ∈ (closure q q.entry).flatMap (·.fairs)) ∧
      (∀ E ∈ sp.constraints, E ∈ entryConstraints q) ∧
      (sp.allowDeadlock = true → allowsDeadlock q = true) ∧
      (∀ r ∈ sp.refusals, r ∈ q.files.flatMap (·.refusals)) := by
  obtain ⟨sp, binds, hsp, _, hfs, hcl⟩ := closure_select h
  -- The spec `S` has a file that declares it, or it is the spec `main` of a model with no spec,
  -- which has no clause.
  have hcases : (homeOf p S).isSome = true ∨ sp = { name := "main" } := by
    rcases (findSpec_spec hsp).2 with hm | ⟨_, hmain⟩
    · left
      have := homeOf_some hm
      rwa [(findSpec_spec hsp).1] at this
    · exact Or.inr hmain
  refine ⟨sp, hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fl hfl
    rw [hcl] at hfl
    obtain ⟨g, hg, hflg⟩ := List.mem_flatMap.mp hfl
    obtain ⟨f, hf, hfg⟩ := List.mem_filterMap.mp hg
    obtain ⟨_, _, rfl⟩ := selFile_tmpl hf hfg
    by_cases ho : (homeOf p S == some f.name) = true
    · simpa [ho] using hflg
    · simp [ho] at hflg
  · intro E hE
    unfold entryConstraints at hE
    rw [hcl] at hE
    obtain ⟨g, hg, hEg⟩ := List.mem_flatMap.mp hE
    obtain ⟨f, hf, hfg⟩ := List.mem_filterMap.mp hg
    obtain ⟨_, _, rfl⟩ := selFile_tmpl hf hfg
    by_cases ho : (homeOf p S == some f.name) = true
    · simpa [ho] using hEg
    · simp [ho] at hEg
  · intro hd
    unfold allowsDeadlock at hd
    rw [hcl] at hd
    obtain ⟨g, hg, hdg⟩ := List.any_eq_true.mp hd
    obtain ⟨f, hf, hfg⟩ := List.mem_filterMap.mp hg
    obtain ⟨_, _, rfl⟩ := selFile_tmpl hf hfg
    simp only [Bool.and_eq_true] at hdg
    exact hdg.2
  · intro fl hfl
    rcases hcases with hh | hmain
    · obtain ⟨g, hgc, hgf, _, _, _, _⟩ := home_sel hfs hcl hh
      exact List.mem_flatMap.mpr ⟨g, hgc, by rw [hgf]; exact hfl⟩
    · subst hmain
      simp at hfl
  · intro E hE
    rcases hcases with hh | hmain
    · obtain ⟨g, hgc, _, hgc', _, _, _⟩ := home_sel hfs hcl hh
      exact List.mem_flatMap.mpr ⟨g, hgc, by rw [hgc']; exact hE⟩
    · subst hmain
      simp at hE
  · intro hd
    rcases hcases with hh | hmain
    · obtain ⟨g, hgc, _, _, hga, _, _⟩ := home_sel hfs hcl hh
      exact List.any_eq_true.mpr ⟨g, hgc, by rw [hga]; exact hd⟩
    · subst hmain
      simp at hd
  · intro r hr
    rcases hcases with hh | hmain
    · obtain ⟨g, _, _, _, _, hgr, hgq⟩ := home_sel hfs hcl hh
      exact List.mem_flatMap.mpr ⟨g, hgq, hgr r hr⟩
    · subst hmain
      simp at hr

/-- A refusal of a file is a refusal of the project. -/
theorem refusal_in_project {p : Project} {r : String} (h : r ∈ p.files.flatMap (·.refusals)) :
    r ∈ projectRefusals p := by
  unfold projectRefusals
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))

end Talia.Ref
