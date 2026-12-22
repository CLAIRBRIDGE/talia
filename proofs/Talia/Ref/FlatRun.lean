import Talia.Ref.Read
import Talia.Ref.Flatten
import Talia.Ref.Temporal
import Talia.Ref.Range
import Talia.Ref.Jobs
import Talia.Ref.Units
import Talia.Ref.Stage2Jobs

/-!
# The reference: the flat side of the program

`talia-ref --flat ENTRY.tal` prints the verdicts of `check (flatten P)` with the names of
the reference (`flatten` is the one rewrite function, `Flatten.lean`); `--bad NAME` prints
them for a faulty walk; `--flat-text` prints the flat project as text. No part of the proofs.
-/

namespace Talia.Ref

/-- The text of an index or an argument. -/
def Atom.text : Atom → String
  | .int v => toString v
  | .name x => x

/-- The text of an instance path with its dot. -/
def pathText (p : Path) : String :=
  String.join (p.map (fun s =>
    s.name ++ (match s.index with | some a => s!"[{a.text}]" | none => "") ++ "."))

/-- The sign of a binary operator. -/
def Op2.text : Op2 → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "//" | .mod => "%"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .and => "&&" | .or => "||" | .imp => "=>" | .iff => "<=>" | .mem => "in" | .nmem => "notin"

/-- The text of a term, with each operand in brackets. -/
def Term.text : Term → String
  | .int v => toString v
  | .bool b => toString b
  | .ref path x primed => pathText path ++ x ++ (if primed then "'" else "")
  | .call path x args => pathText path ++ x ++ "(" ++ ", ".intercalate (args.map Atom.text) ++ ")"
  | .enabled path x args =>
    "enabled " ++ pathText path ++ x ++ "(" ++ ", ".intercalate (args.map Atom.text) ++ ")"
  | .un .not a => "!(" ++ a.text ++ ")"
  | .un .neg a => "-(" ++ a.text ++ ")"
  | .bin op a b => "(" ++ a.text ++ " " ++ op.text ++ " " ++ b.text ++ ")"
  | .ite c a b => "if " ++ c.text ++ " { " ++ a.text ++ " } else { " ++ b.text ++ " }"
  | .letE x v b => "{ let " ++ x ++ " = " ++ v.text ++ "  " ++ b.text ++ " }"
  | .range lo hi => "(" ++ lo.text ++ ".." ++ hi.text ++ ")"
  | .setNil => "{}"
  | .setCons e r => "{" ++ e.text ++ "} + " ++ r.text
  | .quant all x dom body =>
    (if all then "all " else "any ") ++ x ++ " in " ++ dom.text ++ " { " ++ body.text ++ " }"
  | .refuse r => "<refused: " ++ r ++ ">"
  | .unreachable m => "unreachable(\"" ++ m ++ "\")"

/-- The text of a statement. -/
partial def Stmt.text (ind : String) : Stmt → String
  | .require e => ind ++ "require " ++ e.text
  | .assert nm e => ind ++ "assert " ++ nm ++ ": " ++ e.text
  | .letS x e => ind ++ "let " ++ x ++ " = " ++ e.text
  | .next ws => ind ++ "next { " ++ "; ".intercalate (ws.map (fun w => w.1 ++ "' = " ++ w.2.text)) ++ " }"
  | .call path a args => ind ++ pathText path ++ a ++ "(" ++ ", ".intercalate (args.map Atom.text) ++ ")"
  | .choose alts => ind ++ "choose {\n" ++ "\n".intercalate (alts.map (Stmt.text (ind ++ "  "))) ++ "\n" ++ ind ++ "}"
  | .chooseIn x dom body =>
    ind ++ "choose " ++ x ++ " in " ++ dom.text ++ " {\n" ++
      "\n".intercalate (body.map (Stmt.text (ind ++ "  "))) ++ "\n" ++ ind ++ "}"
  | .refuse r => ind ++ "<refused: " ++ r ++ ">"

/-- The flat file as text. -/
def File.text (f : File) : List String :=
  f.consts.map (fun c => s!"const {c.1} = {c.2.text}") ++
  f.states.map (fun d => s!"state {d.name}: " ++
    (match d.range, d.kind with
     | some (lo, hi), _ => lo.text ++ ".." ++ hi.text
     | none, .int => "Int"
     | none, .bool => "Bool"
     | none, .enum t => t)) ++
  (match f.init with
   | some st => ["init {"] ++ st.map (Stmt.text "  ") ++ ["}"]
   | none => []) ++
  f.actions.flatMap (fun a =>
    [s!"action {a.name}({", ".intercalate a.params}) " ++ "{"] ++ a.body.map (Stmt.text "  ") ++ ["}"]) ++
  f.fns.map (fun g => s!"fn {g.name}({", ".intercalate g.params}) = {g.body.text}") ++
  f.deriveds.map (fun d => s!"derived {d.1} = {d.2.text}") ++
  f.props.map (fun p =>
    (match p.kind with
     | .invariant => "invariant "
     | .reach => "reach "
     | .temporal _ => "temporal "
     | .refused r => s!"<refused: {r}> ") ++ p.name ++ " { " ++ p.body.text ++ " }") ++
  (match f.step with
   | some st => ["step {"] ++ st.map (Stmt.text "  ") ++ ["}"]
   | none => [])

/-- The lines of `--flat-text`. -/
def renderFlatText (p : Project) : List String :=
  match flatten (selectSingle p) with
  | .error r => [s!"all\tflat-refused({r.reason})"]
  | .ok q => q.files.flatMap File.text

/-- The lines of `--flat`: the verdicts of the flat project with the names of the
reference. A refusal of the rewrite is one line. `sw` holds the switches of the walk of stage
S2: all true for `--flat`, a faulty walk for `--bad NAME`. -/
def renderFlatWith (sw : TSw) (p : Project) (budget : Nat) : List String :=
  let p := selectSingle p
  match flattenWith true sw p with
  | .error r => [s!"all\tflat-refused({r.reason})"]
  | .ok q =>
    let names := reportNames p
    match check q budget with
    | .error e => [s!"all\t{(refusal e).word}"]
    | .ok (n, js) =>
      s!"states\t{n}" :: js.map (fun j =>
        s!"job\t{(names.lookup j.job).getD j.job}\t{j.verdict.word}\t{", ".intercalate j.indexes}")

/-- The lines of `--flat`. -/
def renderFlat (p : Project) (budget : Nat) : List String := renderFlatWith {} p budget

/-- The lines of `--bad NAME`: the verdicts of the flat project that a faulty walk gives. -/
def renderBad (name : String) (p : Project) (budget : Nat) : List String :=
  match badSw name with
  | some sw => renderFlatWith sw p budget
  | none => [s!"all\tno faulty walk has the name {name}"]

/-- A statement holds an assert (stage S5). -/
partial def Stmt.hasAssert : Stmt → Bool
  | .assert _ _ => true
  | .choose alts => alts.any Stmt.hasAssert
  | .chooseIn _ _ body => body.any Stmt.hasAssert
  | _ => false

/-- An `init` is a list of `next` blocks (the third limit of stage S1). -/
def initForm (f : File) : Bool :=
  match f.init with
  | none => true
  | some stmts => stmts.all (fun st => match st with | .next _ => true | _ => false)

/-- No range bound of the file has a binder (the fourth limit of stage S1). -/
def rangeNoBinder (f : File) : Bool :=
  f.states.all (fun d =>
    match d.range with
    | none => true
    | some rg => rg.1.binders.isEmpty && rg.2.binders.isEmpty)

/-- Why a property line is outside `propS1`: `ok`; `kind` (a temporal property or a refused
kind: stage S2 or later); `reach` (a `reach` that reads a primed name, or a goal that reads
one: the fifth limit); `term` (a term that reads more than bound names and states: the
second limit, or a read of a property of an instance, stage S2). -/
def propWhy (c : Ctx) (oki : Path → String → Bool) (pr : Property) : String :=
  if propS1 c oki pr then "ok"
  else if !(pr.kind == .invariant || pr.kind == .reach) then "kind"
  else if (pr.kind == .reach && pr.body.hasPrime) || pr.goal.hasPrime then "reach"
  else "term"

/-- Why a temporal property is outside the check of stage S2 (`propS2`), for the counts of
`--stage`: `term` (a term that reads more than bound names, states, primed names and actions
with no parameter of the own module by name: a test with arguments, a read by name of an
invariant, a read through an instance); `goal` (the goal reads a primed name); `entryact`
(no line since the twelfth part: a property of the entry that tests an action of the entry by
name is covered); `lethead` (a `let` chain
of a copy that binds a step value after a value that reads no step: `Term.letHeadC`). No
line has the reason `shape` since the tenth part: a property of a copy that reads a step
outside the two step shapes is covered (the two sides refuse it). -/
def prop2Why (own : Property → Bool) (c : Ctx) (oki : Path → String → Bool) (pr : Property) :
    String :=
  match pr.kind with
  | .temporal _ =>
    if propS2 c oki pr || (c.path.isEmpty && own pr) then "ok"
    else if !(pr.body.s1 (okX c oki) [] && pr.goal.s1 (okW c oki) []) then "term"
    else if pr.goal.hasPrime then "goal"
    else if c.path.isEmpty then "entryact"
    else "lethead"
  | _ => "none"

/-- A temporal property of a copy or of the entry passes `propS2` and its body tests an action
by name (it is no term of stage S1), for the counts of `--stage`. -/
def prop2Act (c : Ctx) (oki : Path → String → Bool) (pr : Property) : Bool :=
  propS2 c oki pr && pr.body.s1 (okX c oki) [] && !pr.body.s1 (okW c oki) []

/-- A temporal property of a copy passes `propS2` and its body reads a step invariant of its
template by name (it is no term of the wider stage), for the counts of `--stage`. -/
def prop2Name (c : Ctx) (oki : Path → String → Bool) (pr : Property) : Bool :=
  propS2 c oki pr && !pr.body.s1 (okX c oki) []

/-- The lines of `--stage`. The first line: whether the check of stage S1 (`stageS1Full`, the
hypothesis of `s1_check`) holds for the entry, each of its parts, and how many of the
properties of the entry and of its copies pass the check of the stage (`propS1`). The second
line has each other hypothesis of `s1_jobs` and `units_s1`: `stageNames`, `stageFair`, the
static depth bound `depthS1` (with `need`, the depth that the `step` block needs by the cost
table); `whole` is the whole hypothesis of `s1_jobs`; `nodepthref` and `nodepthflat` are the
check `noDepthRun` on the two runs, which the theorem needed before `depthS1` (printed to
compare the two); then the limits of the stage one by one (no param; the form
of `init`; no binder in a range bound; no assert, which is stage S5) and the count of the
property lines by the reason that keeps them out; then the count of the temporal property
lines (`temporal`), of those that pass the check of stage S2 (`s2`, `propS2`: bound names,
states, primed names, and for a copy a test of an action of its module by name), and of the
others by the reason (`s2term`, `s2goal`, `s2shape`, `s2lethead`, `s2entryact`: `prop2Why`);
`s2act` counts the lines that pass and test an action by name; `s2owner` counts the lines of
the entry that read a step invariant of an instance or test an action of an instance
(`ownSA`); then one line `s2open` for each
temporal property that the stage does not hold for its term;
`depths2` is the second static
depth bound (`depthS2`) and `costmax` the largest cost of an action. So a run counts what the
theorems cover. -/
def renderStage (p : Project) (budget : Nat) : List String :=
  let p := selectSingle p
  match p.files.filter (·.name == p.entry) with
  | [e] =>
    match flatten p, plan p e with
    | .ok q, .ok plans =>
      let tags := e.props.map (propS1 (entryCtxOf e) (entryOki plans)) ++
        plans.flatMap (fun pl => pl.file.props.map (propS1 (copyCtx e pl) (fun _ _ => false)))
      let whys := e.props.map (propWhy (entryCtxOf e) (entryOki plans)) ++
        plans.flatMap (fun pl => pl.file.props.map (propWhy (copyCtx e pl) (fun _ _ => false)))
      let s2owns := e.props.map (ownSA e plans)
      let s2tags := e.props.map (fun pr => (propS2 (entryCtxOf e) (entryOki plans) pr ||
          ownSA e plans pr) && sgChk p (entryCtxOf e) pr) ++
        plans.flatMap (fun pl => pl.file.props.map (fun pr =>
          propS2 (copyCtx e pl) (fun _ _ => false) pr && sgChk p (copyCtx e pl) pr))
      let s2nosg := (e.props.filter (fun pr => (propS2 (entryCtxOf e) (entryOki plans) pr ||
          ownSA e plans pr) && !sgChk p (entryCtxOf e) pr)).length +
        (plans.map (fun pl => (pl.file.props.filter (fun pr =>
          propS2 (copyCtx e pl) (fun _ _ => false) pr && !sgChk p (copyCtx e pl) pr)).length)).sum
      let s2whys := e.props.map (prop2Why (ownSA e plans) (entryCtxOf e) (entryOki plans)) ++
        plans.flatMap (fun pl =>
          pl.file.props.map (prop2Why (ownSA e plans) (copyCtx e pl) (fun _ _ => false)))
      let temps := (e.props ++ plans.flatMap (·.file.props)).filter (fun pr =>
        match pr.kind with
        | .temporal _ => true
        | _ => false)
      let dRef := noDepthRun (check p budget)
      let dFlat := noDepthRun (check q budget)
      let s2acts := e.props.map (prop2Act (entryCtxOf e) (entryOki plans)) ++
        plans.flatMap (fun pl => pl.file.props.map (prop2Act (copyCtx e pl) (fun _ _ => false)))
      let s2names := plans.flatMap (fun pl =>
        pl.file.props.map (prop2Name (copyCtx e pl) (fun _ _ => false)))
      let dS := depthS1 e plans
      let need := sNeed (costOf (costTable e plans)) none (e.step.getD [])
      let whole := stageS1Full e plans && stageRange e plans && stageNames e plans && dS
      let noParam := plans.all (fun pl =>
        pl.args.isEmpty && pl.inst.args.isEmpty && pl.file.params.isEmpty)
      let noAssert := (e :: plans.map (·.file)).all (fun f =>
        f.actions.all (fun a => !a.body.any Stmt.hasAssert))
      let opens := (e.props.filter (fun pr =>
          prop2Why (ownSA e plans) (entryCtxOf e) (entryOki plans) pr == "term")).map
            (fun pr => s!"s2open\tentry\t{pr.name}\t{pr.body.text}") ++
        plans.flatMap (fun pl => (pl.file.props.filter (fun pr =>
          prop2Why (ownSA e plans) (copyCtx e pl) (fun _ _ => false) pr == "term")).map
            (fun pr => s!"s2open\t{pl.inst.name}\t{pr.name}\t{pr.body.text}"))
      [s!"stage\tS1\t{stageS1Full e plans}\tactions={stageS1 e plans} init={stageInit e plans} step={stageStep e plans} range={stageRange e plans}\t{tags.count true}\t{tags.length}",
       s!"stageparts\twhole={whole}\tnames={stageNames e plans}\tfair={stageFair e plans}\tdepths1={dS}\tneed={need}\tnodepthref={dRef}\tnodepthflat={dFlat}\tnoparam={noParam}\tinitform={(e :: plans.map (·.file)).all initForm}\trangenobinder={(e :: plans.map (·.file)).all rangeNoBinder}\tnoassert={noAssert}\tkind={whys.count "kind"}\treach={whys.count "reach"}\tterm={whys.count "term"}\ttemporal={temps.length}\ts2={s2tags.count true}\ts2term={s2whys.count "term"}\ts2goal={s2whys.count "goal"}\ts2shape={s2whys.count "shape"}\ts2lethead={s2whys.count "lethead"}\ts2entryact={s2whys.count "entryact"}\ts2act={s2acts.count true}\ts2name={s2names.count true}\ts2owner={s2owns.count true}\ts2nosg={s2nosg}\tdepths2={depthS2 e plans}\tcostmax={costMax e plans}"] ++ opens
    | _, _ => ["stage\tflat-refused"]
  | _ => ["stage\tno-entry"]

end Talia.Ref
