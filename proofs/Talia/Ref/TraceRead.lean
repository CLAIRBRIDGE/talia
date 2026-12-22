import Talia.Ref.JsonText
import Talia.Ref.Select
import Talia.Ref.Maps
import Talia.Ref.Values

/-!
# The reference: the reader of the traces of a report

`talia-ref --trace ENTRY.tal REPORT.json` reads the report that `talia check --json` writes and
checks the trace of each safety job with `checkClaim` (`Select.lean`), under the spec and the
scenario of the job. This file is a
program, not a part of the proofs, as `Read.lean` is.

LIMITS. NOT PROVED: this reader, the JSON reader `JsonText.lean`, the classes out of coverage
(`coverage`), the rebuild of the states from the changes, the `stutter` rule, and the value of
each leaf by the kind of its state (`toNamedInts`; only `slotValue_sound`, the rule for one leaf,
is proved). The theorem `checkClaim_sound` starts at the integer states that this reader gives the
check: it proves that they are a path of the reference model from its initial state whose end
shows the claim. It needs this reader for "these states are the printed trace". The action names of the steps are not compared.

THE REPORT is read strictly (format `talia-check-v1`, `src/trace/report_wire.rs`,
`step_wire.rs`, `value.rs`): a report, a job, a trace, a step, an action and a change each have a
closed list of fields; a field that the claim needs must be present with its type (no default
value); a field that is not on the list rejects the report. A report that the reader does not
understand is rejected as a whole (`report`, `rejected`, the reason; exit code 1).

A TRACE is a list of steps; step 0 sets each state, and each later step gives its changes
(`docs/reference/report-format.md`, "Trace changes"). A change has a path (`x`, `cs.n[1]`), the
value before and the value after. The reader rebuilds each state and checks that the value
before of each change is the value of the state before the step. A value is an integer, a Boolean,
a case name (a string), or a map with integer keys (the states of an indexed instance are one map
state in the report). Each value becomes an integer of the reference by the kind of its state: an
integer state takes an integer, a Boolean state a Boolean (0 or 1), an enum state a case of its own
type (its code); any other value rejects the trace, with the value and what the state expects.

THE BINDING: the report must be of the model files that the check reads. Its record
`sources` must hold the text of each file (not a hash only); the texts of the sources are the
texts of the files that the check reads, the entry included, each once (the
names are not compared: talia and the check may run in other folders); and each `use` that is no
built-in library names a file in the folder of the entry. A report that is not bound gives the line
`report`, `unbound`, the reason (exit code 1). A report of a `.tla` entry (`tla_names`) is not
bound: each of its traces is out of coverage (class `import`).

THE OUTPUT (format `talia-ref-trace` 2;): a line `format`, then one line per
job with a trace, with tabs between the fields: `trace`, the ordinal of the claim (its place in the
list of the jobs of the report and of their `index_results`, depth first, from 0), the job, the
result of talia, the engine of the job, then `accepted`; `rejected` and the reason; `out`, a class
of `Coverage` and the reason; or `error` and the reason (the reference cannot check the trace: a
fault of the reference or of a reader).
-/

open Talia.Ref.JsonText

namespace Talia.Ref

/-! ## The closed list of the classes out of coverage -/

/-- WHY A TRACE IS OUT OF THE COVERAGE OF THE CHECK: a closed list. The check neither accepts
nor rejects such a trace. -/
inductive Coverage where
  /-- The reference does not read a form of the model (a state that is not an integer, a
  `choose` in `init`, a scenario, ...): `projectRefusals`, or a refusal of the layout, of the
  `step` block or of the initial state. -/
  | model
  /-- The reference does not read the property of the job (`signRefusal`, a refused kind, a
  `reach` that reads a step). -/
  | job
  /-- The job is a temporal property: the check reads safety traces. -/
  | temporal
  /-- The trace is a lasso (a temporal or a refinement job). -/
  | lasso
  /-- The job of the declared types and ranges (`<structural>`). -/
  | typesRanges
  /-- A counterexample to induction (`NotInductive`, `--inductive`): its first state need not
  be an initial state, so it is no path of the model. -/
  | induction
  /-- The reference refuses a form that it meets when it evaluates the trace (a step, or the
  reading of the property). -/
  | evaluation
  /-- The evaluation reaches the depth bound of the reference (`deepMsgs`). -/
  | depth
  /-- The report is of a `.tla` entry that talia imported (`tla_names`): the reference reads
  `.tal` sources only, and the `.tal` text of the import is talia's own translation. -/
  | imported
  deriving Repr, BEq, Inhabited

/-- Each class, in the order of `--version`. -/
def Coverage.all : List Coverage :=
  [.model, .job, .temporal, .lasso, .typesRanges, .induction, .evaluation, .depth, .imported]

/-- The word of a class in the output. -/
def Coverage.code : Coverage → String
  | .model => "model"
  | .job => "job"
  | .temporal => "temporal"
  | .lasso => "lasso"
  | .typesRanges => "types-ranges"
  | .induction => "induction"
  | .evaluation => "evaluation"
  | .depth => "depth"
  | .imported => "import"

/-- The text of a class, for `--version`. -/
def Coverage.text : Coverage → String
  | .model => "the reference does not read a form of the model"
  | .job => "the reference does not read the property of the job"
  | .temporal => "the job is a temporal property; the check reads safety traces"
  | .lasso => "the trace is a lasso (a temporal or a refinement job)"
  | .typesRanges => "the job of the declared types and ranges"
  | .induction => "a counterexample to induction: its first state need not be initial"
  | .evaluation => "the reference refuses a form that it meets when it evaluates the trace"
  | .depth => "the evaluation reaches the depth bound of the reference"
  | .imported => "the report is of a .tla spec that talia imported; the reference reads .tal sources"

/-- The name and the version of the output format. -/
def traceFormat : String := "talia-ref-trace"
def traceFormatVersion : Nat := 2

/-! ## The report -/

/-- A change of a step: `before` is none for JSON null. -/
structure Change where
  path : String
  before : Option J
  after : J

/-- A step: whether it is the initial step, the name of its action, its changes. -/
structure Step where
  initial : Bool
  action : String
  changes : Array Change

/-- A trace: its steps, and whether it is a lasso (its `end` is not null). -/
structure Trace where
  steps : Array Step
  lasso : Bool
  fits : Bool := false

/-- A claim of a report: its ordinal (its place in the list of the claims of the report), the job,
the result of talia, the engine of the job, the trace. -/
structure Claim where
  ordinal : Nat := 0
  job : String
  actual : String
  engine : String
  /-- The spec and the scenario of the job: the check reads the project of this pair
  (`Select.lean`). -/
  spec : String
  scenario : String
  trace : Option Trace

def fieldsOf (what : String) : J → Except String (Array (String × J))
  | .obj kvs => pure kvs
  | _ => throw s!"{what} is no object"

/-- Each field of an object is on the list `known`. -/
def onlyKnown (what : String) (known : List String) (kvs : Array (String × J)) :
    Except String Unit := do
  for (k, _) in kvs do
    if !known.contains k then throw s!"{what} has a field that the reader does not know: {k}"

def field? (kvs : Array (String × J)) (k : String) : Option J :=
  (kvs.find? (·.1 == k)).map (·.2)

def need (what : String) (kvs : Array (String × J)) (k : String) : Except String J :=
  match field? kvs k with
  | some v => pure v
  | none => throw s!"{what} has no field {k}"

def asStr (what : String) : J → Except String String
  | .str s => pure s
  | _ => throw s!"{what} is no string"

def jsonBool (what : String) : J → Except String Bool
  | .bool b => pure b
  | _ => throw s!"{what} is no boolean"

def asArr (what : String) : J → Except String (Array J)
  | .arr xs => pure xs
  | _ => throw s!"{what} is no array"

/-- The fields of a job (`JobReportWire`). -/
def jobFields : List String :=
  ["incomplete", "property", "kind", "scenario", "spec", "step", "source", "expected", "actual",
   "matched", "trace", "error", "reason", "engine", "bound", "states", "transitions",
   "transitions_by_site", "diagnosis", "depends_on", "dependency_note", "symmetry", "view",
   "replay", "index_results"]

/-- The fields of a report (`Report::serialize`; `sources` and `graph_run`, which
`src/cli/graph_args.rs` adds; `tla_names`; `certificate`, which `talia check --certify` adds
after the check, `src/cli/certify.rs`; `memory_default`, which the printed report of a run with the
default memory limit ends with, `src/cli/memory_report.rs`; `optimize`, the choices of the
optimization phase, which the same function adds after it). The reader reads `sources` for the
binding; it does not read `certificate`, `memory_default` or `optimize`. -/
def reportFields : List String :=
  ["format", "bound", "graph", "graph_omitted", "graph_dir", "selection", "jobs", "warnings",
   "clauses", "comparison", "sources", "graph_run", "tla_names", "certificate",
   "memory_default", "optimize"]

/-- A file of the record `sources` of a report (`src/source_record.rs`): its name, and its text,
none when the report holds only its hash (`--no-source-text`). -/
structure Source where
  file : String
  text : Option String

def readSource (what : String) (j : J) : Except String Source := do
  let kvs ← fieldsOf what j
  onlyKnown what ["file", "text", "sha256"] kvs
  let file ← asStr s!"the file of {what}" (← need what kvs "file")
  let text ← match field? kvs "text" with
    | some v => some <$> asStr s!"the text of {what}" v
    | none => pure none
  if let some v := field? kvs "sha256" then discard <| asStr s!"the sha256 of {what}" v
  pure { file, text }

/-- The record `sources` of a report. -/
def readSources (j : J) : Except String (Array Source) := do
  let xs ← asArr "the sources of the report" j
  let mut out := #[]
  for x in xs do
    out := out.push (← readSource s!"source {out.size} of the report" x)
  pure out

def readChange (what : String) (j : J) : Except String Change := do
  let kvs ← fieldsOf what j
  onlyKnown what ["path", "before", "after", "via"] kvs
  let path ← asStr s!"the path of {what}" (← need what kvs "path")
  let before ← need what kvs "before"
  let after ← need what kvs "after"
  if let some v := field? kvs "via" then discard <| asStr s!"the via of {what}" v
  let before : Option J := match before with
    | .null => none
    | v => some v
  pure { path, before, after }

def readTraceStep (what : String) (j : J) : Except String (Step × Bool) := do
  let kvs ← fieldsOf what j
  onlyKnown what ["index", "initial", "action", "branch", "changes", "mapped", "fits"] kvs
  match ← need what kvs "index" with
  | .int i => if i < 0 then throw s!"the index of {what} is negative"
  | _ => throw s!"the index of {what} is no integer"
  let initial ← jsonBool s!"the field initial of {what}" (← need what kvs "initial")
  let action ← fieldsOf s!"the action of {what}" (← need what kvs "action")
  onlyKnown s!"the action of {what}"
    ["name", "arguments", "source", "call", "instance", "arguments_known", "name_known"] action
  let name ← asStr s!"the action name of {what}" (← need s!"the action of {what}" action "name")
  if let some v := field? kvs "branch" then discard <| asStr s!"the branch of {what}" v
  let fits ← match field? kvs "fits" with
    | some v => do discard <| asStr s!"the fits of {what}" v; pure true
    | none => pure false
  let changes ← asArr s!"the changes of {what}" (← need what kvs "changes")
  let mut cs := #[]
  let mut n := 0
  for c in changes do
    cs := cs.push (← readChange s!"change {n} of {what}" c)
    n := n + 1
  pure ({ initial, action := name, changes := cs }, fits)

def readTrace (what : String) (j : J) : Except String Trace := do
  let kvs ← fieldsOf what j
  onlyKnown what ["steps", "end"] kvs
  let steps ← asArr s!"the steps of {what}" (← need what kvs "steps")
  let lasso ← match ← need what kvs "end" with
    | .null => pure false
    | .obj _ => pure true
    | _ => throw s!"the end of {what} is no object and no null"
  let mut out := #[]
  let mut fits := false
  let mut n := 0
  for s in steps do
    let (st, f) ← readTraceStep s!"step {n} of {what}" s
    out := out.push st
    fits := fits || f
    n := n + 1
  pure { steps := out, lasso, fits }

/-- The claims of a job and of the jobs of its indexes (`index_results`), in this order. -/
partial def readJob (what : String) (up : Option (String × String)) (j : J) :
    Except String (Array Claim) := do
  let kvs ← fieldsOf what j
  onlyKnown what jobFields kvs
  let job ← asStr s!"the property of {what}" (← need what kvs "property")
  let actual ← asStr s!"the actual of {what}" (← need what kvs "actual")
  let engine ← asStr s!"the engine of {what}" (← need what kvs "engine")
  -- The pair (spec, scenario) of the job; a job of `index_results` may leave it out, and then it
  -- is the pair of the job that holds it.
  let spec ← match field? kvs "spec", up with
    | some v, _ => asStr s!"the spec of {what}" v
    | none, some u => pure u.1
    | none, none => throw s!"{what} has no field spec"
  let scenario ← match field? kvs "scenario", up with
    | some v, _ => asStr s!"the scenario of {what}" v
    | none, some u => pure u.2
    | none, none => throw s!"{what} has no field scenario"
  let trace ← match ← need what kvs "trace" with
    | .null => pure none
    | t => some <$> readTrace s!"the trace of {what}" t
  let mut out : Array Claim := #[{ job, actual, engine, spec, scenario, trace }]
  if let some v := field? kvs "index_results" then
    let inner ← asArr s!"the index_results of {what}" v
    let mut n := 0
    for i in inner do
      out := out ++ (← readJob s!"index job {n} of {what}" (some (spec, scenario)) i)
      n := n + 1
  pure out

/-- A report: its claims, and whether it is the report of a `.tla` entry that talia imported (it
has the field `tla_names`, `src/cli/tla_command.rs`: the TLA+ name of each Talia name of the
import). -/
structure ReportClaims where
  claims : Array Claim
  imported : Bool
  /-- The record `sources`, when the report has it. -/
  sources : Option (Array Source)

/-- THE CLAIMS OF A REPORT, or the reason why the reader rejects it. -/
def readReport (b : ByteArray) : Except String ReportClaims := do
  let j ← parse b
  let kvs ← fieldsOf "the report" j
  onlyKnown "the report" reportFields kvs
  let format ← asStr "the format of the report" (← need "the report" kvs "format")
  if format != "talia-check-v1" then throw s!"the format {format} is not talia-check-v1"
  let jobs ← asArr "the jobs of the report" (← need "the report" kvs "jobs")
  let imported := (field? kvs "tla_names").isSome
  if let some v := field? kvs "tla_names" then discard <| asArr "the tla_names of the report" v
  let sources ← match field? kvs "sources" with
    | some v => some <$> readSources v
    | none => pure none
  let mut out := #[]
  let mut n := 0
  for job in jobs do
    out := out ++ (← readJob s!"job {n}" none job)
    n := n + 1
  let mut numbered := #[]
  for c in out do
    numbered := numbered.push { c with ordinal := numbered.size }
  pure { claims := numbered, imported, sources }

/-! ## The states of a trace -/

/-- A state of a trace as the reader rebuilds it: for each value, the name of the state in the
report and its keys, and the leaf (an integer, a Boolean or a name). Each leaf becomes an integer
of the reference by the kind of its state (`Values.lean`, `slotValue`). -/
abbrev NamedL := List ((String × List Int) × Leaf)

/-- What a JSON value is, in the words of a rejection. -/
def jKind : J → String
  | .null => "null"
  | .bool _ => "a Boolean"
  | .int _ => "an integer"
  | .real => "a number with a fraction or an exponent"
  | .str _ => "a name"
  | .arr _ => "a list"
  | .obj _ => "an object that is no map"

/-- The leaves of a JSON value at the name `root` and the keys `keys`: an integer, a Boolean, a
string (a case), or a map with integer keys, at any depth (`{"map": [{"key": K, "value": V},
...]}`). -/
partial def leaves (root : String) (keys : List Int) (v : J) : Except String NamedL :=
  match v with
  | .int i => .ok [((root, keys), .int i)]
  | .bool b => .ok [((root, keys), .bool b)]
  | .str c => .ok [((root, keys), .str c)]
  | .obj #[("map", .arr entries)] =>
    entries.toList.foldlM (fun acc e => do
      match e with
      | .obj kvs =>
        match kvs.size, field? kvs "key", field? kvs "value" with
        | 2, some (.int k), some sub => pure (acc ++ (← leaves root (keys ++ [k]) sub))
        | _, _, _ => throw s!"rejected: a map entry of {root} is no integer key with a value"
      | _ => throw s!"rejected: a map entry of {root} is no integer key with a value") []
  | v => .error s!"rejected: a value of {root} is {jKind v}, not an integer, a Boolean, a case name or a map with integer keys"

/-- A case written with the name of the file that declares its type (`red_light.Off`): the case
alone. Any other text is unchanged. -/
def unqualifyCase (p : Project) (T c : String) : String :=
  match c.splitOn "." with
  | [pre, c'] => if p.files.any (fun f => f.name == pre && f.enums.any (·.1 == T)) then c' else c
  | _ => c

/-- A spec or a scenario written with the name of the entry (`plain_in_indexed_twin.main`, as talia
writes it when a module declares a spec of the same name): the name alone. -/
def unqualifyEntry (p : Project) (s : String) : String :=
  match s.splitOn "." with
  | [pre, s'] => if pre == p.entry then s' else s
  | _ => s

/-- A map leaf names the scalar slot made by `expandMaps`. Instance leaves keep their keys. -/
def expandedLeafKey (mk : MapKeys) (key : String × List Int) : Except String (String × List Int) :=
  match mk.lookup key.1 with
  | none => .ok key
  | some ks =>
    match key.2 with
    | [v] =>
      if ks.contains v then .ok (slotName key.1 v, [])
      else .error s!"rejected: the trace has a value for {slotName key.1 v}, and {key.1} has no key {v}"
    | _ => .error s!"rejected: a value of {key.1} is not a map with one level of integer keys"

/-- THE INTEGERS OF A STATE OF A TRACE in the project `w`: each leaf by the kind of the state at
its place (`slotValue`). A leaf that is no value of its state rejects the trace; a name that no
place of the layout has is a value that the reference does not have. -/
def toNamedInts (w : World) (kinds : List SKind) (mk : MapKeys) (st : NamedL) : Except String Named :=
  st.mapM (fun e => do
    let key ← expandedLeafKey mk e.1
    match (w.lay.zip kinds).find? (fun sk => slotKey sk.1 == key) with
    | some (_, k) =>
      -- talia writes a case of a type of a module with the name of the module (`red_light.Off`);
      -- the enum types have distinct names (`enumNameRefusal`), so the case is the same.
      let leaf := match k, e.2 with
        | .enum T, .str c => Leaf.str (unqualifyCase w.proj T c)
        | _, l => l
      match slotValue (enumTable w.proj) k leaf with
      | .ok i => .ok (key, i)
      | .error why =>
        let shown := if e.1.2.isEmpty then e.1.1 else s!"{e.1.1}{e.1.2.map (fun k => s!"[{k}]") |>.foldl (· ++ ·) ""}"
        let value := match e.2 with
          | .int v => toString v
          | .bool b => toString b
          | .str c => s!"\"{c}\""
        .error s!"rejected: the value {value} of {shown} is {why}"
    | none => .error "unchecked: the trace has a value that is no state of the reference")

/-- The name and the keys of a change path: `cs.n[1]` is `cs.n` and `[1]`. Each key is an
integer in brackets, and nothing follows the last one. -/
def splitPath (path : String) : Except String (String × List Int) := do
  match path.splitOn "[" with
  | [] => throw "rejected: an empty change path"
  | root :: rest =>
    if root.isEmpty then throw s!"rejected: the change path {path} has no name"
    let keys ← rest.mapM (fun part =>
      match part.splitOn "]" with
      | [k, ""] =>
        match k.toInt? with
        | some i => pure i
        | none => throw s!"rejected: the change path {path} has a key that is no integer"
      | _ => throw s!"rejected: the change path {path} is no name with keys in brackets")
    pure (root, keys)

/-- The values at the name `root` with keys that start with `keys`. -/
def under (st : NamedL) (root : String) (keys : List Int) : NamedL :=
  st.filter (fun e => e.1.1 == root && e.1.2.take keys.length == keys)

/-- One change of a step: the values at its path are replaced by the value after. The value
before must be the value of the state before the step. -/
def applyChange (i : Nat) (initial : Bool) (st : NamedL) (ch : Change) : Except String NamedL := do
  let (root, keys) ← splitPath ch.path
  let old := under st root keys
  if initial then
    if !old.isEmpty || ch.before.isSome then
      throw s!"rejected: step 0 sets {ch.path} twice or gives a value before"
  else
    if old.isEmpty then throw s!"rejected: step {i} changes {ch.path}, which no state holds"
    match ch.before with
    | none => throw s!"rejected: step {i} changes {ch.path} with no value before"
    | some before =>
      let b ← leaves root keys before
      if !(b.all (fun e => old.contains e) && old.all (fun e => b.contains e)) then
        throw s!"rejected: step {i} changes {ch.path} from a value that is not its value in state {i - 1}"
  let a ← leaves root keys ch.after
  pure ((st.filter (fun e => !(e.1.1 == root && e.1.2.take keys.length == keys))) ++ a)

/-- A step of the symbolic engine that takes no action: Z3 writes the action `stutter` and no
change between two equal states (`src/symbolic/encode/traces.rs`). It is no step of `succOf`
(unless the model has a step that changes nothing), so the reader leaves it out. To leave out a
state equal to the state before it changes what an accepted trace shows only by that step:
`checkClaim_sound` holds for the list of states that the check accepts. Only a step of the
symbolic engine is left out, as talia's replay does (`src/explore/replay_facts.rs`). -/
def isStutter (symbolic : Bool) (step : Step) : Bool :=
  symbolic && !step.initial && step.action == "stutter" && step.changes.isEmpty

/-- Two change paths that overlap: one is the other or a part of it (`x` and `x[1]`). -/
def pathsOverlap (a b : String × List Int) : Bool :=
  a.1 == b.1 && (a.2.take b.2.length == b.2 || b.2.take a.2.length == a.2)

/-- The states of a trace, from its steps. No state holds two values for one name. No two changes
of one step overlap, so the value before of each change is a value of the state before the
step. -/
def traceStates (symbolic : Bool) (check : NamedL → Except String Unit) (steps : Array Step) :
    Except String (List NamedL) := do
  let mut st : NamedL := []
  let mut out : List NamedL := []
  let mut i := 0
  for step in steps do
    if step.initial != (i == 0) then
      throw s!"rejected: step {i} {if i == 0 then "is not" else "is"} an initial step"
    if !isStutter symbolic step then
      let mut seen : List (String × List Int) := []
      for ch in step.changes do
        let path ← splitPath ch.path
        if seen.any (pathsOverlap path) then
          throw s!"rejected: step {i} changes {ch.path} twice, or a path that overlaps another change of the step"
        seen := path :: seen
        st ← applyChange i step.initial st ch
      if (st.map (·.1)).eraseDups.length != st.length then
        throw s!"rejected: state {i} holds two values for one name"
      check st
      out := out ++ [st]
    i := i + 1
  if out.isEmpty then throw "rejected: the trace has no state"
  pure out

/-! ## The answer for a job -/

/-- The result for one job with a trace. -/
inductive Answer where
  | accepted
  | rejected (reason : String)
  | out (c : Coverage) (reason : String)
  | error (reason : String)

/-- A refusal of the reference (`refused: R`): R. -/
def refusedText (e : String) : Option String := (e.dropPrefix? "refused: ").map (·.toString)

/-- The class of a refusal of `traceTarget` for the job `job`: a temporal job, the job of the
types and ranges, or a form of the property that the reference refuses. -/
def targetClass (w : World) (job : String) : Coverage :=
  match allCtxs w 64 (entryCtx w.proj) with
  | .error _ => .job
  | .ok cs =>
    match findProp job cs with
    | some (c, pr) =>
      match pr.kind, signRefusal w.proj c.files pr with
      | .temporal _, none => .temporal
      | _, _ => .job
    | none => if (findAssert job cs).isNone && job == "<structural>" then .typesRanges else .job

/-- THE COVERAGE OF A JOB, in the order in which `checkJobTrace` reads it: the refusals of the
project, the layout, the `step` block, the initial state, then the target of the job. None: the
check reads the job. -/
def coverage (p : Project) (actual job : String) : Option (Coverage × String) :=
  match projectRefusals p with
  | r :: _ => some (.model, r)
  | [] =>
    match layoutOf p with
    | .error e => (refusedText e).map (.model, ·)
    | .ok lay =>
      let w : World := { proj := p, lay := lay }
      match stepBlock p with
      | .error e => (refusedText e).map (.model, ·)
      | .ok _ =>
        match initState w with
        | .error e => (refusedText e).map (.model, ·)
        | .ok _ =>
          match traceTarget w actual job with
          | .error e => (refusedText e).map (targetClass w job, ·)
          | .ok _ => none

/-- The answer of the check: a refusal that `coverage` has not placed is met in the evaluation
of the trace. -/
def answerOf (r : Res Unit) : Answer :=
  match r with
  | .ok () => .accepted
  | .error e =>
    match e.dropPrefix? "rejected: ", refusedText e with
    | some rest, _ => .rejected rest.toString
    | none, some rest => .out .evaluation rest
    | none, none =>
      if deepMsgs.contains e then .out .depth e
      else .error (((e.dropPrefix? "unchecked: ").map (·.toString)).getD e)

def mappedAssertJob (q : Project) (job : String) : Bool :=
  match layoutOf q with
  | .error _ => false
  | .ok lay =>
    match allCtxs { proj := q, lay := lay } 64 (entryCtx q) with
    | .error _ => false
    | .ok cs => (findMappedAssert job cs).isSome

/-- The answer for a claim, or none when the claim has no trace to check (no trace, or a
result that is no failure of a safety job and no counterexample to induction). -/
def claimAnswer (p : Project) (imported : Bool) (c : Claim) : Option Answer :=
  match c.trace with
  | none => none
  | some t =>
    if t.fits && c.actual != "Counterexample" then
      some (.rejected s!"the trace of {c.job} has the field fits and claims {c.actual}; only the counterexample of an assert of an instance with maps has it")
    else if imported && (c.actual == "NotInductive" ||
        ["Counterexample", "Witness", "Deadlock"].contains c.actual) then
      some (.out .imported "a trace of a .tla spec that talia imported is not in this check")
    else if c.actual == "NotInductive" then
      some (.out .induction "a counterexample to induction (--inductive) is not in this check")
    else if !["Counterexample", "Witness", "Deadlock"].contains c.actual then none
    else if t.lasso then
      some (.out .lasso "a lasso trace (a temporal or refinement job) is not in this check")
    else
      -- The project of the pair (spec, scenario) of the job (`Select.lean`): a spec or a scenario
      -- that the model does not have, or that the spec does not run, rejects the claim.
      let spec := unqualifyEntry p c.spec
      let scenario := unqualifyEntry p c.scenario
      match selectProject p spec scenario with
      | .error e =>
        match e.dropPrefix? "rejected: ", refusedText e with
        | some rest, _ => some (.rejected rest.toString)
        | none, some rest => some (.out .model rest)
        | none, none => some (.error e)
      | .ok q0 =>
        -- The expansion of the maps of the project of the pair (`Maps.lean`): each key of a map is
        -- one state `x[k]`; `checkClaim` expands the same project again.
        match expandMaps q0 with
        | .error e =>
          match e.dropPrefix? "rejected: ", refusedText e with
          | some rest, _ => some (.rejected rest.toString)
          | none, some rest => some (.out .model rest)
          | none, none => some (.error e)
        | .ok (mk, q) =>
          if t.fits && !mappedAssertJob q c.job then
            some (.rejected s!"the trace of {c.job} has the field fits, and {c.job} is no assert of an instance with maps")
          else
          match coverage q c.actual c.job with
          | some (cl, r) => some (.out cl r)
          | none =>
            -- The places and the kinds of the states of the selected project.
            let placed : Except String (World × List SKind) := do
              let lay ← layoutOf q
              let w : World := { proj := q, lay := lay }
              pure (w, ← layoutKinds w)
            match placed with
            | .error e => some (answerOf (.error e))
            | .ok (w, kinds) =>
              -- Each state is read by the kinds of its states as soon as it is rebuilt, so that a
              -- value of the wrong kind is named at the step that writes it (a later step that
              -- changes it would otherwise reject first, without naming the value).
              let early (st : NamedL) : Except String Unit :=
                match toNamedInts w kinds mk st with
                | .error e => if e.startsWith "rejected: " then .error e else .ok ()
                | .ok _ => .ok ()
              match traceStates (c.engine == "symbolic") early t.steps with
              | .error e => some (.rejected (((e.dropPrefix? "rejected: ").map (·.toString)).getD e))
              | .ok states =>
                -- Each leaf by the kind of its state in the selected project (`slotValue`).
                match states.mapM (toNamedInts w kinds mk) with
                | .error e => some (answerOf (.error e))
                | .ok named =>
                  -- `checkClaim` selects the same project again; its theorem is `checkClaim_sound`.
                  some (answerOf (checkClaim p spec scenario c.actual c.job named))

/-- A field of a line: no tab and no line break. -/
def cleanField (s : String) : String :=
  s.map (fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c)

def Answer.fields : Answer → List String
  | .accepted => ["accepted"]
  | .rejected r => ["rejected", r]
  | .out c r => ["out", c.code, r]
  | .error r => ["error", r]

/-- The line of a claim. -/
def claimLine (c : Claim) (a : Answer) : String :=
  "\t".intercalate ((["trace", toString c.ordinal, c.job, c.actual, c.engine] ++ a.fields).map cleanField)

/-- The line of the format. -/
def formatLine : String := s!"format\t{traceFormat}\t{traceFormatVersion}"

/-- THE BINDING of a report to the model files that the check reads. `read` is each
file that the check reads, its path and its text, the entry first; `missing` is each name that a
`use` line names and the folder of the entry does not hold. The names of the files are not
compared, only their texts. -/
def bindSources (read : List (String × String)) (missing : List String)
    (sources : Option (Array Source)) : Except String Unit := do
  for m in missing do
    -- A built-in library (`std:...`) is no file: talia does not record it, the reference refuses it.
    if !m.contains ':' then
      throw s!"the model uses {m}, and the folder of the entry has no file {m}.tal"
  let some srcs := sources
    | throw "the report has no field sources (the text of each model file that talia read)"
  for s in srcs do
    if s.text.isNone then
      throw s!"the report holds only the hash of {s.file} (--no-source-text); the check compares the text of each file"
  -- The entry is one of the files read, so the texts bind it too. Its place in `sources` is not
  -- compared: talia records the files that a `use` reaches before the entry.
  if read.isEmpty then throw "the check reads no entry file"
  let mut left := read
  for s in srcs do
    let t := s.text.getD ""
    match left.find? (·.2 == t) with
    | some f => left := left.erase f
    | none => throw s!"the text of {s.file} in the report is not the text of a file that the check reads"
  if let (path, _) :: _ := left then
    throw s!"the check reads {path}, whose text is no source of the report"

/-- THE LINES OF A REPORT, and the exit code: 0 when the reader reads the report and it is bound
to the files of the check (a line per job with a trace), 1 when it rejects the report or the
report is not bound. -/
def renderTraces (p : Project) (read : List (String × String)) (missing : List String)
    (b : ByteArray) : List String × UInt32 :=
  match readReport b with
  | .error e => ([formatLine, s!"report\trejected\t{cleanField e}"], 1)
  | .ok r =>
    let bound : Except String Unit :=
      if r.imported then .ok () else bindSources read missing r.sources
    match bound with
    | .error e => ([formatLine, s!"report\tunbound\t{cleanField e}"], 1)
    | .ok () =>
      (formatLine :: r.claims.toList.filterMap (fun c =>
        (claimAnswer p r.imported c).map (claimLine c)), 0)

/-- The lines of `--version`: the program and its output format, the Lean version, and the
closed list of the classes out of coverage. -/
def versionLines : List String :=
  [s!"talia-ref\t{traceFormat}\t{traceFormatVersion}", s!"lean\t{Lean.versionString}"] ++
    Coverage.all.map (fun c => s!"out\t{c.code}\t{c.text}")

end Talia.Ref
