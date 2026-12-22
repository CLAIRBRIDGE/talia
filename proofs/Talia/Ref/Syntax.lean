/-!
# The reference: syntax

 The other files of `proofs/Talia/` state the rules
over states and behaviours. They have no term, no binder and no name, so no theorem there
can see a name that is looked up without its binder, or a step formula that got no frame.
This file gives the syntax: terms with binders, properties, a module (one file), a project
(files by name and an entry).

A name is a string and a binder is a name (not a de Bruijn index): the rules on capture are
rules on names. An index of an instance (`cs[i]`) and an argument of a call (`add(j)`) are a
literal or a name (`Atom`); the reader refuses any other form.

Each form of the language that is not here is refused by the reader with a named reason
(`Term.refuse`, `Stmt.refuse`, `PropKind.refused`, `File.unread`, `File.refusals`).
-/

namespace Talia.Ref

/-- An index of an instance or an argument of a call: a literal or a name. -/
inductive Atom where
  | int (v : Int)
  | name (x : String)
  deriving Repr, BEq, Inhabited

/-- One step of an instance path: `a`, `cs[1]`, `cs[i]`. -/
structure Seg where
  name : String
  index : Option Atom
  deriving Repr, BEq, Inhabited

/-- An instance path as it is written: `o.c`, `cs[i]`. -/
abbrev Path := List Seg

/-- `!` and unary `-`. -/
inductive Op1 where
  | not | neg
  deriving Repr, BEq, Inhabited

/-- The binary operators. `mem` is `in`, `nmem` is `notin`. -/
inductive Op2 where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  | and | or | imp | iff
  | mem | nmem
  deriving Repr, BEq, Inhabited

/-- A term. `ref` is a name with an optional instance path and an optional prime: a bound
name, a state (`n`, `n'`, `a.n`, `cs[i].n'`), a const, a param, a property read by name
(`up`, `c.P`, `cs[i].P`), or a test of an action with no argument (`go`, `c.go`). Which one
it is, is decided by the scope and the declarations (`Sem.lean`), not by the syntax. `call`
is a test of an action with arguments (`add(2)`, `cs[i].add(j)`), or a call of a `fn`
(`lim()`, `bump(n)`). `range` and the two set
forms are the finite sets (`lo..hi`, `{a, b}`); `quant` is `all x in S { body }` and
`any x in S { body }`. `refuse` is a form outside the reference. -/
inductive Term where
  | int (v : Int)
  | bool (b : Bool)
  | ref (path : Path) (name : String) (primed : Bool)
  | call (path : Path) (name : String) (args : List Atom)
  | enabled (path : Path) (name : String) (args : List Atom)
  | un (op : Op1) (a : Term)
  | bin (op : Op2) (a b : Term)
  | ite (c t e : Term)
  | letE (x : String) (v body : Term)
  | range (lo hi : Term)
  | setNil
  | setCons (e rest : Term)
  | quant (all : Bool) (x : String) (dom body : Term)
  | refuse (reason : String)
  /-- `unreachable("text")`: a place that no state may reach. It has no value; a state that
  reaches it stops the run with an evaluation fault (`Sem.lean`, `eval`). -/
  | unreachable (text : String)
  deriving Repr, Inhabited

/-- The shapes of a temporal property that the reference reads. A step formula is read only
in the first two. `leadsTo` is `always { A => eventually { B } }` over states. -/
inductive TShape where
  | alwaysEventually | eventuallyAlways | always | eventually | leadsTo
  deriving Repr, BEq, Inhabited

/-- The kind of a property. An `invariant` is a state invariant or a step invariant: its
body decides (`Inst.lean`, `isStep`). -/
inductive PropKind where
  | invariant
  | reach
  | temporal (shape : TShape)
  | refused (reason : String)
  deriving Repr, BEq, Inhabited

/-- A property: `invariant`, `reach`, `temporal`. `goal` is the `B` of `leadsTo`. -/
structure Property where
  name : String
  kind : PropKind
  body : Term
  goal : Term := .bool true
  deriving Repr, Inhabited

/-- A statement of an action, of `init` or of the `step` block. `choose` with no binder has
one alternative per statement; `chooseIn` runs its body for one value of the binder.
`next` holds the writes `n' = e` (in `init`: `n = e`). -/
inductive Stmt where
  | require (e : Term)
  | assert (name : String) (e : Term)
  | letS (x : String) (e : Term)
  | next (writes : List (String × Term))
  | call (path : Path) (name : String) (args : List Atom)
  | choose (alts : List Stmt)
  | chooseIn (x : String) (dom : Term) (body : List Stmt)
  | refuse (reason : String)
  deriving Repr, Inhabited

/-- What a `use` line selects. -/
inductive UseSel where
  | plain
  | star
  | names (ns : List String)
  deriving Repr, Inhabited

/-- `use f`, `use f *`, `use f { names }`. -/
structure Use where
  file : String
  sel : UseSel
  deriving Repr, Inhabited

/-- THE KIND OF THE VALUES OF A STATE (the tutorial bar, 2026-11-17). The state of the entry is
a list of integers (`Sem.lean`, `St`): an `Int` state holds its value, a `Bool` state 0 or 1, a
state of an enum type the code of its case (`Values.lean`, `caseCode`). A read decodes the slot
by its kind and a write encodes it (`Sem.lean`, `decodeVal`, `encodeVal`). Language reference,
"Values and collections". -/
inductive SKind where
  | int
  | bool
  | enum (ty : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `state n: Int`, `state n: lo..hi`, `state n: Bool`, `state n: T` for an enum `T`, or a state
with no type (its kind comes from its `init` value, `Read.lean`). -/
structure StateDecl where
  name : String
  range : Option (Term × Term)
  kind : SKind := .int
  deriving Repr, Inhabited

/-- `action name(params) { body }`. -/
structure Action where
  name : String
  params : List String
  body : List Stmt
  deriving Repr, Inhabited

/-- `fn name(params) -> Int { body }`: a function of integers. -/
structure FnDecl where
  name : String
  params : List String
  body : Term
  deriving Repr, Inhabited

/-- `inst a = m(args)`, `inst cs[i in S] = m(args)`, with an optional `maps { n = e }`. -/
structure Inst where
  name : String
  index : Option (String × Term)
  module : String
  args : List (String × Term)
  maps : Option (List (String × Term))
  deriving Repr, Inhabited

/-- `fair a.go`, `fair cs[i].go`, `fair b.put(0)`. -/
structure Fair where
  path : Path
  name : String
  args : Option (List Atom)
  deriving Repr, Inhabited

/-- `spec name { clauses }`: the clauses of ONE spec. The reader keeps each spec apart, and the
project of one spec gets its clauses (`Select.lean`, `selectProject`). `runs` holds the names of
its `run` clauses; `refusals` each clause that the reference does not read (a `constraint`, a
`view`, ...): it refuses the jobs of this spec only. Language reference, "Properties and specs";
the checker keeps the clauses per spec (`src/ast.rs`, `DeclKind::Spec`). -/
structure SpecDecl where
  name : String
  fairs : List Fair := []
  allowDeadlock : Bool := false
  constraints : List Term := []
  runs : List String := []
  refusals : List String := []
  deriving Repr, Inhabited

/-- `scenario name { param = value ... }`. `owner` is the spec that owns the scenario (the
checker's `DeclKind::Scenario { spec }`, `src/plan/cases.rs`); the parser writes none
(`src/parser/declarations.rs`), so the reader writes none. Language reference, "Scenarios". -/
structure ScenarioDecl where
  name : String
  owner : Option String := none
  values : List (String × Term) := []
  deriving Repr, Inhabited

/-- One file. `unread` holds each declaration that the reader does not read (a `fn`, a
`update`, a `type`), by its name and its kind: a read of such a name is refused.
`refusals` holds each form that changes every job (a `constraint`, a `scenario`).
`constraints` holds the body of each `action constraint` of a spec. -/
structure File where
  name : String
  uses : List Use := []
  consts : List (String × Term) := []
  params : List String := []
  states : List StateDecl := []
  init : Option (List Stmt) := none
  actions : List Action := []
  fns : List FnDecl := []
  deriveds : List (String × Term) := []
  props : List Property := []
  insts : List Inst := []
  step : Option (List Stmt) := none
  fairs : List Fair := []
  constraints : List Term := []
  allowDeadlock : Bool := false
  specs : Nat := 0
  unread : List (String × String) := []
  refusals : List String := []
  /-- Each spec of the file, apart. `fairs`, `constraints`, `allowDeadlock` and `specs` above
  hold the clauses of the SELECTED spec only (`Select.lean`, `selectProject`); the reader leaves
  them empty. -/
  specDecls : List SpecDecl := []
  /-- Each scenario of the file. -/
  scenarios : List ScenarioDecl := []
  /-- Each enum type of the file (`type T { A B }`, cases with no fields), with its cases in the
  order of the text. -/
  enums : List (String × List String) := []
  /-- The name of each `env` declaration. `env` changes no transition relation: the reader reads
  `env action a` as `action a` (`Read.lean`, `readDecl_env`) and keeps the names here only to
  refuse a project that also has a `process` (`envProcessRefusal`). -/
  envs : List String := []
  /-- Each state map with a fixed key set (`state x[K]`), with its key set `K` as written. Until
  the expansion (`Maps.lean`, `expandMaps`) the map is the state `x` of `states`, its reads are
  calls of `x[]`, and its keyed writes and fills are writes to `x[]`; after the expansion each
  key `v` is the state `x[v]` and this list is empty. -/
  maps : List (String × Term) := []
  deriving Repr, Inhabited

/-- Files by name, and the entry. -/
structure Project where
  files : List File
  entry : String
  deriving Repr, Inhabited

end Talia.Ref
