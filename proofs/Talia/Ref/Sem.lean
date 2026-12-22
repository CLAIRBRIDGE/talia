import Talia.WriterFrame
import Talia.Ref.Syntax

/-!
# The reference: values, the evaluator, the readings, a finite graph

1. `eval`: the value of a term on a pair of states, with a scope of bound names. A bound
   name hides a declaration of the same name. A primed name, a call and the operand of `enabled` read the
   declaration. The declarations are a parameter (`Decls`): `Inst.lean` builds them for a
   module alone and for a copy of a module under an instance, with one function.
2. `readStep` and `RF.rd`: the reading of a step formula. `readStep` is `Mode.rd` of
   `TemporalRead.lean` on the values of the frame, so "framed" and "changed" are the
   definitions of the library, with a syntax in front of them.
3. A finite graph, and the verdict of each kind of job on it. A behaviour may stutter in
   each state. Weak fairness is per action, and per argument for an action
   with parameters.
-/

namespace Talia.Ref

/-- A value: an integer, a Boolean, or a finite set of integers. -/
inductive Val where
  | int (v : Int)
  | bool (b : Bool)
  | set (vs : List Int)
  deriving Repr, BEq, Inhabited

/-- A result, or the reason why there is none: `fault: ...` is an evaluation fault of the
model, `refused: ...` is a case that the reference does not decide. -/
abbrev Res := Except String

/-- The state of the entry: the value of each state variable, in the order of the layout
(`Inst.lean`). -/
abbrev St := Array Int

/-- The bound names, the nearest binder first. -/
abbrev Scope := List (String × Val)

/-- An instance path with the value of each index. -/
abbrev IPath := List (String × Option Int)

/-- What a module declares, as the evaluator reads it. `read p x primed` is the value of the
declared name `x` (a state, a const, a param, a property read by name, an action tested
with no argument) of the instance at `p`; `test` is a call with arguments: a test of an
action, or the value of a `fn`;
`enabled` reads one state. -/
structure Decls where
  declared : String → Bool
  read : IPath → String → Bool → St → St → Res Val
  test : IPath → String → List Int → St → St → Res Val
  enabled : IPath → String → List Int → St → Res Val

/-- Which one is read when a binder and a declaration have one name. `scopeFirst` is the
language (the binder). `declFirst` is the fault (the declaration); it is
here only for the theorem `resolution_agrees`. -/
inductive Order where
  | scopeFirst
  | declFirst

/-- The value that a bare name has from the scope, if it has one. -/
def bound (o : Order) (D : Decls) (sc : Scope) (x : String) : Option Val :=
  match o with
  | .scopeFirst => sc.lookup x
  | .declFirst => if D.declared x then none else sc.lookup x

/-- THE BINDER IS READ FIRST: in the language a bare name that a binder binds has its bound
value, also when a declaration has the same name. The lookup "the declaration first" (the
fault) is false for this statement. -/
theorem bound_scope_first (D : Decls) (sc : Scope) (x : String) :
    bound .scopeFirst D sc x = sc.lookup x := rfl

/-- THE FAILURES FOR DEPTH: the reference bounds each recursion by a depth, and a recursion
that reaches its bound fails with one of these texts. Each other failure of the reference
starts with `refused: ` or `fault: `; a reason that a term, a statement, a file or a property
kind carries is put after `refused: ` (`Ref/Review.lean`, `carried_not_depth`). So no carried
text is a failure for depth. -/
def deepMsgs : List String :=
  ["depth: a term is too deep", "depth: the names are too deep",
   "depth: the instances are too deep", "depth: the statements are too deep",
   "depth: a formula is too deep"]

/-- An integer value. -/
def asInt : Val → Res Int
  | .int v => pure v
  | _ => throw "fault: a value is not an integer"

/-- A Boolean value. -/
def asBool : Val → Res Bool
  | .bool b => pure b
  | _ => throw "fault: a value is not a Boolean"

/-- A set value. -/
def asSet : Val → Res (List Int)
  | .set vs => pure vs
  | _ => throw "fault: a value is not a set"

/-- THE VALUE OF A SLOT of the state, by the kind of its state (`SKind`): an integer for an
`Int` state and for an enum state (the code of the case), a Boolean for a `Bool` state (0 is
`False`, 1 is `True`; any other integer is a fault). The tutorial bar, 2026-11-17. -/
def decodeVal : SKind → Int → Res Val
  | .int, v => pure (.int v)
  | .bool, v =>
    if v = 0 then pure (.bool false)
    else if v = 1 then pure (.bool true)
    else throw "fault: a Boolean state holds no Boolean"
  | .enum _, v => pure (.int v)

/-- THE SLOT OF A VALUE written to a state of a kind: the inverse of `decodeVal`. A value of
another kind is a fault. LIMIT: a case is its integer code, so an integer written into an enum
state is kept (the type check of the checker refuses such a model). The tutorial bar,
2026-11-17. -/
def encodeVal : SKind → Val → Res Int
  | .int, v => asInt v
  | .bool, .bool b => pure (if b then 1 else 0)
  | .bool, _ => throw "fault: a value is not a Boolean"
  | .enum _, .int v => pure v
  | .enum _, _ => throw "fault: a value is not a case"

/-- The value of an index or of an argument: the bound value of a name, else the declared
value of the name (a state, a const, a param). -/
def atomInt (o : Order) (D : Decls) (sc : Scope) (s t : St) : Atom → Res Int
  | .int v => pure v
  | .name x =>
    match bound o D sc x with
    | some v => asInt v
    | none => D.read [] x false s t >>= asInt

/-- The values of the arguments of a call. -/
def atomsInt (o : Order) (D : Decls) (sc : Scope) (s t : St) : List Atom → Res (List Int)
  | [] => pure []
  | a :: rest => do
    let v ← atomInt o D sc s t a
    let r ← atomsInt o D sc s t rest
    pure (v :: r)

/-- One step of an instance path with the value of its index. -/
def resolveSeg (o : Order) (D : Decls) (sc : Scope) (s t : St) (seg : Seg) :
    Res (String × Option Int) :=
  match seg.index with
  | none => pure (seg.name, none)
  | some a => do
    let v ← atomInt o D sc s t a
    pure (seg.name, some v)

/-- An instance path with the value of each index. -/
def resolvePath (o : Order) (D : Decls) (sc : Scope) (s t : St) : Path → Res IPath
  | [] => pure []
  | seg :: rest => do
    let a ← resolveSeg o D sc s t seg
    let r ← resolvePath o D sc s t rest
    pure (a :: r)

/-- THE VALUE OF A NAME. A bare name with no prime is the bound value when a binder binds
it. Else it is the declaration: of the module, or of the instance at the path. A primed
name is always the declaration. -/
def evalRef (o : Order) (D : Decls) (sc : Scope) (s t : St) (path : Path) (x : String)
    (primed : Bool) : Res Val :=
  if path.isEmpty && !primed then
    match bound o D sc x with
    | some v => pure v
    | none => D.read [] x false s t
  else do
    let p ← resolvePath o D sc s t path
    D.read p x primed s t

/-- `!` and unary `-`. -/
def op1 : Op1 → Val → Res Val
  | .not, .bool b => pure (.bool (!b))
  | .neg, .int v => pure (.int (-v))
  | _, _ => throw "fault: an operand has the wrong type"

/-- The strict binary operators. A division is decided only for a dividend that is not
negative and a positive divisor: there each rounding rule gives one value. -/
def op2 : Op2 → Val → Val → Res Val
  | .add, .int a, .int b => pure (.int (a + b))
  | .sub, .int a, .int b => pure (.int (a - b))
  | .mul, .int a, .int b => pure (.int (a * b))
  | .div, .int a, .int b =>
    if b = 0 then throw "fault: division by zero"
    else if b < 0 || a < 0 then throw "refused: a division with a negative operand"
    else pure (.int (a / b))
  | .mod, .int a, .int b =>
    if b = 0 then throw "fault: division by zero"
    else if b < 0 || a < 0 then throw "refused: a division with a negative operand"
    else pure (.int (a % b))
  | .eq, .int a, .int b => pure (.bool (a == b))
  | .eq, .bool a, .bool b => pure (.bool (a == b))
  | .ne, .int a, .int b => pure (.bool (a != b))
  | .ne, .bool a, .bool b => pure (.bool (a != b))
  | .lt, .int a, .int b => pure (.bool (decide (a < b)))
  | .le, .int a, .int b => pure (.bool (decide (a ≤ b)))
  | .gt, .int a, .int b => pure (.bool (decide (a > b)))
  | .ge, .int a, .int b => pure (.bool (decide (a ≥ b)))
  | .iff, .bool a, .bool b => pure (.bool (a == b))
  | .mem, .int a, .set vs => pure (.bool (vs.contains a))
  | .nmem, .int a, .set vs => pure (.bool (!vs.contains a))
  | _, _, _ => throw "fault: an operand has the wrong type"

/-- `body` for each value of a list. -/
def forallInts (f : Int → Res Bool) : List Int → Res Bool
  | [] => pure true
  | v :: vs => do
    if ← f v then forallInts f vs else pure false

/-- `body` for one value of a list. -/
def existsInts (f : Int → Res Bool) : List Int → Res Bool
  | [] => pure false
  | v :: vs => do
    if ← f v then pure true else existsInts f vs

/-- The integers from `lo` to `hi`. -/
def rangeList (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map (fun (i : Nat) => lo + Int.ofNat i)

/-- THE FAULT OF A REACHED `unreachable("text")`: an evaluation fault of the model, as a
division by zero; its verdict is a refusal with this reason, never the verdict `depth`
(`Ref/Unreachable.lean`). -/
def unreachableFault (msg : String) : String := s!"fault: reached unreachable: {msg}"

/-- THE EVALUATOR: the value of a term on the step `s -> t`, with the scope `sc`. The first
argument bounds the depth of the term. A bare name with no prime is the bound value when a
binder binds it; else it is the declaration. -/
def eval (o : Order) (D : Decls) : Nat → Scope → St → St → Term → Res Val
  | 0, _, _, _, _ => throw "depth: a term is too deep"
  | n + 1, sc, s, t, tm =>
    match tm with
    | .int v => pure (.int v)
    | .bool b => pure (.bool b)
    | .ref path x primed => evalRef o D sc s t path x primed
    | .call path x args => do
      let p ← resolvePath o D sc s t path
      let vs ← atomsInt o D sc s t args
      D.test p x vs s t
    | .enabled path x args => do
      let p ← resolvePath o D sc s t path
      let vs ← atomsInt o D sc s t args
      D.enabled p x vs s
    | .un op a => do
      let v ← eval o D n sc s t a
      op1 op v
    | .bin .and a b => do
      let x ← eval o D n sc s t a >>= asBool
      if x then
        let y ← eval o D n sc s t b >>= asBool
        pure (.bool y)
      else pure (.bool false)
    | .bin .or a b => do
      let x ← eval o D n sc s t a >>= asBool
      if x then pure (.bool true)
      else
        let y ← eval o D n sc s t b >>= asBool
        pure (.bool y)
    | .bin .imp a b => do
      let x ← eval o D n sc s t a >>= asBool
      if x then
        let y ← eval o D n sc s t b >>= asBool
        pure (.bool y)
      else pure (.bool true)
    | .bin op a b => do
      let x ← eval o D n sc s t a
      let y ← eval o D n sc s t b
      op2 op x y
    | .ite c a b => do
      let x ← eval o D n sc s t c >>= asBool
      if x then eval o D n sc s t a else eval o D n sc s t b
    | .letE x v b => do
      let vv ← eval o D n sc s t v
      eval o D n ((x, vv) :: sc) s t b
    | .range lo hi => do
      let l ← eval o D n sc s t lo >>= asInt
      let h ← eval o D n sc s t hi >>= asInt
      pure (.set (rangeList l h))
    | .setNil => pure (.set [])
    | .setCons e r => do
      let v ← eval o D n sc s t e >>= asInt
      let rs ← eval o D n sc s t r >>= asSet
      pure (.set (v :: rs))
    | .quant all x dom body => do
      let vs ← eval o D n sc s t dom >>= asSet
      let f := fun (v : Int) => eval o D n ((x, .int v) :: sc) s t body >>= asBool
      let r ← if all then forallInts f vs else existsInts f vs
      pure (.bool r)
    | .refuse r => throw s!"refused: {r}"
    | .unreachable msg => throw (unreachableFault msg)

/-! ## The readings -/

/-- The values of the states of an instance: its frame. For the entry: the whole model. -/
abbrev Frame := List Int

/-- A read in a mode can be computed. -/
instance decRd {β : Type} [DecidableEq β] (m : Mode) (P : β → β → Prop)
    [∀ a b, Decidable (P a b)] (s t : β) : Decidable (m.rd P s t) := by
  cases m
  · exact inferInstanceAs (Decidable (t = s ∨ P s t))
  · exact inferInstanceAs (Decidable (t ≠ s ∧ P s t))

/-- ONE READ OF A STEP FORMULA: `Mode.rd` of `TemporalRead.lean` on the frame values `a`
(before) and `b` (after). Framed: the frame is unchanged, or `F`. Angle: the frame changed,
and `F`. On a step that leaves the frame unchanged `F` is not evaluated. -/
def readStep (m : Mode) (a b : Frame) (F : Res Bool) : Res Bool :=
  if b = a then pure (decide (m.rd (fun _ _ => False) a b))
  else do
    let v ← F
    pure (decide (m.rd (fun _ _ => v = true) a b))

/-- The other reading: a negation takes it (`neg_read`). -/
def swapMode : Mode → Mode
  | .framed => .angle
  | .angle => .framed

/-- A formula after the names are resolved. `st` reads one state. `atom` is one step
formula with its frame. `all`, `any` and `bind` carry a value that one state gives (a
quantifier over a set that reads no step, a `let` or an `if` whose value reads no step).
`refuse` is a case that the checker does not decide. -/
inductive RF where
  | st (q : St → Res Bool)
  | atom (fr : St → Res Frame) (F : St → St → Res Bool)
  | not (a : RF)
  | and (a b : RF)
  | or (a b : RF)
  | all (dom : St → Res (List Int)) (body : Int → RF)
  | any (dom : St → Res (List Int)) (body : Int → RF)
  | bind (v : St → Res Val) (body : Val → RF)
  | refuse (reason : String)

/-- The reading of a formula that is deeper than the depth bound: the failure for depth, in
each mode. -/
def RF.deep : RF := .st (fun _ => throw "depth: a formula is too deep")

/-- THE READING OF BOTH SIGNS of `A == B` and `A <=> B` (`different` false) and of `A != B`
(`different` true), from the readings of the two sides: `(A && B) || (!A && !B)`, and
`(A && !B) || (!A && B)`. Each side stands once at each sign: under `.not` a reading is read
in the other mode (`RF.rd`). -/
def RF.sides (different : Bool) (a b : RF) : RF :=
  if different then .or (.and a (.not b)) (.and (.not a) b)
  else .or (.and a b) (.and (.not a) (.not b))

/-- THE READING of a formula on a step `s -> t` in the mode `m`: the polarity rule. A step
formula is read with its own frame; a negation takes the other reading for what is below
it. -/
def RF.rd : RF → Mode → St → St → Res Bool
  | .st q, _, s, _ => q s
  | .atom fr F, m, s, t => do
    let a ← fr s
    let b ← fr t
    readStep m a b (F s t)
  | .not a, m, s, t => do
    let v ← a.rd (swapMode m) s t
    pure (!v)
  | .and a b, m, s, t => do
    if ← a.rd m s t then b.rd m s t else pure false
  | .or a b, m, s, t => do
    if ← a.rd m s t then pure true else b.rd m s t
  | .all dom body, m, s, t => do
    let vs ← dom s
    forallInts (fun v => (body v).rd m s t) vs
  | .any dom body, m, s, t => do
    let vs ← dom s
    existsInts (fun v => (body v).rd m s t) vs
  | .bind v body, m, s, t => do
    let x ← v s
    (body x).rd m s t
  | .refuse r, _, _, _ => throw s!"refused: {r}"

/-! ## A finite graph -/

/-- The name of a step: the instance, the action and the values of its arguments. A fair
clause names steps. -/
abbrev Label := IPath × String × List Int

/-- One step from a state: the next state and the name of each action that the step takes
(an action that calls another action gives two names). `stop`: the step fails an action
constraint, so the state that it reaches is checked and not expanded. -/
structure StepOut where
  next : St
  labels : List Label
  stop : Bool := false

/-- Each step from a state, and each assert that a path of the step block reaches, with
its truth. -/
structure Succ where
  outs : List StepOut
  events : List (String × Bool)

/-- The reachable graph. `edges` holds each step (a step that changes no state too); `dead`
holds each state with no step. `stopped` holds each place that a step failing an action
constraint reached: a node of its own (the same state reached by an allowed step is another
place), checked and not expanded. -/
structure Graph where
  states : Array St
  inits : List Nat
  edges : Array (Nat × Nat × List Label)
  dead : List Nat
  events : List (Nat × String × Bool)
  stopped : List Nat

/-- The count of states of the report: the places that are not stopped (the checker counts
the stopped states apart: `explore/reporting.rs`). -/
def Graph.count (g : Graph) : Nat := g.states.size - g.stopped.length

/-- One step of the graph: the places of its two states and the names of the step. -/
abbrev Edge := Nat × Nat × List Label

/-- A node of the search: a state, and whether a step that fails an action constraint
reached it. -/
abbrev Node := St × Bool

/-- The steps of the state at place `i` join the graph: a next node (the state and the flag
`stop`) that the graph does not have gets the next place. -/
def addOuts (i : Nat) : List StepOut → Array Node × Array Edge → Array Node × Array Edge
  | [], acc => acc
  | o :: rest, (states, edges) =>
    match states.findIdx? (· == (o.next, o.stop)) with
    | some j => addOuts i rest (states, edges.push (i, j, o.labels))
    | none => addOuts i rest (states.push (o.next, o.stop), edges.push (i, states.size, o.labels))

/-- What the search holds: the next place to expand, the nodes, the steps, the states with
no step, and the asserts that a path reached. -/
structure Search where
  next : Nat
  states : Array Node
  edges : Array Edge
  dead : List Nat
  events : List (Nat × String × Bool)

/-- THE SEARCH, one node per round, in the order of the places; the first argument bounds
the rounds. A stopped node is not expanded: it has no step and is no dead state (the checker: `explore/expansion.rs`, `search_level.rs`). -/
def exploreLoop (succ : St → Res Succ) : Nat → Search → Res Search
  | 0, x => pure x
  | fuel + 1, x =>
    if x.next < x.states.size then
      if x.states[x.next]!.2 then exploreLoop succ fuel { x with next := x.next + 1 }
      else do
        let r ← succ x.states[x.next]!.1
        let se := addOuts x.next r.outs (x.states, x.edges)
        exploreLoop succ fuel
          { next := x.next + 1, states := se.1, edges := se.2
            dead := if r.outs.isEmpty then x.next :: x.dead else x.dead
            events := r.events.foldl (fun acc ev => (x.next, ev.1, ev.2) :: acc) x.events }
    else pure x

/-- The initial states, each one time. -/
def initStates (inits : List St) : Array St :=
  inits.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]

/-- The places of the stopped nodes. -/
def stoppedOf (ns : Array Node) : List Nat :=
  (List.range ns.size).filter (fun i => ns[i]!.2)

/-- The reachable graph, or `refused: budget` when it has more than `budget` states. The
search is a structural recursion (`exploreLoop`), so a proof can follow it
(`Graph.lean`, `explore_agree`). An initial state is never stopped. -/
def explore (budget : Nat) (inits : List St) (succ : St → Res Succ) : Res Graph := do
  let states := initStates inits
  let x ← exploreLoop succ (budget + 1)
    { next := 0, states := states.map (fun s => (s, false)), edges := #[], dead := [], events := [] }
  if x.next < x.states.size || x.states.size > budget then
    throw "refused: budget (the model has too many states for the reference)"
  pure { states := x.states.map (·.1), inits := List.range states.size, edges := x.edges,
         dead := x.dead, events := x.events, stopped := stoppedOf x.states }

/-- Mark each state of a list that is not seen, and put it on the work list. -/
def markAll (n : Nat) : List Nat → Array Bool → List Nat → Array Bool × List Nat
  | [], seen, work => (seen, work)
  | v :: vs, seen, work =>
    if v < n && !seen[v]! then markAll n vs (seen.set! v true) (v :: work)
    else markAll n vs seen work

/-- One round of `reachSet`: the neighbours of each state of the work list. -/
def reachRound (n : Nat) (succs : Array (List Nat)) :
    List Nat → Array Bool → List Nat → Array Bool × List Nat
  | [], seen, work => (seen, work)
  | v :: cur, seen, work =>
    let st := markAll n succs[v]! seen work
    reachRound n succs cur st.1 st.2

/-- The rounds of `reachSet`. -/
def reachLoop (n : Nat) (succs : Array (List Nat)) : Nat → Array Bool → List Nat → Array Bool
  | 0, seen, _ => seen
  | k + 1, seen, work =>
    let st := reachRound n succs work seen []
    reachLoop n succs k st.1 st.2

/-- The states that `start` reaches over `succs`. Structural recursions (`markAll`,
`reachRound`, `reachLoop`), so that the kernel unfolds it. -/
def reachSet (n : Nat) (succs : Array (List Nat)) (start : List Nat) : Array Bool :=
  let st := markAll n start (Array.replicate n false) []
  reachLoop n succs (n + 1) st.1 st.2

/-- The lists of neighbours of a set of edges, forward and backward. -/
def adjacency (n : Nat) (es : List (Nat × Nat)) : Array (List Nat) × Array (List Nat) :=
  es.foldl (fun (acc : Array (List Nat) × Array (List Nat)) e =>
    if e.1 < n && e.2 < n then
      (acc.1.set! e.1 (e.2 :: acc.1[e.1]!), acc.2.set! e.2 (e.1 :: acc.2[e.2]!))
    else acc) (Array.replicate n [], Array.replicate n [])

/-- The loop of `sccs` over the states in their order. -/
def sccLoop (n : Nat) (live : Array Bool) (fwd bwd : Array (List Nat)) :
    List Nat → Array Bool → List (List Nat) → List (List Nat)
  | [], _, out => out
  | v :: vs, assigned, out =>
    if live[v]! && !assigned[v]! then
      let f := reachSet n fwd [v]
      let b := reachSet n bwd [v]
      let comp := (List.range n).filter (fun w => f[w]! && b[w]!)
      sccLoop n live fwd bwd vs (comp.foldl (fun a w => a.set! w true) assigned) (comp :: out)
    else sccLoop n live fwd bwd vs assigned out

/-- The strongly connected components of the states `live`. -/
def sccs (n : Nat) (live : Array Bool) (fwd bwd : Array (List Nat)) : List (List Nat) :=
  sccLoop n live fwd bwd (List.range n) (Array.replicate n false) []

/-- A fair action is enabled in a state: a step with its name leaves the state and changes
it (TLA+ `ENABLED <<A>>_vars`). A step into a stopped node counts (the checker:
`explore/liveness/components.rs`, `enabled`, over the steps before the steps into stopped
states are dropped; TLC does the same); the states are compared, so a step into the stopped
copy of the same state changes no state. -/
def enabledAt (g : Graph) (u : Label) (i : Nat) : Bool :=
  g.edges.any (fun e => e.1 == i && g.states[e.2.1]! != g.states[i]! && e.2.2.contains u)

/-- THE SEARCH FOR A FAIR LASSO. Is there a behaviour that starts in `starts`, stays in the
states `okState`, and from some point on takes only steps `okEdge` (a stutter step is a
step), takes a step `need` infinitely often when `need` is given, and meets weak fairness
for each of `units`? The loop of such a behaviour lies in one strongly connected component
of the allowed steps, and the whole component is the best loop for weak fairness: it takes
the most steps and visits the most states. A stopped node is out of the search: no start,
no step, no stutter (the checker: `explore/search_setup.rs`, `finish`). -/
def fairLoop (g : Graph) (units : List Label) (okState : Nat → Bool)
    (okEdge : Nat → Nat → Bool) (need : Option (Nat → Nat → Bool)) (starts : List Nat) : Bool :=
  let okState := fun i => okState i && !g.stopped.contains i
  let n := g.states.size
  let real := g.edges.toList.filter (fun e => okState e.1 && okState e.2.1)
  let (pf, _) := adjacency n (real.map (fun e => (e.1, e.2.1)))
  let live := reachSet n pf (starts.filter okState)
  let stutter := (List.range n).filter (fun i => okState i && okEdge i i)
  let allowedReal := real.filter (fun e => okEdge e.1 e.2.1)
  let allowed := allowedReal.map (fun e => (e.1, e.2.1)) ++ stutter.map (fun i => (i, i))
  let (fwd, bwd) := adjacency n allowed
  (sccs n live fwd bwd).any (fun comp =>
    let inside := allowed.filter (fun e => comp.contains e.1 && comp.contains e.2)
    let insideReal := allowedReal.filter (fun e => comp.contains e.1 && comp.contains e.2.1)
    !inside.isEmpty &&
    (match need with
      | none => true
      | some f => inside.any (fun e => f e.1 e.2)) &&
    units.all (fun u =>
      comp.any (fun i => !enabledAt g u i) ||
      insideReal.any (fun e => e.1 != e.2.1 && e.2.2.contains u)))

end Talia.Ref
