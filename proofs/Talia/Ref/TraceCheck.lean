import Talia.Ref.Inst

/-!
# The reference: the check of a given counterexample trace

The checker
reports a trace of a safety job: a counterexample of a state invariant, of a step invariant or
of an `assert`, a witness of a `reach`, or a deadlock. This file checks such a trace with the
definitions of the reference and with no search: the first state is the initial state
(`initState`), each next state is a step of the model from the state before it (`succOf`, the
successor function that `explore` expands), no state before the last one is stopped by an
action constraint, and the end of the trace shows the property with the reading that `verdictOf`
uses for that kind of job (`declared` or `reading`, read `.framed`).

LIMITS. The theorems `checkTraceIn_sound` (some node breaks the property) and `checkTraceIn_path`
(the accepted states are a path of `nodeSys` from the initial state whose end shows the property)
say what an accepted trace proves, in the system of nodes that `explore` builds (`nodeSys`). It does not say that `explore`, under its budget, finds
the node: no theorem here joins `nodeSys` to the graph of `checkModel`. The reader of the trace
(`TraceRead.lean`) and the reader of the `.tal` text (`Read.lean`) are programs, not proved. A
temporal trace (a lasso) is not checked here.
-/

namespace Talia.Ref

/-! ## The system of the reference -/

/-- THE SYSTEM OF NODES of a world and its `step` block, as `explore` builds it: the initial
node is the initial state, not stopped; a node that is not stopped has one step for each step
of `succOf` from its state, to the node of the next state with the flag `stop` of that step; a
stopped node has no step. -/
def nodeSys (w : World) (stmts : List Stmt) : Sys Node where
  init n := ∃ s0, initState w = .ok s0 ∧ n = (s0, false)
  step n n' := n.2 = false ∧ ∃ r, succOf w stmts n.1 = .ok r ∧ ∃ o, o ∈ r.outs ∧ n' = (o.next, o.stop)

/-- What the end of a trace shows. `state`: the last state breaks a state invariant. `step`:
the last step breaks a step invariant. `reach`: the last state has the body of a `reach`.
`deadlock`: the last state has no step. `assert`: a path of the `step` block from the last
state, or from the state before it, reaches the assert with the full name and a false
condition. -/
inductive TraceEnd where
  | state
  | step
  | reach
  | deadlock
  | assert (name : String)
  deriving Repr, BEq, Inhabited

/-- THE FACT THAT A TRACE PROVES, for each kind of end: a reachable node of the system of the
reference shows it. For `step`, a reachable step that changes the state. -/
def Broken (w : World) (stmts : List Stmt) : TraceEnd → RF → Prop
  | .state, rf => ∃ n, (nodeSys w stmts).Reach n ∧ rf.rd .framed n.1 n.1 = .ok false
  | .reach, rf => ∃ n, (nodeSys w stmts).Reach n ∧ rf.rd .framed n.1 n.1 = .ok true
  | .step, rf => ∃ n n', (nodeSys w stmts).Reach n ∧ (nodeSys w stmts).step n n' ∧
      n.1 ≠ n'.1 ∧ rf.rd .framed n.1 n'.1 = .ok false
  | .deadlock, _ => ∃ n, (nodeSys w stmts).Reach n ∧ n.2 = false ∧
      ∃ r, succOf w stmts n.1 = .ok r ∧ r.outs = []
  | .assert nm, _ => ∃ n, (nodeSys w stmts).Reach n ∧ n.2 = false ∧
      ∃ r, succOf w stmts n.1 = .ok r ∧ (nm, false) ∈ r.events

/-! ## The checker -/

/-- ONE STEP of a trace: from the node `n` to the state `t`. The node must not be stopped, and
one step of `succOf` from its state must give `t`. A step that is not stopped is taken first;
then a stopped one. `i` is the place of `t` in the trace, for the text. -/
def stepNode (w : World) (stmts : List Stmt) (i : Nat) (n : Node) (t : St) : Res Node :=
  if n.2 then
    .error s!"rejected: step {i} leaves state {i - 1}, which a failed action constraint stops"
  else
    match succOf w stmts n.1 with
    | .error e => .error e
    | .ok r =>
      if r.outs.any (fun o => o.next == t && !o.stop) then .ok (t, false)
      else if r.outs.any (fun o => o.next == t && o.stop) then .ok (t, true)
      else .error s!"rejected: step {i} is not a step of the model from state {i - 1}"

/-- THE STEPS of a trace after its first state: the node before the last one (none for a trace
of one state) and the last node. -/
def walk (w : World) (stmts : List Stmt) : Nat → Option Node → Node → List St →
    Res (Option Node × Node)
  | _, p, n, [] => .ok (p, n)
  | i, _, n, t :: rest =>
    match stepNode w stmts i n t with
    | .error e => .error e
    | .ok n' => walk w stmts (i + 1) (some n) n' rest

/-- THE PATH of a trace: state 0 is the initial state, then `walk`. -/
def runTrace (w : World) (stmts : List Stmt) : List St → Res (Option Node × Node)
  | [] => .error "rejected: the trace has no state"
  | s :: rest =>
    match initState w with
    | .error e => .error e
    | .ok s0 =>
      if s == s0 then walk w stmts 1 none (s0, false) rest
      else .error "rejected: state 0 is not the initial state of the model"

/-- A path of the `step` block from the node `n` reaches the assert `nm` with a false
condition. A stopped node has no path. -/
def assertAt (w : World) (stmts : List Stmt) (nm : String) (n : Node) : Res Bool :=
  if n.2 then .ok false
  else
    match succOf w stmts n.1 with
    | .error e => .error e
    | .ok r => .ok (r.events.any (fun ev => ev.1 == nm && !ev.2))

/-- THE END OF A TRACE shows the property. `prev` is the node before the last one. -/
def endOk (w : World) (stmts : List Stmt) (e : TraceEnd) (rf : RF) (prev : Option Node)
    (last : Node) : Res Unit :=
  match e with
  | .state =>
    match rf.rd .framed last.1 last.1 with
    | .error x => .error x
    | .ok b => if b then .error "rejected: the last state does not break the property" else .ok ()
  | .reach =>
    match rf.rd .framed last.1 last.1 with
    | .error x => .error x
    | .ok b => if b then .ok () else .error "rejected: the last state does not reach the property"
  | .step =>
    match prev with
    | none => .error "rejected: the trace has no step, so no step breaks the property"
    | some p =>
      if p.1 == last.1 then .error "rejected: the last step changes no state"
      else
        match rf.rd .framed p.1 last.1 with
        | .error x => .error x
        | .ok b =>
          if b then .error "rejected: the last step does not break the property" else .ok ()
  | .deadlock =>
    if last.2 then .error "rejected: an action constraint stops the last state, so it is no deadlock"
    else
      match succOf w stmts last.1 with
      | .error x => .error x
      | .ok r => if r.outs.isEmpty then .ok () else .error "rejected: the last state has a step"
  | .assert nm =>
    match assertAt w stmts nm last with
    | .error x => .error x
    | .ok true => .ok ()
    | .ok false =>
      match prev with
      | none => .error "rejected: no path from the last state fails the assert"
      | some p =>
        match assertAt w stmts nm p with
        | .error x => .error x
        | .ok true => .ok ()
        | .ok false => .error "rejected: no path from the last two states fails the assert"

/-- THE CHECK OF A TRACE in a world, for a kind of end and a reading. -/
def checkTraceIn (w : World) (stmts : List Stmt) (e : TraceEnd) (rf : RF) (states : List St) :
    Res Unit :=
  match runTrace w stmts states with
  | .error x => .error x
  | .ok (p, n) => endOk w stmts e rf p n

/-! ## The soundness of the checker -/

/-- The nodes of a path so far: the last node is reachable, and the node before it, if any, is
reachable and has a step to it. -/
def PathOk (M : Sys Node) (p : Option Node) (n : Node) : Prop :=
  M.Reach n ∧ ∀ q, p = some q → M.Reach q ∧ M.step q n

/-- An accepted step of a trace is a step of the system. -/
theorem stepNode_step {w : World} {stmts : List Stmt} {i : Nat} {n n' : Node} {t : St}
    (h : stepNode w stmts i n t = .ok n') : (nodeSys w stmts).step n n' := by
  unfold stepNode at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i r hs
      refine ⟨by simpa using hn, r, hs, ?_⟩
      split at h
      · rename_i ha
        cases h
        obtain ⟨o, ho, hb⟩ := List.any_eq_true.mp ha
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
        exact ⟨o, ho, by rw [hb.1, hb.2]⟩
      · split at h
        · rename_i ha
          cases h
          obtain ⟨o, ho, hb⟩ := List.any_eq_true.mp ha
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact ⟨o, ho, by rw [hb.1, hb.2]⟩
        · cases h

/-- The steps of an accepted trace keep the path facts. -/
theorem walk_ok {w : World} {stmts : List Stmt} :
    ∀ (l : List St) (i : Nat) (p : Option Node) (n : Node) (p' : Option Node) (n' : Node),
      PathOk (nodeSys w stmts) p n → walk w stmts i p n l = .ok (p', n') →
      PathOk (nodeSys w stmts) p' n'
  | [], _, _, _, _, _, hg, h => by
    simp only [walk] at h
    cases h
    exact hg
  | t :: rest, i, p, n, p', n', hg, h => by
    simp only [walk] at h
    split at h
    · cases h
    · rename_i n'' hs
      have hst := stepNode_step hs
      refine walk_ok rest (i + 1) (some n) n'' p' n' ⟨hg.1.step hst, ?_⟩ h
      intro q hq
      cases hq
      exact ⟨hg.1, hst⟩

/-- An accepted path starts at the initial state and keeps the path facts. -/
theorem runTrace_ok {w : World} {stmts : List Stmt} {l : List St} {p : Option Node} {n : Node}
    (h : runTrace w stmts l = .ok (p, n)) : PathOk (nodeSys w stmts) p n := by
  cases l with
  | nil => cases h
  | cons s rest =>
    simp only [runTrace] at h
    split at h
    · cases h
    · rename_i s0 hs0
      split at h
      · refine walk_ok rest 1 none (s0, false) p n ⟨Sys.Reach.init ⟨s0, hs0, rfl⟩, ?_⟩ h
        intro q hq
        cases hq
      · cases h

/-- A path from a node that fails the assert is a fact of `Broken`. -/
theorem assertAt_ok {w : World} {stmts : List Stmt} {nm : String} {n : Node}
    (hr : (nodeSys w stmts).Reach n) (h : assertAt w stmts nm n = .ok true) :
    Broken w stmts (.assert nm) (.refuse "") := by
  unfold assertAt at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i r hs
      injection h with ha
      obtain ⟨ev, hev, hb⟩ := List.any_eq_true.mp ha
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
      refine ⟨n, hr, by simpa using hn, r, hs, ?_⟩
      have hev' : ev = (nm, false) := by
        cases ev
        simp only at hb
        rw [hb.1, hb.2]
      rw [← hev']
      exact hev

/-- The assert fact does not read the reading. -/
theorem broken_assert_rf {w : World} {stmts : List Stmt} {nm : String} {rf rf' : RF}
    (h : Broken w stmts (.assert nm) rf) : Broken w stmts (.assert nm) rf' := h

/-- THE SOUNDNESS OF THE CHECK OF A TRACE: when the reference accepts a trace for a kind of end
and a reading, the system of nodes of the reference has the fact of that kind: a reachable
node breaks the state invariant, has the body of the `reach`, has no step, or has a path that
fails the assert; or a reachable step that changes the state breaks the step invariant. The
fact is on the readings of the property (`RF.rd .framed`), as `verdictOf` reads them. -/
theorem checkTraceIn_sound {w : World} {stmts : List Stmt} {e : TraceEnd} {rf : RF}
    {states : List St} (h : checkTraceIn w stmts e rf states = .ok ()) : Broken w stmts e rf := by
  unfold checkTraceIn at h
  split at h
  · cases h
  · rename_i p n hrun
    have hg := runTrace_ok hrun
    cases e with
    | state =>
      simp only [endOk] at h
      split at h
      · cases h
      · rename_i b hb
        split at h
        · cases h
        · rename_i hf
          simp only [Bool.not_eq_true] at hf
          exact ⟨n, hg.1, by rw [hb, hf]⟩
    | reach =>
      simp only [endOk] at h
      split at h
      · cases h
      · rename_i b hb
        split at h
        · rename_i ht
          exact ⟨n, hg.1, by rw [hb, ht]⟩
        · cases h
    | step =>
      cases p with
      | none => simp only [endOk] at h; cases h
      | some q =>
        simp only [endOk] at h
        split at h
        · cases h
        · rename_i hne
          split at h
          · cases h
          · rename_i b hb
            split at h
            · cases h
            · rename_i hf
              simp only [Bool.not_eq_true] at hf
              obtain ⟨hq, hqs⟩ := hg.2 q rfl
              refine ⟨q, n, hq, hqs, ?_, by rw [hb, hf]⟩
              intro heq
              exact hne (by simp [heq])
    | deadlock =>
      simp only [endOk] at h
      split at h
      · cases h
      · rename_i hn
        split at h
        · cases h
        · rename_i r hs
          split at h
          · rename_i he
            exact ⟨n, hg.1, by simpa using hn, r, hs, List.isEmpty_iff.mp he⟩
          · cases h
    | assert nm =>
      simp only [endOk] at h
      split at h
      · cases h
      · rename_i ha
        exact broken_assert_rf (assertAt_ok hg.1 ha)
      · cases p with
        | none => cases h
        | some q =>
          simp only at h
          split at h
          · cases h
          · rename_i ha
            exact broken_assert_rf (assertAt_ok (hg.2 q rfl).1 ha)
          · cases h

/-! ## A job of a report -/

/-- A state of a trace as the reader gives it: for each value, the name of the state in the
report (`cs.n`), the keys of the map levels (`[1]`), and the integer. -/
abbrev Named := List ((String × List Int) × Int)

/-- The name of a place of the layout in the report of the checker: the names of the path and
of the state with dots, and the index of each indexed step of the path as a map key. The state
`n` of `cs[1]` is the value at key `1` of the state `cs.n`. -/
def slotKey (slot : IPath × String) : String × List Int :=
  (".".intercalate (slot.1.map (·.1) ++ [slot.2]), slot.1.filterMap (·.2))

/-- One state of a trace in the layout of the reference. Each place must have one value, and
the trace has no other value. -/
def toState (lay : Layout) (named : Named) : Res St :=
  match lay.mapM (fun slot =>
      match named.lookup (slotKey slot) with
      | some v => Except.ok v
      | none => Except.error s!"unchecked: the trace has no value for {fullName slot.1 slot.2}") with
  | .error e => .error e
  | .ok vs =>
    if named.length == lay.length then .ok vs.toArray
    else .error "unchecked: the trace has a value that is no state of the reference"

/-- The states of a trace in the layout of the reference. -/
def toStates (lay : Layout) (trace : List Named) : Res (List St) :=
  trace.mapM (toState lay)

/-- The property with the name of a job, in the first context that has it. -/
def findProp (job : String) : List Ctx → Option (Ctx × Property)
  | [] => none
  | c :: cs =>
    match (c.files.flatMap (·.props)).find? (fun pr => fullName c.path pr.name == job) with
    | some pr => some (c, pr)
    | none => findProp job cs

/-- The full name of an assert of an action of a copy with no `maps` (`assertLines`), with
the name of a job. -/
def findAssert (job : String) (cs : List Ctx) : Option String :=
  (cs.filter (fun c => c.maps.isNone)).findSome? (fun c =>
    (c.files.flatMap (fun f => f.actions.flatMap (fun a => assertNames deepFuel a.body))).findSome?
      (fun nm => if fullName c.path nm == job then some (fullName c.path nm) else none))

def findMappedAssert (job : String) (cs : List Ctx) : Option String :=
  (cs.filter (fun c => c.maps.isSome)).findSome? (fun c =>
    (c.files.flatMap (fun f => f.actions.flatMap (fun a => assertNames deepFuel a.body))).findSome?
      (fun nm => if fullName c.path nm == job then some (fullName c.path nm) else none))

/-- THE END AND THE READING OF A JOB, with the readings of `propVerdictR`: a state invariant
or a step invariant is read as its declaration (`declared`), a `reach` as its body
(`reading`). A job with the result Deadlock has the end `deadlock`, whatever its property. The
job name is the full name, with the index of a copy (`cs[1].small`). A name that the reference
does not have, or a result that does not fit the kind of the property, is a rejection (the trace
claims what the model does not have); a kind that the reference does not read (a temporal job, a
form that it refuses) is a refusal. -/
def traceTarget (w : World) (actual job : String) : Res (TraceEnd × RF) :=
  if actual == "Deadlock" then .ok (.deadlock, .refuse "a deadlock reads no property")
  else
    match allCtxs w 64 (entryCtx w.proj) with
    | .error e => .error e
    | .ok cs =>
      match findProp job cs with
      | some (c, pr) =>
        match signRefusal w.proj c.files pr with
        | some r => .error s!"refused: {r}"
        | none =>
          match pr.kind with
          | .invariant =>
            if actual == "Counterexample" then
              .ok (if isStep w.proj c.files pr.body then .step else .state, declared w deepFuel c pr)
            else .error s!"rejected: the job {job} is an invariant, and the trace claims {actual}"
          | .reach =>
            if isStep w.proj c.files pr.body then .error "refused: a reach that reads a step"
            else if actual == "Witness" then .ok (.reach, reading w deepFuel c [] pr.body)
            else .error s!"rejected: the job {job} is a reach, and the trace claims {actual}"
          | .temporal _ => .error "refused: a temporal job (the check reads safety traces)"
          | .refused r => .error s!"refused: {r}"
      | none =>
        match findAssert job cs with
        | some full =>
          if actual == "Counterexample" then .ok (.assert full, .refuse "an assert reads no property")
          else .error s!"rejected: the job {job} is an assert, and the trace claims {actual}"
        | none =>
          if (findMappedAssert job cs).isSome then
            if actual == "Counterexample" then
              .error "refused: an assert of an instance with maps is not in the reference"
            else .error s!"rejected: the job {job} is an assert, and the trace claims {actual}"
          else if job == "<structural>" then
            .error "refused: a trace of the job types and ranges is not in this check"
          else .error s!"rejected: the reference has no property and no assert named {job}"

/-- An assert trace ends with the step that fails the assert. That step does not end, so its
state is no state of the model (the checker shows it with no change): it is left out. -/
def statesFor (e : TraceEnd) (trace : List Named) : List Named :=
  match e with
  | .assert _ => trace.dropLast
  | _ => trace

/-- The spec allows a deadlock. -/
def allowsDeadlock (p : Project) : Bool := (closure p p.entry).any (·.allowDeadlock)

/-- The end is a deadlock, and the spec allows one: then the trace shows no finding. -/
def deadlockAllowed (p : Project) : TraceEnd → Bool
  | .deadlock => allowsDeadlock p
  | _ => false

/-- THE CHECK OF THE TRACE OF ONE JOB of a report: the project as `checkModel` reads it (the
refusals of the whole project, the layout, the `step` block), the end and the reading of the
job (`traceTarget`), then `checkTraceIn`. A deadlock is no finding when the spec allows it. -/
def checkJobTrace (p : Project) (actual job : String) (trace : List Named) : Res Unit :=
  match projectRefusals p with
  | r :: _ => .error s!"refused: {r}"
  | [] =>
    match layoutOf p with
    | .error e => .error e
    | .ok lay =>
      match stepBlock p with
      | .error e => .error e
      | .ok stmts =>
        match traceTarget { proj := p, lay := lay } actual job with
        | .error e => .error e
        | .ok (e, rf) =>
          if deadlockAllowed p e then
            .error "rejected: the spec allows a deadlock"
          else
            match toStates lay (statesFor e trace) with
            | .error x => .error x
            | .ok states => checkTraceIn { proj := p, lay := lay } stmts e rf states

/-- THE SOUNDNESS OF THE CHECK OF A JOB: when the reference accepts the trace of a job, the
project has the layout and the `step` block that `checkModel` reads, `traceTarget` gives the end
and the reading of the job, a deadlock is not allowed by the spec, and the system of nodes of
the reference has the fact (`Broken`). -/
theorem checkJobTrace_sound {p : Project} {actual job : String} {trace : List Named}
    (h : checkJobTrace p actual job trace = .ok ()) :
    ∃ lay stmts e rf, layoutOf p = .ok lay ∧ stepBlock p = .ok stmts ∧
      traceTarget { proj := p, lay := lay } actual job = .ok (e, rf) ∧
      (e = .deadlock → allowsDeadlock p = false) ∧
      Broken { proj := p, lay := lay } stmts e rf := by
  unfold checkJobTrace at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i lay hlay
      split at h
      · cases h
      · rename_i stmts hst
        split at h
        · cases h
        · rename_i e rf ht
          by_cases hd : deadlockAllowed p e = true
          · rw [if_pos hd] at h
            cases h
          · rw [if_neg hd] at h
            split at h
            · cases h
            · refine ⟨lay, stmts, e, rf, hlay, hst, ht, ?_, checkTraceIn_sound h⟩
              intro he
              subst he
              simpa [deadlockAllowed] using hd

/-! ## The path of an accepted trace -/

/-- A CHAIN of nodes: each node after the first is a step of the system from the node before
it. -/
def Chain (M : Sys Node) : List Node → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => M.step a b ∧ Chain M (b :: rest)

/-- The last node of a path, and the node before it (none for a path of one node), from the node
before the first one, the first node and the nodes after it. -/
def lastTwo : Option Node → Node → List Node → Option Node × Node
  | p, n, [] => (p, n)
  | _, n, m :: rest => lastTwo (some n) m rest

/-- WHAT THE END OF A TRACE SHOWS, on its last node and the node before it: the last state breaks
the state invariant or has the body of the `reach`; the last step changes the state and breaks the
step invariant; the last node is not stopped and has no step; a path of the `step` block from the
last node, or from the node before it, fails the assert. -/
def EndFact (w : World) (stmts : List Stmt) : TraceEnd → RF → Option Node × Node → Prop
  | .state, rf, (_, last) => rf.rd .framed last.1 last.1 = .ok false
  | .reach, rf, (_, last) => rf.rd .framed last.1 last.1 = .ok true
  | .step, rf, (prev, last) =>
    ∃ q, prev = some q ∧ q.1 ≠ last.1 ∧ rf.rd .framed q.1 last.1 = .ok false
  | .deadlock, _, (_, last) => last.2 = false ∧ ∃ r, succOf w stmts last.1 = .ok r ∧ r.outs = []
  | .assert nm, _, (prev, last) =>
    (last.2 = false ∧ ∃ r, succOf w stmts last.1 = .ok r ∧ (nm, false) ∈ r.events) ∨
    (∃ q, prev = some q ∧ q.2 = false ∧ ∃ r, succOf w stmts q.1 = .ok r ∧ (nm, false) ∈ r.events)

/-- An accepted step gives the node of the state of the trace. -/
theorem stepNode_fst {w : World} {stmts : List Stmt} {i : Nat} {n n' : Node} {t : St}
    (h : stepNode w stmts i n t = .ok n') : n'.1 = t := by
  unfold stepNode at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · split at h
        · cases h
          rfl
        · cases h

/-- THE NODES OF AN ACCEPTED WALK: one node for each state of the trace, each a step of the
system from the node before it, and the walk ends at the last two of them. -/
theorem walk_path {w : World} {stmts : List Stmt} :
    ∀ (l : List St) (i : Nat) (p : Option Node) (n : Node) (r : Option Node × Node),
      walk w stmts i p n l = .ok r →
      ∃ ns : List Node, ns.map (·.1) = l ∧ Chain (nodeSys w stmts) (n :: ns) ∧ lastTwo p n ns = r
  | [], _, p, n, r, h => by
    simp only [walk] at h
    cases h
    exact ⟨[], rfl, trivial, rfl⟩
  | t :: rest, i, p, n, r, h => by
    simp only [walk] at h
    split at h
    · cases h
    · rename_i n' hs
      obtain ⟨ns, h1, h2, h3⟩ := walk_path rest (i + 1) (some n) n' r h
      refine ⟨n' :: ns, ?_, ?_, ?_⟩
      · simp [h1, stepNode_fst hs]
      · simp only [Chain]
        exact ⟨stepNode_step hs, h2⟩
      · simp only [lastTwo]
        exact h3

/-- THE PATH OF AN ACCEPTED LIST OF STATES: the first is the initial state, and the others are
the nodes of a chain from it. -/
theorem runTrace_path {w : World} {stmts : List Stmt} {l : List St} {r : Option Node × Node}
    (h : runTrace w stmts l = .ok r) :
    ∃ s0 ns, initState w = .ok s0 ∧ l = s0 :: ns.map (·.1) ∧
      Chain (nodeSys w stmts) ((s0, false) :: ns) ∧ lastTwo none (s0, false) ns = r := by
  cases l with
  | nil => cases h
  | cons s rest =>
    simp only [runTrace] at h
    split at h
    · cases h
    · rename_i s0 hs0
      split at h
      · rename_i hss
        obtain ⟨ns, h1, h2, h3⟩ := walk_path rest 1 none (s0, false) r h
        have hs : s = s0 := by simpa using hss
        exact ⟨s0, ns, hs0, by rw [hs, h1], h2, h3⟩
      · cases h

/-- An assert that a path from a node fails, as a fact. -/
theorem assertAt_fact {w : World} {stmts : List Stmt} {nm : String} {n : Node}
    (h : assertAt w stmts nm n = .ok true) :
    n.2 = false ∧ ∃ r, succOf w stmts n.1 = .ok r ∧ (nm, false) ∈ r.events := by
  unfold assertAt at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i r hs
      injection h with ha
      obtain ⟨ev, hev, hb⟩ := List.any_eq_true.mp ha
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
      refine ⟨by simpa using hn, r, hs, ?_⟩
      have hev' : ev = (nm, false) := by
        cases ev
        simp only at hb
        rw [hb.1, hb.2]
      rw [← hev']
      exact hev

/-- An accepted end is the fact of its kind. -/
theorem endOk_fact {w : World} {stmts : List Stmt} {e : TraceEnd} {rf : RF} {prev : Option Node}
    {last : Node} (h : endOk w stmts e rf prev last = .ok ()) :
    EndFact w stmts e rf (prev, last) := by
  cases e with
  | state =>
    simp only [endOk] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i hf
        simp only [Bool.not_eq_true] at hf
        simp only [EndFact]
        rw [hb, hf]
  | reach =>
    simp only [endOk] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · rename_i ht
        simp only [EndFact]
        rw [hb, ht]
      · cases h
  | step =>
    cases prev with
    | none => simp only [endOk] at h; cases h
    | some q =>
      simp only [endOk] at h
      split at h
      · cases h
      · rename_i hne
        split at h
        · cases h
        · rename_i b hb
          split at h
          · cases h
          · rename_i hf
            simp only [Bool.not_eq_true] at hf
            refine ⟨q, rfl, fun heq => hne (by simp [heq]), by rw [hb, hf]⟩
  | deadlock =>
    simp only [endOk] at h
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · rename_i r hs
        split at h
        · rename_i he
          exact ⟨by simpa using hn, r, hs, List.isEmpty_iff.mp he⟩
        · cases h
  | assert nm =>
    simp only [endOk] at h
    split at h
    · cases h
    · rename_i ha
      exact Or.inl (assertAt_fact ha)
    · cases prev with
      | none => cases h
      | some q =>
        simp only at h
        split at h
        · cases h
        · rename_i ha
          obtain ⟨h1, h2⟩ := assertAt_fact ha
          exact Or.inr ⟨q, rfl, h1, h2⟩
        · cases h

/-- THE PATH OF AN ACCEPTED TRACE: when the check accepts a list of states, the first is the
initial state of the reference, each next state is a step of the `step` block from the state before
it (a step of `succOf`, the successor function that `explore` expands; the names of the actions are
not compared), no node before the last is stopped by a failed action constraint (`nodeSys`), and
the end of the trace shows the property (`EndFact`). A check that skipped a state, or that took each
state as a step of the initial state, makes this statement false. -/
theorem checkTraceIn_path {w : World} {stmts : List Stmt} {e : TraceEnd} {rf : RF}
    {states : List St} (h : checkTraceIn w stmts e rf states = .ok ()) :
    ∃ s0 ns, initState w = .ok s0 ∧ states = s0 :: ns.map (·.1) ∧
      Chain (nodeSys w stmts) ((s0, false) :: ns) ∧
      EndFact w stmts e rf (lastTwo none (s0, false) ns) := by
  unfold checkTraceIn at h
  split at h
  · cases h
  · rename_i p n hrun
    obtain ⟨s0, ns, h0, hl, hc, ht⟩ := runTrace_path hrun
    exact ⟨s0, ns, h0, hl, hc, by rw [ht]; exact endOk_fact h⟩

/-- THE PATH OF AN ACCEPTED TRACE OF A JOB: the project has no refusal, the trace of the report
decodes to the list of states `sts` (`toStates`, `statesFor`), and `sts` is a path of the reference
from its initial state whose end shows the property of the job (`checkTraceIn_path`). -/
theorem checkJobTrace_path {p : Project} {actual job : String} {trace : List Named}
    (h : checkJobTrace p actual job trace = .ok ()) :
    projectRefusals p = [] ∧
    ∃ lay stmts e rf sts, layoutOf p = .ok lay ∧ stepBlock p = .ok stmts ∧
      traceTarget { proj := p, lay := lay } actual job = .ok (e, rf) ∧
      (e = .deadlock → allowsDeadlock p = false) ∧
      toStates lay (statesFor e trace) = .ok sts ∧
      ∃ s0 ns, initState { proj := p, lay := lay } = .ok s0 ∧ sts = s0 :: ns.map (·.1) ∧
        Chain (nodeSys { proj := p, lay := lay } stmts) ((s0, false) :: ns) ∧
        EndFact { proj := p, lay := lay } stmts e rf (lastTwo none (s0, false) ns) := by
  unfold checkJobTrace at h
  split at h
  · cases h
  · rename_i hr
    split at h
    · cases h
    · rename_i lay hlay
      split at h
      · cases h
      · rename_i stmts hst
        split at h
        · cases h
        · rename_i e rf ht
          by_cases hd : deadlockAllowed p e = true
          · rw [if_pos hd] at h
            cases h
          · rw [if_neg hd] at h
            split at h
            · cases h
            · rename_i sts hsts
              refine ⟨hr, lay, stmts, e, rf, sts, hlay, hst, ht, ?_, hsts, checkTraceIn_path h⟩
              intro he
              subst he
              simpa [deadlockAllowed] using hd

end Talia.Ref
