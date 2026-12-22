import Talia.Ref.TemporalBad
import Talia.Ref.OnCheck
import Talia.Ref.Walk

/-!
# The six faulty walks of stage S2 against the VERDICT of `check`, by the kernel

`TemporalBad.lean` refutes each faulty walk on the readings of a property on one lasso, with
the world and the contexts given as values. Here each refutation is on the result of the
reference itself: `check` of the project of the fault model, `check` of the flat project of the
faulty walk, and `check` of the flat project of the walk of the checker. The kernel
evaluates the three (`closure` and the search for a fair lasso are structural recursions).
So no step is left to a run: that the lasso is a fair behaviour of the model, and that the
verdict follows, is part of what the kernel computes.
-/

set_option maxRecDepth 100000

namespace Talia.Ref

/-- The word of the verdict of a job of the flat project of a rewrite; `none` when the
rewrite refuses the project. -/
def flatWord (r : Except Refusal Project) (x : String) : Option String :=
  match r with
  | .ok q => jobWord (check q 100) x
  | .error _ => none

/-- FAULT 1 ON `check`: `a.l1`, `a.l5` and `a.l6` are Counterexample in the
reference and in the flat project of the walk of the checker; the walk with no rule for a
binder of a step value gives Holds, each. -/
theorem fault1_check :
    [jobWord (check (projAB cell1) 100) "a.l1", jobWord (check (projAB cell1) 100) "a.l5",
     jobWord (check (projAB cell1) 100) "a.l6"] =
      [some "Counterexample", some "Counterexample", some "Counterexample"] ∧
    [flatWord (flattenWith true bad1 (projAB cell1)) "a__l1", flatWord (flattenWith true bad1 (projAB cell1)) "a__l5",
     flatWord (flattenWith true bad1 (projAB cell1)) "a__l6"] = [some "Holds", some "Holds", some "Holds"] ∧
    [flatWord (flatten (projAB cell1)) "a__l1", flatWord (flatten (projAB cell1)) "a__l5",
     flatWord (flatten (projAB cell1)) "a__l6"] =
      [some "Counterexample", some "Counterexample", some "Counterexample"] := by
  decide +kernel

/-- FAULT 2 ON `check`: `a.idle` is Counterexample; the walk that gives a
temporal property of the instance no reading gives Holds. -/
theorem fault2_check :
    jobWord (check (projAB cell2) 100) "a.idle" = some "Counterexample" ∧
    flatWord (flattenWith true bad2 (projAB cell2)) "a__idle" = some "Holds" ∧
    flatWord (flatten (projAB cell2)) "a__idle" = some "Counterexample" := by
  decide +kernel

/-- FAULT 3 ON `check`: `a.k2` is Counterexample; the walk that reads a test of an
action over the whole model gives Holds. -/
theorem fault3_check :
    jobWord (check (projAB cell3) 100) "a.k2" = some "Counterexample" ∧
    flatWord (flattenWith true bad3 (projAB cell3)) "a__k2" = some "Holds" ∧
    flatWord (flatten (projAB cell3)) "a__k2" = some "Counterexample" := by
  decide +kernel

/-- FAULT 4 ON `check`: `a.s1` is Holds; the walk that frames a bound name as
a test of an action, with no binder pass, gives Counterexample; with one of the two fixes
the verdict is that of the reference. -/
theorem fault4_check :
    jobWord (check (projAB cell4) 100) "a.s1" = some "Holds" ∧
    flatWord (flattenWith true bad4 (projAB cell4)) "a__s1" = some "Counterexample" ∧
    flatWord (flatten (projAB cell4)) "a__s1" = some "Holds" ∧
    flatWord (flattenWith true { scope := false } (projAB cell4)) "a__s1" = some "Holds" ∧
    flatWord (flattenWith true { binders := false } (projAB cell4)) "a__s1" = some "Holds" := by
  decide +kernel

/-- FAULT 6 ON `check`: `b.k1` and `b.k2` are Holds (`b` moves at each step); the
walk with no binder pass, where a binder named like the state captures the frame, gives
Counterexample. -/
theorem fault6_check :
    [jobWord (check (projAB cell6) 100) "b.k1", jobWord (check (projAB cell6) 100) "b.k2"] =
      [some "Holds", some "Holds"] ∧
    [flatWord (flattenWith true bad6 (projAB cell6)) "b__k1", flatWord (flattenWith true bad6 (projAB cell6)) "b__k2"] =
      [some "Counterexample", some "Counterexample"] ∧
    [flatWord (flatten (projAB cell6)) "b__k1", flatWord (flatten (projAB cell6)) "b__k2"] =
      [some "Holds", some "Holds"] := by
  decide +kernel

/-- FAULT 9 ON `check`: `a.often` is Counterexample; the walk that leaves a
read by name under `eventually` framed gives the false Holds. -/
theorem fault9_check :
    jobWord (check (projAB cell2) 100) "a.often" = some "Counterexample" ∧
    flatWord (flattenWith true bad9 (projAB cell2)) "a__often" = some "Holds" ∧
    flatWord (flatten (projAB cell2)) "a__often" = some "Counterexample" := by
  decide +kernel

/-- THE WHOLE JOB LIST OF ONE MODEL, the two sides: the reference and the flat project of the
walk of the checker have the same count of states and the same verdict for each job, under
the flat names (`s2_own_d22`). -/
theorem d22_check :
    verdicts (check (projAB cell2) 100) =
      [("states", "2"), ("<structural>", "Holds"), ("a.up", "Holds"),
       ("a.often", "Counterexample"), ("a.idle", "Counterexample"), ("b.up", "Counterexample"),
       ("b.often", "Holds"), ("b.idle", "Counterexample")] ∧
    (match flatten (projAB cell2) with
     | .ok q => verdicts (check q 100)
     | .error _ => []) =
      [("states", "2"), ("<structural>", "Holds"), ("a__up", "Holds"),
       ("a__often", "Counterexample"), ("a__idle", "Counterexample"), ("b__up", "Counterexample"),
       ("b__often", "Holds"), ("b__idle", "Counterexample")] := by
  decide +kernel

/-! ## The check on the `let` chains (`Term.letHead`) is needed -/

/-- A job of a run has a refusal as its verdict. -/
def jobRefused (r : Res (Nat × List JobLine)) (x : String) : Bool :=
  match r with
  | .ok (_, js) =>
    (js.find? (·.job == x)).any (fun l =>
      match l.verdict with
      | .refused _ => true
      | _ => false)
  | .error _ => false

/-- `let x = 1 // n  let d = n' - n  d + x > 100`: the first value reads no step and has no
value in the state `n = 0`. -/
def hBody1 : Term :=
  .letE "x" (.bin .div (.int 1) nS) (.letE "d" (.bin .sub nP nS)
    (.bin .gt (.bin .add (.ref [] "d" false) (.ref [] "x" false)) (.int 100)))

/-- `let d = n' - n  let x = 1 // n  d + x > 100`: the same with the step value first. -/
def hBody2 : Term :=
  .letE "d" (.bin .sub nP nS) (.letE "x" (.bin .div (.int 1) nS)
    (.bin .gt (.bin .add (.ref [] "d" false) (.ref [] "x" false)) (.int 100)))

/-- The cell of the model of `Term.letHead`: `always { eventually { ... } }` of the two
bodies. -/
def cellH : File := cellOf false [aeP "h1" hBody1, aeP "h2" hBody2]

/-- THE TWO SIDES AGREE ON A `let` CHAIN BEFORE A STEP VALUE. The copy `a` never moves. `h1` binds a state value with
no value in the state `n = 0` (`1 // n`) before a step value. The walk makes the whole chain one
step formula (`letChain`), which is not read on a step that leaves `a` unchanged; the reference
reads the chain the same way since the repair (`letStep` in the case `let` of `reading`):
`a.h1` is Counterexample on the two sides. Before the repair the reference bound `x` outside
the frame and read `1 // n` on each step: `a.h1` was refused for the fault (the model of the
former `lethead_needed`). `h2` binds the step value first: Counterexample on the two sides.
`h1` fails the check `Term.letHead` (and `letHeadC` in the copy `a`) that `tw_reading` needed
before the repair; the lemma needs it no more. -/
theorem lethead_agree :
    jobWord (check (projAB cellH) 100) "a.h1" = some "Counterexample" ∧
    flatWord (flatten (projAB cellH)) "a__h1" = some "Counterexample" ∧
    jobWord (check (projAB cellH) 100) "a.h2" = some "Counterexample" ∧
    flatWord (flatten (projAB cellH)) "a__h2" = some "Counterexample" ∧
    hBody1.letHead = false ∧ hBody2.letHead = true ∧
    hBody1.letHeadC (.mk [("a", none)] [cellH] [] none [] none) [] = false ∧
    hBody2.letHeadC (.mk [("a", none)] [cellH] [] none [] none) [] = true := by
  decide +kernel

/-! ## A name at a place with no sign -/

/-- `n > 5 && (if up { true } else { false })`: the name of a step invariant in the condition
of an `if`, behind a state part that is false in each reachable state. -/
def nsBody : Term :=
  .bin .and (.bin .gt nS (.int 5)) (.ite (.ref [] "up" false) (.bool true) (.bool false))

/-- `n < 5 && (if up { true } else { false })`: the same with a state part that is true. -/
def nsBodyR : Term :=
  .bin .and (.bin .lt nS (.int 5)) (.ite (.ref [] "up" false) (.bool true) (.bool false))

/-- The cell of the model: `up { n' > n }` and `always { eventually { ... } }` of the two
bodies. -/
def cellNS : File := cellOf false [upP, aeP "h" nsBody, aeP "hr" nsBodyR]

/-- A job of the flat project of a rewrite is refused. -/
def flatRefused (r : Except Refusal Project) (x : String) : Bool :=
  match r with
  | .ok q => jobRefused (check q 100) x
  | .error _ => false

/-- THE TWO SIDES AGREE ON A NAME AT A PLACE WITH NO SIGN (the third fault of the reference,
repaired). The name of a step invariant in the condition of an `if` has no reading. The walk of the checker refuses the whole property (a
compile error of the checker). The reference refuses the whole property too, by its static
test (`signRefusal`), before a state is read: `h` (`n > 5 && ...`, where no reachable step
reads the `if`) and `hr` (`n < 5 && ...`) are refused in the reference and in the flat
project. Before the repair the reference gave `a.h` Counterexample: it refused only the
reading of the `if`, and `&&` reads its right side only when the left side is true. -/
theorem nosign_agree :
    jobRefused (check (projAB cellNS) 100) "a.h" = true ∧
    flatRefused (flatten (projAB cellNS)) "a__h" = true ∧
    jobRefused (check (projAB cellNS) 100) "a.hr" = true ∧
    flatRefused (flatten (projAB cellNS)) "a__hr" = true ∧
    jobWord (check (projAB cellNS) 100) "a.h" = some
      "refused(a step invariant cannot be read here (the condition of an if))" ∧
    jobWord (check (projAB cellNS) 100) "b.h" = some
      "refused(a step invariant cannot be read here (the condition of an if))" := by
  decide +kernel

/-! ## The name of a formula of the owner at a place with no sign -/

/-- `main.tal` of the model: `inst a = cell()`, `inst b = cell()`, `step { b.go }`,
`fair b.go`, `invariant q { a.up }`, and `always { eventually { ... } }` of `q`, of
`if q { True } else { False }` and of `q == True`. -/
def kMainF : File :=
  { name := "main"
    uses := [⟨"cell", .plain⟩]
    insts := [⟨"a", none, "cell", [], none⟩, ⟨"b", none, "cell", [], none⟩]
    step := some [.call [⟨"b", none⟩] "go" []]
    fairs := [⟨[⟨"b", none⟩], "go", none⟩]
    specs := 1
    props := [{ name := "q", kind := .invariant, body := kAUp },
              kAE "t" (.ref [] "q" false),
              kAE "tc" (.ite (.ref [] "q" false) (.bool true) (.bool false)),
              kAE "te" (.bin .eq (.ref [] "q" false) (.bool true))] }

/-- The project of the model, with the cell of `OnCheck.lean` (`invariant up { n' > n }`). -/
def kFormIf : Project := { files := [kMainF, kCell], entry := "main" }

/-- A property of the flat project of a rewrite, by its name. -/
def flatProp (r : Except Refusal Project) (x : String) : Option Property :=
  match r with
  | .ok q => (q.files.flatMap (·.props)).find? (·.name == x)
  | .error _ => none

/-- A property is a temporal property (the walk did not refuse it). -/
def isTemporal (p : Property) : Bool :=
  match p.kind with
  | .temporal _ => true
  | _ => false

/-- THE TWO SIDES AGREE ON THE NAME OF A FORMULA OF THE OWNER IN THE CONDITION OF AN `if` (the
fault of the checker `formif_checker` of the thirteenth part, repaired in the checker and
mirrored in the model of the walk). `q { a.up }` is a name for a formula over reads; `a`
never moves. `always { eventually { q } }` is "`a` changed, and `a.up`" infinitely often:
Counterexample in the reference and in the flat project. `if q { True } else { False }` has
no sign for the read: the reference refuses the property as a whole (`signRefusal`), and the
walk refuses it too, because `first_read` knows the names of the formulas of the owner
(`TW.reads`): the flat property is no temporal property, and the job is refused. Before the
repair the walk kept the name in the condition, framed, and the checker gave Holds. -/
theorem formif_agree :
    jobWord (check kFormIf 100) "t" = some "Counterexample" ∧
    flatWord (flatten kFormIf) "t" = some "Counterexample" ∧
    jobRefused (check kFormIf 100) "tc" = true ∧
    flatRefused (flatten kFormIf) "tc" = true ∧
    (flatProp (flatten kFormIf) "tc").map isTemporal = some false := by
  decide +kernel

/-- `main.tal` of the model for `==`, `!=`, `<=>`: the instances and the step of `kMainF`,
`invariant q { a.up }`, `invariant qb { b.up }`, and `always { eventually { ... } }` of
`q == True`, `q != False`, `q <=> True`, `a.up == True`, `qb == True`, `q == qb`, `q != qb`,
`qb != False`. -/
def kMainE : File :=
  { name := "main"
    uses := [⟨"cell", .plain⟩]
    insts := [⟨"a", none, "cell", [], none⟩, ⟨"b", none, "cell", [], none⟩]
    step := some [.call [⟨"b", none⟩] "go" []]
    fairs := [⟨[⟨"b", none⟩], "go", none⟩]
    specs := 1
    props := [{ name := "q", kind := .invariant, body := kAUp },
              { name := "qb", kind := .invariant, body := .ref [⟨"b", none⟩] "up" false },
              kAE "te" (.bin .eq (.ref [] "q" false) (.bool true)),
              kAE "tn" (.bin .ne (.ref [] "q" false) (.bool false)),
              kAE "ti" (.bin .iff (.ref [] "q" false) (.bool true)),
              kAE "ta" (.bin .eq kAUp (.bool true)),
              kAE "tb" (.bin .eq (.ref [] "qb" false) (.bool true)),
              kAE "tq" (.bin .eq (.ref [] "q" false) (.ref [] "qb" false)),
              kAE "tx" (.bin .ne (.ref [] "q" false) (.ref [] "qb" false)),
              kAE "tz" (.bin .ne (.ref [] "qb" false) (.bool false))] }

/-- The project of the model for `==`, `!=`, `<=>`. -/
def kFormEq : Project := { files := [kMainE, kCell], entry := "main" }

/-- THE TWO SIDES AGREE ON A NAME UNDER `==`, `!=`, `<=>` (the difference `formeq_differ` of
the eighth part, closed by the fourth repair of the reference). `q { a.up }` is a name for a
formula over reads; `a` never moves, `b` moves on each step (`n' = 1 - n`), so `b.up` is true
on each second step. The checker reads `A == B` as `(A && B) || (!A && !B)`, each side at each
sign. `always { eventually { q == True } }` is then "`a` changed, and `a.up`" infinitely
often, or "not (`a` unchanged, or `a.up`)": Counterexample in the reference and in the flat
project of the model of the checker, the verdict of `t` in `formif_agree`; so are `q != False`,
`q <=> True` and `a.up == True`. `qb == True` and `qb != False` hold on the two sides (`b`
changed and `b.up`, on each second step). `q == qb` is "both at the angle sign, or neither at
the framed sign", and `q != qb` is "`q` at the angle sign and not `qb` at the framed sign, or
not `q` at the framed sign and `qb` at the angle sign": each is a Counterexample on the two
sides, because `a` never changes (`q` at the angle sign is false and `q` at the framed sign is
true on each step). So `q == qb` and `q != qb` both fail: the two are no negations of each
other under `always { eventually { } }`, as the checker reads them. Before the repair the
reference refused each of the eight ("its sign is not known") where the checker gave these
verdicts. -/
theorem formeq_agree :
    jobWord (check kFormIf 100) "te" = some "Counterexample" ∧
    flatWord (flatten kFormIf) "te" = some "Counterexample" ∧
    (["te", "tn", "ti", "ta", "tb", "tq", "tx", "tz"].map (jobWord (check kFormEq 100))) =
      [some "Counterexample", some "Counterexample", some "Counterexample",
       some "Counterexample", some "Holds", some "Counterexample", some "Counterexample",
       some "Holds"] ∧
    (["te", "tn", "ti", "ta", "tb", "tq", "tx", "tz"].map (flatWord (flatten kFormEq))) =
      [some "Counterexample", some "Counterexample", some "Counterexample",
       some "Counterexample", some "Holds", some "Counterexample", some "Counterexample",
       some "Holds"] := by
  decide +kernel

/-! ## An invariant of the owner at a place with no sign -/

/-- An invariant with a name and a body. -/
def kInvN (name : String) (body : Term) : Property :=
  { name := name, kind := .invariant, body := body }

/-- `main.tal` of `kProjW` with four invariants of the owner: `!q` (a sign), `if q { False }
else { True }`, `let x = q  !x` and `!w` (no sign). -/
def kMainI : File :=
  { kMainW with
    props := kMainW.props ++
      [kInvN "s_neg" (.un .not (.ref [] "q" false)),
       kInvN "bad_if" (.ite (.ref [] "q" false) (.bool false) (.bool true)),
       kInvN "bad_let" (.letE "x" (.ref [] "q" false) (.un .not (.ref [] "x" false))),
       kInvN "bad_w" (.un .not (.ref [] "w" false))] }

/-- The project of the model. -/
def kOwnInv : Project := { files := [kMainI, kCell], entry := "main" }

/-- THE TWO SIDES AGREE ON AN INVARIANT OF THE OWNER. `a`
never moves. `!q` is "not (`a` changed, and `a.up`)": Holds in the reference and in the flat
project. The three forms with no sign are refused by the reference (the static test) and by
the walk of the checker, strict in an invariant since the repair (the flat property is no
invariant: refused). Before the repair the walk of an invariant was lenient: the flat
project decided the three. -/
theorem owner_inv_agree :
    (["s_neg", "bad_if", "bad_let", "bad_w", "w"].map (jobWord (check kOwnInv 100))) =
      [some "Holds",
       some "refused(a step invariant cannot be read here (the condition of an if))",
       some "refused(a step invariant cannot be read here (the value of a let))",
       some "refused(a step invariant cannot be read here (the name of a formula of the owner whose body has a let, or a name that a binder at the place binds))",
       some "Holds"] ∧
    flatWord (flatten kOwnInv) "s_neg" = some "Holds" ∧
    flatWord (flatten kOwnInv) "w" = some "Holds" ∧
    (["bad_if", "bad_let", "bad_w"].map (fun x =>
        (flatProp (flatten kOwnInv) x).map (fun pr => pr.kind == .invariant))) =
      [some false, some false, some false] := by
  decide +kernel

/-! ## A temporal property of the owner: the formula with a `let` (twenty-second part) -/

/-- `main.tal` of `kProjW` with `always { eventually { w } }` and `eventually { always { w } }`. -/
def kMainT : File :=
  { kMainW with
    props := kMainW.props ++
      [kAE "tw" (.ref [] "w" false),
       { name := "ew", kind := .temporal .eventuallyAlways, body := .ref [] "w" false }] }

/-- The project of the model. -/
def kOwnT : Project := { files := [kMainT, kCell], entry := "main" }

/-- THE TWO SIDES AGREE ON THE NAME OF A FORMULA WITH A `let` IN A TEMPORAL PROPERTY OF THE
OWNER. `w { let k = 1  a.up && k == 1 }`. Under `always { eventually { } }` the name stands at
an angle place: the walk of the checker refuses it ("a formula with a let cannot be read
here"), and the reference refuses it now (`formErr` in `signRefusal`, at the place of the
shape); before the twenty-second part the reference gave Counterexample. Under `eventually {
always { } }` the place is framed, the name stays, and the two sides give Holds (`a` never
moves). -/
theorem owner_temporal_let :
    (["tw", "ew"].map (jobWord (check kOwnT 100))) =
      [some "refused(a step invariant cannot be read here (the name of a formula of the owner whose body has a let, or a name that a binder at the place binds))",
       some "Holds"] ∧
    flatWord (flatten kOwnT) "ew" = some "Holds" ∧
    (flatProp (flatten kOwnT) "tw").map isTemporal = some false := by
  decide +kernel

/-! ## The action constraint -/

/-- `main.tal` of `kProjW` with `reach far { b.n == 1 }` and the action constraints `cs`. -/
def kMainAC (cs : List Term) : File :=
  { kMainW with
    props := kMainW.props ++
      [{ name := "far", kind := .reach, body := .bin .eq (.ref [⟨"b", none⟩] "n" false) (.int 1) }]
    constraints := cs }

/-- The project of the model with the action constraints `cs`. -/
def kAC (cs : List Term) : Project := { files := [kMainAC cs, kCell], entry := "main" }

/-- A module alone whose one action changes no state (`n' = n`), with the action constraints
`cs`. -/
def kStay (cs : List Term) : Project :=
  { files := [{ name := "main", states := [⟨"n", none, .int⟩], init := some [.next [("n", .int 0)]]
                actions := [⟨"stay", [], [.next [("n", .ref [] "n" false)]]⟩]
                step := some [.call [] "stay" []], specs := 1, constraints := cs
                props := [{ name := "zero", kind := .reach,
                            body := .bin .eq (.ref [] "n" false) (.int 0) }] }],
    entry := "main" }

/-- The count of states and the word of each job. -/
def kWords (r : Res (Nat × List JobLine)) : Option (Nat × List (String × String)) :=
  match r with
  | .ok (n, js) => some (n, js.map (fun j => (j.job, j.verdict.word)))
  | .error _ => none

/-- The refusal of the whole model. -/
def kErr (r : Res (Nat × List JobLine)) : Option String :=
  match r with
  | .ok _ => none
  | .error e => some e

/-- The rewrite refuses the project. -/
def flatNone (r : Except Refusal Project) : Bool :=
  match r with
  | .ok _ => false
  | .error _ => true

/-- The jobs of the model `kAC`. -/
def kJobs : List String := ["<structural>", "q", "r", "w", "far", "a.up", "b.up", "t", "tr", "ti"]

/-- THE ACTION CONSTRAINT ON `check`. `a` never moves and `b` moves
on each step. Each constraint with a sign that holds on each step (`!a.up`: "`a` unchanged, or
not `a.up`"; `a.up`, `q`, `a.up == False`, the arm `!q` of an `if` on a state) gives the model
with no constraint: 2 states and the same verdict of each job (`far` Witness, `b.up`
Counterexample). The model of the rewrite refuses an entry with a constraint (`plan`). -/
theorem action_constraint_check :
    (kWords (check (kAC [.un .not kAUp]) 100)).map (·.1) = some 2 ∧
    kJobs.map (jobWord (check (kAC [.un .not kAUp]) 100)) = kJobs.map (jobWord (check (kAC []) 100)) ∧
    kJobs.map (jobWord (check (kAC [kAUp, .ref [] "q" false, .bin .eq kAUp (.bool false),
        .ite (.bin .gt (.ref [⟨"b", none⟩] "n" false) (.int 9)) (.bool true)
          (.un .not (.ref [] "q" false))]) 100)) = kJobs.map (jobWord (check (kAC []) 100)) ∧
    (["far", "b.up"].map (jobWord (check (kAC [.un .not kAUp]) 100))) =
      [some "Witness", some "Counterexample"] ∧
    jobWord (check (kStay []) 100) "zero" = some "Witness" ∧
    flatNone (flatten (kAC [.un .not kAUp])) = true := by
  decide +kernel

/-- The stopped places of the graph of a model. -/
def kStopped (p : Project) : Option (List Nat) :=
  match checkModel p 100 with
  | .ok m => some m.g.stopped
  | .error _ => none

/-- A STEP THAT FAILS THE ACTION CONSTRAINT IS TAKEN, AND THE STATE THAT IT REACHES IS CHECKED AND
NOT EXPANDED (the checker: `explore/worker_successor.rs`, `expansion.rs`). In `kAC`, `b`
goes 0, 1, 0. `b.up` fails on the step from 1 to 0: the state (0, 0) reached by it is a stopped
node (a second node beside the start), not counted (2 states); the step invariant `b.up` reads
the step into it (Counterexample); `far` holds at (0, 1). The fair loop leaves the stopped node
out; `b.go` is enabled at (0, 1) by the step into it and is never taken there, so no behaviour
is fair, and `t` (`always { eventually { q } }`) holds (before the twenty-fourth part: the model
was refused). `!b.up` fails on the first step: only the start is expanded (1 state); `far` is
a Witness at the stopped state (0, 1), and `b.up` holds on the step into it. A step that fails
the constraint is no deadlock. -/
theorem action_constraint_stopped :
    (kWords (check (kAC [.ref [⟨"b", none⟩] "up" false]) 100)).map (·.1) = some 2 ∧
    (["<structural>", "far", "b.up", "t"].map (jobWord (check (kAC [.ref [⟨"b", none⟩] "up" false]) 100))) =
      [some "Holds", some "Witness", some "Counterexample", some "Holds"] ∧
    kStopped (kAC [.ref [⟨"b", none⟩] "up" false]) = some [2] ∧
    (kWords (check (kAC [.un .not (.ref [⟨"b", none⟩] "up" false)]) 100)).map (·.1) = some 1 ∧
    (["<structural>", "far", "b.up", "t"].map
        (jobWord (check (kAC [.un .not (.ref [⟨"b", none⟩] "up" false)]) 100))) =
      [some "Holds", some "Witness", some "Holds", some "Holds"] := by
  decide +kernel

/-- `main.tal` alone: `state x`, `init { x = 0 }`, `action inc { next { x' = x + 1 } }`, `step {
inc }`, `action constraint x' <= 2`, `invariant small { x < 3 }`, `reach three { x == 3 }`,
`temporal al { always { x < 3 } }`, `temporal ev { eventually { x == 3 } }`. -/
def kCount : Project :=
  { files := [{ name := "main", states := [⟨"x", none, .int⟩], init := some [.next [("x", .int 0)]]
                actions := [⟨"inc", [], [.next [("x", .bin .add (.ref [] "x" false) (.int 1))]]⟩]
                step := some [.call [] "inc" []], specs := 1
                constraints := [.bin .le (.ref [] "x" true) (.int 2)]
                props := [{ name := "small", kind := .invariant,
                            body := .bin .lt (.ref [] "x" false) (.int 3) },
                          { name := "three", kind := .reach,
                            body := .bin .eq (.ref [] "x" false) (.int 3) },
                          { name := "al", kind := .temporal .always,
                            body := .bin .lt (.ref [] "x" false) (.int 3) },
                          { name := "ev", kind := .temporal .eventually,
                            body := .bin .eq (.ref [] "x" false) (.int 3) }] }],
    entry := "main" }

/-- A FAILURE AT A STOPPED STATE IS REPORTED (the case of: "the state it reaches is
checked against the properties"). `x` counts 0, 1, 2; the step to 3 fails `x' <= 2`, so 3 is a
stopped state: 3 states are counted; the invariant `small` fails at 3 (Counterexample), `three`
is a Witness there, `always { x < 3 }` fails there, and `eventually { x == 3 }` has a
counterexample (the fair loop leaves the stopped state out). -/
theorem action_constraint_report :
    kWords (check kCount 100) = some (3, [("<structural>", "Holds"), ("small", "Counterexample"),
      ("three", "Witness"), ("al", "Counterexample"), ("ev", "Counterexample")]) := by
  decide +kernel

/-- `kStay` with `fair stay` and `temporal ev { eventually { n == 1 } }`. -/
def kStayF (cs : List Term) : Project :=
  { files := (kStay cs).files.map (fun f => { f with
      fairs := [⟨[], "stay", none⟩]
      props := f.props ++ [{ name := "ev", kind := .temporal .eventually,
                              body := .bin .eq (.ref [] "n" false) (.int 1) }] }),
    entry := "main" }

/-- `cellz.tal`: `state n`, `init { n = 0 }`, `action stay { next { n' = n } }`. -/
def kCellZ : File :=
  { name := "cellz", states := [⟨"n", none, .int⟩], init := some [.next [("n", .int 0)]]
    actions := [⟨"stay", [], [.next [("n", .ref [] "n" false)]]⟩] }

/-- `main.tal`: `inst a = cell()`, `inst c = cellz()`, `step { c.stay }`, `reach zero { c.n ==
0 }`, and the action constraints `cs`. -/
def kStayA (cs : List Term) : Project :=
  { files := [{ name := "main", uses := [⟨"cell", .plain⟩, ⟨"cellz", .plain⟩]
                insts := [⟨"a", none, "cell", [], none⟩, ⟨"c", none, "cellz", [], none⟩]
                step := some [.call [⟨"c", none⟩] "stay" []], specs := 1, constraints := cs
                props := [{ name := "zero", kind := .reach,
                            body := .bin .eq (.ref [⟨"c", none⟩] "n" false) (.int 0) }] },
              kCell, kCellZ],
    entry := "main" }

/-- `c.n'` and `c.n`. -/
def kCN (primed : Bool) : Term := .ref [⟨"c", none⟩] "n" primed

/-- `main.tal`: `inst a = cell()`, `inst c = cellz()`, `step { c.stay }`, `invariant inc { c.n' >=
c.n }`, `invariant gt { c.n' > c.n }`, `invariant q { a.up && c.n > 5 }`. -/
def kStutP : Project :=
  { files := [{ name := "main", uses := [⟨"cell", .plain⟩, ⟨"cellz", .plain⟩]
                insts := [⟨"a", none, "cell", [], none⟩, ⟨"c", none, "cellz", [], none⟩]
                step := some [.call [⟨"c", none⟩] "stay" []], specs := 1
                props := [{ name := "inc", kind := .invariant, body := .bin .ge (kCN true) (kCN false) },
                          { name := "gt", kind := .invariant, body := .bin .gt (kCN true) (kCN false) },
                          { name := "q", kind := .invariant,
                            body := .bin .and kAUp (.bin .gt (kCN false) (.int 5)) }] },
              kCell, kCellZ],
    entry := "main" }

/-- One action constraint `E` of `kStutP` on the step from the start to itself (`acHolds`, one
constraint on one step: no run of the checker). -/
def kStut (E : Term) : Option Bool :=
  match layoutOf kStutP with
  | .ok lay =>
    match acHolds { proj := kStutP, lay := lay } E #[0, 0] #[0, 0] with
    | .ok b => some b
    | .error _ => none
  | .error _ => none

/-- ONE ACTION CONSTRAINT ON A STEP THAT CHANGES NO STATE, as the checker evaluates the flat text
on `(s, s)` (`explore/scenario.rs`, `action_constraint_allows`):
a step part of the entry is read as written, a read of a step invariant of an instance is true at
its sign. In `kStutP` at the start (`c.n = 0`, the step `c.stay`): `inc` (`c.n' >= c.n` by name)
holds; `gt` (`c.n' > c.n` by name) fails: its body as written, no frame of the entry; `inc &&
!a.up` holds (`!a.up` is "`a` unchanged, or not `a.up`"; read as written `!a.up` would be false);
`a.up == gt` holds (the reading of both signs: `!a.up && !gt`; with `a.up` read as true it would
be false); `q` fails (`a.up && c.n > 5`: the name of a formula of the owner is the reading of its
formula, with no frame of the entry; the framed reading gave true); `c.n' > c.n` fails; `!a.up`
holds; `let k = c.n' { k >= c.n && gt }` fails (a binder of a step value, read as written with
`gt` as its body). Before 2026-11-14 (the stutter repair) the first four and the binder were refused
(`acStutter`) and `q` read true. -/
theorem action_constraint_stutter_read :
    [.ref [] "inc" false, .ref [] "gt" false, .bin .and (.ref [] "inc" false) (.un .not kAUp),
      .bin .eq kAUp (.ref [] "gt" false), .ref [] "q" false, .bin .gt (kCN true) (kCN false),
      .un .not kAUp,
      .letE "k" (kCN true) (.bin .and (.bin .ge (.ref [] "k" false) (kCN false)) (.ref [] "gt" false))].map
        kStut =
      [some true, some false, some true, some true, some false, some false, some true, some false] := by
  decide +kernel

/-- A STEP THAT CHANGES NO STATE under an action constraint (`stay`: `n' = n`). `True` holds on
it: no stopped node. `n' > n` is a step part of the entry and reads no step invariant by name:
it is read as written, as the checker reads it, and it is false there: the stopped copy of the
start is a second node (place 1), not counted. That step changes no state, so it does not make
`stay` enabled: the stutter of the start is fair, and `eventually { n == 1 }` has a
counterexample. `!a.up` reads a step invariant of an instance: its frame is the frame of `a`,
which is unchanged: no stopped node. (Before 2026-11-14, the stutter repair: a fifth fact said that `inc`,
a read by name of a step invariant of the entry, is refused (`acStutter`); the reading on a step
that changes no state is now `stutRF`, see `action_constraint_stutter_read`.) -/
theorem action_constraint_stutter :
    kWords (check (kStay [.bool true]) 100) = some (1, [("<structural>", "Holds"), ("zero", "Witness")]) ∧
    kStopped (kStay [.bool true]) = some [] ∧
    kWords (check (kStay [.bin .gt (.ref [] "n" true) (.ref [] "n" false)]) 100) =
      some (1, [("<structural>", "Holds"), ("zero", "Witness")]) ∧
    kStopped (kStay [.bin .gt (.ref [] "n" true) (.ref [] "n" false)]) = some [1] ∧
    jobWord (check (kStayF [.bin .gt (.ref [] "n" true) (.ref [] "n" false)]) 100) "ev" =
      some "Counterexample" ∧
    kWords (check (kStayA [.un .not kAUp]) 100) =
      some (1, [("<structural>", "Holds"), ("zero", "Witness"), ("a.up", "Holds")]) ∧
    kStopped (kStayA [.un .not kAUp]) = some [] := by
  decide +kernel


/-- THE STATIC TEST OF THE ACTION CONSTRAINTS: `if q { False } else { True }` reads `q` with no
sign, so the whole model is refused before a state is read. -/
theorem action_constraint_refused :
    kErr (check (kAC [.ite (.ref [] "q" false) (.bool false) (.bool true)]) 100) =
      some "refused: an action constraint: a step invariant cannot be read here (the condition of an if)" := by
  decide +kernel

end Talia.Ref
