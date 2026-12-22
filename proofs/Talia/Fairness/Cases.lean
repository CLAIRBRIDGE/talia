import Talia.Fairness

/-!
# The fairness matrix as plain graphs

Each graph here comes from the axes of the matrix or from a model read by hand. Nothing
comes from a Talia engine. The relations of the models are written below from the
sources that `tests/it/modules/fair_matrix.rs` emits. An unwritten variable keeps its value.

The hand verdicts come from `rule` in `tests/it/modules/fair_matrix/tool_tlc.rs` and from
the lists in `tests/it/modules/fair_matrix/listed.rs`.

Run: `scripts/lean/check_lean_fairness.py` (see `proofs/README.md`).
-/

namespace Talia.FairnessCases

open Talia.Fairness

/-- `v` holds `v[1..]`, or one item for a scalar `v`. -/
structure St where
  v : List Int := [0]
  z : Int := 0
  g : Bool := false
  h : Bool := true
  s : Bool := false
  c : Int := 0
  deriving DecidableEq, Repr, Inhabited

def St.flipV (s : St) (k : Nat) : St := { s with v := s.v.set k (1 - s.v.getD k 0) }
def St.setV (s : St) (k : Nat) (x : Int) : St := { s with v := s.v.set k x }
def St.flipZ (s : St) : St := { s with z := 1 - s.z }
def St.flipC (s : St) : St := { s with c := 1 - s.c }
def St.flipG (s : St) : St := { s with g := !s.g }

abbrev Rel := St → List St

structure Act where
  name : String
  rel : Rel

def explore (next : Rel) : Nat → List St → List St → List St
  | 0, _, seen => seen
  | n + 1, frontier, seen =>
    let new := dedup ((frontier.flatMap next).filter (· ∉ seen))
    if new.isEmpty then seen else explore next n new (seen ++ new)

/-- One edge for each step, and one more for each action that the pair satisfies. That is
`A /\ Step`: a pair is a step of `A` when `A` allows it and the step allows it. -/
def edgesFrom (step : Rel) (acts : List Act) (s : St) : List (Edge St String) :=
  (step s).flatMap fun t =>
    ⟨s, "step", t⟩ :: (acts.filter fun a => decide (t ∈ a.rel s)).map fun a => ⟨s, a.name, t⟩

def graphOf (init : List St) (step : Rel) (acts : List Act) : Graph St String :=
  ⟨init, (explore step 4096 init init).flatMap (edgesFrom step acts)⟩

def allFrame (s t : St) : Bool := decide (s ≠ t)

structure Fc where
  strength : Strength
  act : String
  changed : St → St → Bool

def Fc.clause (f : Fc) (g : Graph St String) : Clause St :=
  clauseOf g f.strength f.act f.changed

def show' : Verdict St → String
  | .holds => "Holds"
  | .counterexample _ => "Counterexample"
  | .internal => "Internal"

/-- `model` with the clauses `fcs`, against the goal `goal`. -/
def plainVerdict (g : Graph St String) (fcs : List Fc) (goal : Goal St) : String :=
  show' (check g (fcs.map (·.clause g)) goal)

/-- The obligation of `refines`: each abstract clause on the concrete run, through `m`.
The abstract graph holds the steps from each image of a concrete state. -/
def refinesVerdict (g : Graph St String) (fcs : List Fc) (m : St → St) (absStep : Rel)
    (absActs : List Act) (absFcs : List Fc) : String :=
  let images := dedup ((explore (fun s => (g.edges.filter (·.src = s)).map (·.dst)) 4096 g.init g.init).map m)
  let ag : Graph St String := ⟨images, images.flatMap (edgesFrom absStep absActs)⟩
  let cs := fcs.map (·.clause g)
  let verdicts := absFcs.map fun f => show' (check g cs (.clause ((f.clause ag).along m)))
  if verdicts.contains "Internal" then "Internal"
  else if verdicts.contains "Counterexample" then "Counterexample"
  else "Holds"

/-! ## The axes -/

inductive Domain | none | equal | larger deriving DecidableEq, Repr
inductive Frame | all | onChanged | onOneBranch | onKept | noChangeBranch deriving DecidableEq, Repr
inductive Guard | inner | inline | path | nestedOuter | nestedInner deriving DecidableEq, Repr
inductive Second | none | sameEffect | otherValue | guardedOff deriving DecidableEq, Repr
inductive Shape | plain | refines deriving DecidableEq, Repr
inductive Run | takes | neverEnabled | keepsEnabled | toggles deriving DecidableEq, Repr

structure Case where
  strength : Strength
  domain : Domain
  frame : Frame
  guard : Guard
  second : Second
  shape : Shape
  run : Run
  deriving DecidableEq, Repr

def strengthName : Strength → String | .weak => "Weak" | .strong => "Strong"
def domainName : Domain → String | .none => "None" | .equal => "Equal" | .larger => "Larger"
def frameName : Frame → String
  | .all => "All" | .onChanged => "OnChanged" | .onOneBranch => "OnOneBranch"
  | .onKept => "OnKept" | .noChangeBranch => "NoChangeBranch"
def guardName : Guard → String
  | .inner => "Inner" | .inline => "Inline" | .path => "Path"
  | .nestedOuter => "NestedOuter" | .nestedInner => "NestedInner"
def secondName : Second → String
  | .none => "None" | .sameEffect => "SameEffect" | .otherValue => "OtherValue"
  | .guardedOff => "GuardedOff"
def shapeName : Shape → String | .plain => "Plain" | .refines => "Refines"
def runName : Run → String
  | .takes => "Takes" | .neverEnabled => "NeverEnabled" | .keepsEnabled => "KeepsEnabled"
  | .toggles => "Toggles"

def Case.name (c : Case) : String :=
  s!"{strengthName c.strength}-dom{domainName c.domain}-frame{frameName c.frame}-guard{guardName c.guard}" ++
    s!"-second{secondName c.second}-{shapeName c.shape}-{runName c.run}"

def allCases : List Case :=
  [Strength.weak, .strong].flatMap fun strength =>
  [Domain.none, .equal, .larger].flatMap fun domain =>
  [Frame.all, .onChanged, .onOneBranch, .onKept, .noChangeBranch].flatMap fun frame =>
  [Guard.inner, .inline, .path, .nestedOuter, .nestedInner].flatMap fun guard =>
  [Second.none, .sameEffect, .otherValue, .guardedOff].flatMap fun second =>
  [Shape.plain, .refines].flatMap fun shape =>
  [Run.takes, .neverEnabled, .keepsEnabled, .toggles].map fun run =>
    ⟨strength, domain, frame, guard, second, shape, run⟩

def Case.isFast (c : Case) : Bool :=
  let away := [c.domain != .none, c.frame != .all, c.guard != .path, c.second != .none]
  (away.filter id).length ≤ 1 && c.frame != .onChanged && c.guard != .nestedOuter

/-! ## The relations of one case -/

/-- How many items `v` has. -/
def Case.size (c : Case) : Nat :=
  match c.domain with | .none => 1 | .equal => 2 | .larger => 3

def Case.init (c : Case) : St :=
  { v := List.replicate c.size 0
    g := c.run == .takes || c.run == .keepsEnabled
    s := c.second == .sameEffect || c.second == .otherValue }

/-- The body of `t(k)`, with a guard only when `t` has it itself. -/
def Case.body (c : Case) (k : Nat) : Rel := fun s =>
  if c.guard == .inner && !s.g then []
  else
    match c.frame with
    | .all | .onChanged | .onKept => [s.flipV k]
    | .onOneBranch => [s.flipV k, (s.flipV k).flipZ]
    | .noChangeBranch => [s, s.flipV k]

/-- The path to `t(k)` with its guards, and the second path. -/
def Case.selected (c : Case) (k : Nat) : Rel := fun s =>
  let guarded := c.guard == .inner || (s.g && s.h)
  (if guarded then c.body k s else []) ++
    (if s.s then
      match c.second with
      | .none => []
      | .sameEffect | .guardedOff => [s.flipV k]
      | .otherValue => [s.setV k 0]
    else [])

def Case.frameChanged (c : Case) : St → St → Bool :=
  match c.frame with
  | .all | .noChangeBranch => allFrame
  | .onChanged => fun s t => decide (s.v ≠ t.v)
  | .onOneBranch | .onKept => fun s t => decide (s.z ≠ t.z)

/-- The clause `fair t` is one clause for each value of the parameter. -/
def Case.targetActs (c : Case) : List Act :=
  (List.range c.size).map fun k => ⟨s!"t({k})", c.body k⟩

def Case.targetFcs (c : Case) : List Fc :=
  (List.range c.size).map fun k => ⟨c.strength, s!"t({k})", c.frameChanged⟩

def spinAct : Act := ⟨"spin", fun s => [s.flipC]⟩
def flipAct : Act := ⟨"flip", fun s => [s.flipG]⟩
def weakAll (name : String) : Fc := ⟨.weak, name, allFrame⟩

def Case.plainVerdict (c : Case) : String :=
  -- `Larger` chooses over 1..3 with `require k < 3`.
  let values := match c.domain with | .none => [0] | _ => [0, 1]
  let other := match c.run with
    | .takes => []
    | .neverEnabled | .keepsEnabled => [spinAct]
    | .toggles => [flipAct]
  let step : Rel := fun s => values.flatMap (c.selected · s) ++ other.flatMap (·.rel s)
  let g := graphOf [c.init] step (c.targetActs ++ other)
  FairnessCases.plainVerdict g (c.targetFcs ++ other.map (weakAll ·.name))
    (.eventually fun s => s.v.getD 0 0 == 1)

def Case.refinesVerdict (c : Case) : String :=
  -- The concrete step never takes the value 3.
  let values := match c.domain with | .none => [0] | _ => [0, 1]
  let acts : List Act := match c.run with
    | .takes => values.map fun k => ⟨s!"move({k})", fun s => [s.flipV k]⟩
    | .neverEnabled | .keepsEnabled => [spinAct]
    | .toggles => [flipAct]
  let step : Rel := fun s => acts.flatMap (·.rel s)
  let g := graphOf [c.init] step acts
  let absValues := List.range c.size
  let absStep : Rel := fun s => absValues.flatMap (c.selected · s) ++ [s.flipG]
  FairnessCases.refinesVerdict g (acts.map (weakAll ·.name)) (fun s => { s with c := 0 }) absStep
    c.targetActs c.targetFcs

def Case.verdict (c : Case) : String :=
  match c.shape with
  | .plain => c.plainVerdict
  | .refines => c.refinesVerdict

/-- `rule` of `tool_tlc.rs`, copied by hand. -/
def Case.rule (c : Case) : String :=
  let holds := "Holds"
  let fails := "Counterexample"
  let alwaysEnabled := c.second == .sameEffect && c.guard != .inner &&
    (c.frame == .all || c.frame == .onChanged || c.frame == .noChangeBranch)
  if alwaysEnabled then
    match c.shape, c.run with
    | .plain, _ => holds
    | .refines, .takes => if c.domain != .larger then holds else fails
    | .refines, _ => fails
  else
    match c.shape with
    | .plain =>
      if c.frame == .onKept then fails
      else
        match c.run with
        | .takes | .keepsEnabled => holds
        | .neverEnabled => fails
        | .toggles => if c.strength == .strong then holds else fails
    | .refines =>
      if c.frame == .onKept then holds
      else
        match c.run with
        | .takes =>
          if c.domain == .larger then fails
          else if c.frame == .onOneBranch then fails
          else holds
        | .neverEnabled => holds
        | .keepsEnabled => fails
        | .toggles => if c.strength == .strong then fails else holds

/-! ## The lists of `listed.rs` -/

def holdsText := "Holds"
def failsText := "Counterexample"

def row (strength : Strength) (domain : Domain) (guard : Guard) (shape : Shape) (run : Run)
    (expected : String) : String × String × String :=
  let c : Case := ⟨strength, domain, .all, guard, .none, shape, run⟩
  (c.name, c.verdict, expected)

def guardRegressions : List (String × String × String) :=
  [ row .strong .none .path .refines .toggles failsText,
    row .weak .none .path .refines .toggles holdsText,
    row .strong .none .nestedOuter .refines .toggles failsText,
    row .strong .none .nestedInner .refines .toggles failsText,
    row .strong .none .inline .refines .toggles failsText,
    row .strong .equal .path .refines .toggles failsText,
    row .strong .larger .path .refines .toggles failsText,
    row .weak .larger .path .refines .toggles holdsText,
    row .weak .none .path .refines .keepsEnabled failsText,
    row .weak .none .nestedInner .refines .keepsEnabled failsText,
    row .weak .none .inline .refines .keepsEnabled failsText,
    row .weak .equal .path .refines .keepsEnabled failsText,
    row .weak .larger .path .refines .keepsEnabled failsText,
    row .strong .none .path .refines .neverEnabled holdsText,
    row .weak .larger .path .refines .takes failsText,
    row .weak .none .path .plain .toggles failsText,
    row .strong .none .path .plain .toggles holdsText,
    row .weak .larger .path .plain .toggles failsText,
    row .weak .none .path .plain .keepsEnabled holdsText,
    row .weak .none .nestedInner .plain .toggles failsText ]

def secondRow (second : Second) (shape : Shape) (run : Run) (expected : String) :
    String × String × String :=
  let c : Case := ⟨.weak, .none, .all, .path, second, shape, run⟩
  (c.name, c.verdict, expected)

def secondRegressions : List (String × String × String) :=
  [ secondRow .sameEffect .refines .neverEnabled failsText,
    secondRow .sameEffect .refines .toggles failsText,
    secondRow .otherValue .refines .neverEnabled holdsText,
    secondRow .otherValue .refines .toggles holdsText,
    secondRow .guardedOff .refines .neverEnabled holdsText,
    secondRow .guardedOff .refines .toggles holdsText,
    secondRow .sameEffect .plain .neverEnabled holdsText,
    secondRow .sameEffect .plain .toggles holdsText,
    secondRow .otherValue .plain .neverEnabled failsText,
    secondRow .otherValue .plain .toggles failsText,
    secondRow .guardedOff .plain .neverEnabled failsText,
    secondRow .guardedOff .plain .toggles failsText ]

/-! ## The fixtures of `tests/fixtures/fair_matrix`, read by hand -/

def noClause (k : Nat) (s : St) : Bool := s.v.getD k 0 < 1

def idMap (s : St) : St := { s with c := 0 }

/-- fault1: `tick(k)` on 1..3, and the concrete step uses only 1..2. -/
def fault1 : String :=
  let start : St := { v := [0, 0, 0] }
  let tick (k : Nat) : Rel := fun s => if noClause k s then [s.setV k 1] else []
  let acts := [0, 1].map fun k => (⟨s!"move({k})", tick k⟩ : Act)
  let g := graphOf [start] (fun s => acts.flatMap (·.rel s)) acts
  let absActs := [0, 1, 2].map fun k => (⟨s!"tick({k})", tick k⟩ : Act)
  FairnessCases.refinesVerdict g (acts.map (weakAll ·.name)) idMap
    (fun s => absActs.flatMap (·.rel s)) absActs (absActs.map (weakAll ·.name))

/-- fault2: `flip` has a branch that changes `z`, and `fair flip on (z)`. -/
def fault2 : String :=
  let move : Act := ⟨"move", fun s => [s.flipV 0]⟩
  let g := graphOf [{}] move.rel [move]
  let flip : Act := ⟨"flip", fun s => [s.flipV 0, (s.flipV 0).flipZ]⟩
  FairnessCases.refinesVerdict g [weakAll "move"] idMap flip.rel [flip]
    [⟨.weak, "flip", fun s t => decide (s.z ≠ t.z)⟩]

/-- fault3: `t` has a branch that changes nothing, and the run never changes `v`. -/
def fault3 : String :=
  let move : Act := ⟨"move", fun s => [s.flipC]⟩
  let g := graphOf [{}] move.rel [move]
  let t : Act := ⟨"t", fun s => [s, s.flipV 0]⟩
  FairnessCases.refinesVerdict g [weakAll "move"] idMap t.rel [t] [weakAll "t"]

def outerT : Act := ⟨"t", fun s => if noClause 0 s then [s.setV 0 1] else []⟩
def gatedStep : Rel := fun s => (if s.g then outerT.rel s else []) ++ [s.flipG]

/-- fault4: `gated` holds `g`, and the run only flips `g`. -/
def fault4 : String :=
  let move : Act := ⟨"move", fun s => [s.flipG]⟩
  let g := graphOf [{}] move.rel [move]
  FairnessCases.refinesVerdict g [weakAll "move"] idMap gatedStep [outerT] [weakAll "t"]

/-- fault5 and its two controls. -/
def fault5 (clauses : List Fc) (t : Act) : String :=
  let g := graphOf [{}] gatedStep [t, flipAct]
  FairnessCases.plainVerdict g clauses (.eventually fun s => s.v.getD 0 0 == 1)

def guardedT : Act := ⟨"t", fun s => if s.g && noClause 0 s then [s.setV 0 1] else []⟩

/-- Two paths have the effect of `t`, and one has a guard that stays false. -/
def otherPath : Rel := fun s => if s.h && noClause 0 s then [s.setV 0 1] else []

def sameEffectAbs : Rel := fun s => (if s.g then outerT.rel s else []) ++ otherPath s

def sameEffectRefines : String :=
  let g := graphOf [{}] spinAct.rel [spinAct]
  FairnessCases.refinesVerdict g [weakAll "spin"] idMap sameEffectAbs [outerT] [weakAll "t"]

def sameEffectPlain : String :=
  let step : Rel := fun s => sameEffectAbs s ++ spinAct.rel s
  let g := graphOf [{}] step [outerT, spinAct]
  FairnessCases.plainVerdict g [weakAll "t", weakAll "spin"] (.eventually fun s => s.v.getD 0 0 == 1)

/-- identity_mapping: `v` holds `marked` of 1, 2, then `todo` of 1, 2, then the counter. The
    concrete `go(k)` and `end` are each weakly fair, so a run ends with `todo` empty. A path of
    the abstract `a` does not write `marked`. -/
def identityMapping : String :=
  let at' (s : St) : Int := s.v.getD 4 0
  let marked (k : Nat) (s : St) : Bool := s.v.getD k 0 == 1
  let todo (k : Nat) (s : St) : Bool := s.v.getD (2 + k) 0 == 1
  let empty (s : St) : Bool := !todo 0 s && !todo 1 s
  let take (k : Nat) (s : St) : St := (s.setV k 1).setV (2 + k) 0
  let stop : Act := ⟨"stop", fun s => if at' s == 1 then [s] else []⟩
  let go (k : Nat) : Act := ⟨s!"go({k})", fun s => if at' s == 0 && todo k s then [take k s] else []⟩
  let finish : Act := ⟨"end", fun s => if at' s == 0 && empty s then [s.setV 4 1] else []⟩
  let acts := [go 0, go 1, finish, stop]
  let g := graphOf [{ v := [0, 0, 1, 1, 0] }] (fun s => acts.flatMap (·.rel s)) acts
  let a : Act := ⟨"a", fun s =>
    if at' s != 0 then []
    else if empty s then [s.setV 4 1]
    else ([0, 1].filter (todo · s)).map fun k =>
      if marked k s then s.setV (2 + k) 0 else take k s⟩
  FairnessCases.refinesVerdict g [weakAll "go(0)", weakAll "go(1)", weakAll "end"] idMap
    (fun s => a.rel s ++ stop.rel s) [a, stop] [weakAll "a"]

def faults : List (String × String × String) :=
  [ ("fault1-parameter-values", fault1, failsText),
    ("fault2-frame", fault2, failsText),
    ("fault3-no-change-step", fault3, failsText),
    ("fault4-outer-guard-refines", fault4, holdsText),
    ("fault5-outer-guard-plain", fault5 [weakAll "t", weakAll "flip"] outerT, failsText),
    ("fault5-control-inline", fault5 [weakAll "t", weakAll "flip"] guardedT, failsText),
    ("same-effect-path-refines", sameEffectRefines, failsText),
    ("same-effect-path-plain", sameEffectPlain, holdsText),
    ("identity-mapping-keeps-its-type", identityMapping, holdsText),
    ("fault5-control-no-fair", fault5 [weakAll "flip"] outerT, failsText) ]

/-! ## `implication_models` of `listed.rs`: `x == 1 => <>[](x == 5)` -/

def x (s : St) : Int := s.v.getD 0 0
def incAct : Act := ⟨"inc", fun s => if x s < 5 then [s.setV 0 (x s + 1)] else []⟩
def wrapAct : Act := ⟨"wrap", fun s => if x s == 5 then [s.setV 0 1] else []⟩

def implication (start : Int) (step : Rel) (acts : List Act) (fcs : List Fc) : String :=
  let g := graphOf [{ v := [start] }] step acts
  FairnessCases.plainVerdict g fcs (.implies (fun s => x s == 1) (fun s => x s == 5))

def gatedInc : Rel := fun s => (if s.g then incAct.rel s else []) ++ [s.flipG]

def implications : List (String × String × String) :=
  let inc := incAct.rel
  [ ("implication-weak", implication 1 inc [incAct] [weakAll "inc"], holdsText),
    ("implication-strong", implication 1 inc [incAct] [⟨.strong, "inc", allFrame⟩], holdsText),
    ("implication-no_fair", implication 1 inc [incAct] [], failsText),
    ("implication-p_false", implication 2 inc [incAct] [], holdsText),
    ("implication-p_false_fair", implication 2 inc [incAct] [weakAll "inc"], holdsText),
    ("implication-wrap", implication 1 (fun s => inc s ++ wrapAct.rel s) [incAct, wrapAct]
      [weakAll "inc", weakAll "wrap"], failsText),
    ("implication-gated_weak", implication 1 gatedInc [incAct, flipAct]
      [weakAll "inc", weakAll "flip"], failsText),
    ("implication-gated_strong", implication 1 gatedInc [incAct, flipAct]
      [⟨.strong, "inc", allFrame⟩, weakAll "flip"], holdsText),
    ("implication-gated_p_false", implication 2 gatedInc [incAct, flipAct]
      [weakAll "inc", weakAll "flip"], holdsText) ]

/-! ## `always`: not in `listed.rs`; run by hand on the engines -/

def alwaysForm (start : Int) (bound : Int) (step : Rel) (acts : List Act) (fcs : List Fc) : String :=
  let g := graphOf [{ v := [start] }] step acts
  FairnessCases.plainVerdict g fcs (.always fun s => x s < bound)

def alwaysForms : List (String × String × String) :=
  let inc := incAct.rel
  [ ("always-reached", alwaysForm 1 5 inc [incAct] [weakAll "inc"], failsText),
    ("always-no-fair", alwaysForm 1 5 inc [incAct] [], failsText),
    ("always-kept", alwaysForm 1 6 inc [incAct] [weakAll "inc"], holdsText),
    ("always-gated", alwaysForm 1 5 gatedInc [incAct, flipAct]
      [weakAll "inc", weakAll "flip"], failsText) ]

/-! ## Report -/

def report (title : String) (rows : List (String × String × String)) : IO Nat := do
  let bad := rows.filter fun (_, lean, hand) => lean != hand
  IO.println s!"{title}: {rows.length} cases, {rows.length - bad.length} agree"
  for (name, lean, hand) in bad do
    IO.println s!"DIFF {name}: lean {lean}, hand {hand}"
  return bad.length

def main (args : List String) : IO UInt32 := do
  let n1 ← report "faults" faults
  let n2 ← report "guard regressions" guardRegressions
  let n3 ← report "second path regressions" secondRegressions
  let n4 ← report "implication models" (implications ++ alwaysForms)
  let cases := if args.contains "--all" then allCases else allCases.filter (·.isFast)
  let rows := cases.map fun c => (c.name, c.verdict, c.rule)
  let n5 ← report (if args.contains "--all" then "whole matrix" else "fast subset") rows
  for (name, lean, _) in faults ++ guardRegressions ++ secondRegressions ++ implications ++ alwaysForms ++ rows do
    IO.println s!"VERDICT {name} {lean}"
  return (if n1 + n2 + n3 + n4 + n5 == 0 then 0 else 1)

end Talia.FairnessCases

def main (args : List String) : IO UInt32 := Talia.FairnessCases.main args
