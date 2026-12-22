import Talia.Fairness

/-!
# A graph plus a permutation group (symmetry axis)

Each model here has three interchangeable processes, 1, 2 and 3. The graphs are written by
hand and come from no Talia engine. For each model and each goal, this file computes three
verdicts with `Fairness.check`:

- `unreduced`: the graph itself. This is the definition.
- `annotated`: each edge from a representative, under each permutation of the group. This
  rebuilds the graph from the quotient and its permutations, as in Emerson and Sistla.
- `orbit`: the plain orbit graph, with no permutations.

The annotated form must equal the unreduced verdict. The orbit form is not sound for
liveness or for a property that is not symmetric, and the list shows where it differs.

No theorem here says that a quotient is sound. These are checks on listed cases only.
-/

namespace Talia.FairnessSymmetry

open Talia.Fairness

/-- `who` is a process or 0. `marks` has one item for each process. -/
structure PS where
  who : Nat := 0
  marks : List Nat := [0, 0, 0]
  g : Nat := 0
  c : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev Label := String × Nat

/-- A permutation is a list: process `k` goes to the item at index `k - 1`. -/
abbrev Perm := List Nat

def group : List Perm :=
  [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]]

def Perm.ap (π : Perm) (k : Nat) : Nat :=
  if k = 0 then 0 else π.getD (k - 1) k

def actS (π : Perm) (s : PS) : PS :=
  { s with
    who := Perm.ap π s.who
    marks := [1, 2, 3].map fun j =>
      -- The new value at `j` is the old value at the process that goes to `j`.
      match [1, 2, 3].find? (fun k => Perm.ap π k == j) with
      | some k => s.marks.getD (k - 1) 0
      | none => 0 }

def actL (π : Perm) (l : Label) : Label := (l.1, Perm.ap π l.2)

def key (s : PS) : List Nat := s.who :: s.g :: s.c :: s.marks

def lexLess : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLess as bs)

/-- The representative of the orbit: the first state in the order of `key`. -/
def canon (s : PS) : PS :=
  (group.map (actS · s)).foldl (fun best t => if lexLess (key t) (key best) then t else best) s

abbrev Next := PS → List (Label × PS)

def exploreStates (next : Next) : Nat → List PS → List PS → List PS
  | 0, _, seen => seen
  | n + 1, frontier, seen =>
    let new := dedup ((frontier.flatMap fun s => (next s).map Prod.snd).filter (· ∉ seen))
    if new.isEmpty then seen else exploreStates next n new (seen ++ new)

def edgesOf (next : Next) (s : PS) : List (Edge PS Label) :=
  (next s).map fun (l, t) => ⟨s, l, t⟩

def unreduced (start : PS) (next : Next) : Graph PS Label :=
  ⟨[start], (exploreStates next 512 [start] [start]).flatMap (edgesOf next)⟩

/-- The states that the search for representatives keeps. -/
def reps (start : PS) (next : Next) : List PS :=
  exploreStates (fun s => (next s).map fun (l, t) => (l, canon t)) 512 [canon start] [canon start]

/-- The orbit graph: an edge from each representative goes to a representative. -/
def orbit (start : PS) (next : Next) : Graph PS Label :=
  ⟨[canon start], (reps start next).flatMap fun s =>
    (next s).map fun (l, t) => ⟨s, l, canon t⟩⟩

/-- The graph from the quotient and its permutations: each edge from a representative,
under each permutation of the group. -/
def annotated (start : PS) (next : Next) : Graph PS Label :=
  ⟨[start], (reps start next).flatMap fun s => (next s).flatMap fun (l, t) =>
    group.map fun π => ⟨actS π s, actL π l, actS π t⟩⟩

/-! ## The models -/

def anyChange (s t : PS) : Bool := decide (s ≠ t)

def fairAll (g : Graph PS Label) (strength : Strength) (name : String) : List (Clause PS) :=
  [1, 2, 3].map fun k => clauseOf g strength (name, k) anyChange

def fairOne (g : Graph PS Label) (name : String) : List (Clause PS) :=
  [clauseOf g .weak (name, 0) anyChange]

def setMark (s : PS) (k : Nat) : PS := { s with marks := s.marks.set (k - 1) 1 }
def marked (k : Nat) (s : PS) : Bool := s.marks.getD (k - 1) 0 == 1

/-- Marks a process with one step. -/
def serve : Next := fun s => [1, 2, 3].map fun k => (("t", k), setMark s k)

/-- The token goes to another process. A cycle of the orbit graph ends at a permuted copy
of its start, so the orbit graph alone cannot follow one process. -/
def pass : Next := fun s =>
  ([1, 2, 3].filter (· != s.who)).map fun k => (("t", k), { setMark s k with who := k })

/-- The same token, with no marks: the state does not show who has had it. -/
def passBare : Next := fun s =>
  ([1, 2, 3].filter (· != s.who)).map fun k => (("t", k), { s with who := k })

/-- `t(k)` needs `g`, and another action flips `g`. -/
def toggled : Next := fun s =>
  (("flip", 0), { s with g := 1 - s.g }) ::
    (if s.g == 1 then [1, 2, 3].map fun k => (("t", k), setMark s k) else [])

/-- One process takes `who`, once. -/
def take : Next := fun s =>
  if s.who == 0 then [1, 2, 3].map fun k => (("t", k), { s with who := k }) else []

/-- The abstract side of a refinement: `t(k)` needs `g`, and sets the mark. -/
def absNext : Next := fun s =>
  (if s.g == 1 then [1, 2, 3].map fun k => (("t", k), setMark s k) else [])

def spinNext : Next := fun s => [(("spin", 0), { s with c := 1 - s.c })]
def flipNext : Next := fun s => [(("flip", 0), { s with g := 1 - s.g })]

/-- Each abstract clause on the concrete run, read on a graph. -/
def absClausesOf (next : Next) (strength : Strength) (states : List PS) : List (Clause PS) :=
  let m (s : PS) : PS := { s with c := 0 }
  let images := dedup (states.map m)
  let ag : Graph PS Label := ⟨images, images.flatMap (edgesOf next)⟩
  [1, 2, 3].map fun k => (clauseOf ag strength ("t", k) (fun s t => decide (s ≠ t))).along m

def absClauses := absClausesOf absNext

/-! ## The list -/

def textOf : Verdict PS → String
  | .holds => "Holds"
  | .counterexample _ => "Counterexample"
  | .internal => "Internal"

/-- The verdict of a list of goals: a counterexample of any goal counts. -/
def verdictOf (g : Graph PS Label) (cs : List (Clause PS)) (goals : List (Goal PS)) : String :=
  let all := goals.map fun goal => textOf (check g cs goal)
  if all.contains "Internal" then "Internal"
  else if all.contains "Counterexample" then "Counterexample"
  else "Holds"

structure Row where
  name : String
  start : PS := {}
  next : Next
  /-- The clauses of the model, on a graph. -/
  fair : Graph PS Label → List (Clause PS)
  goals : Graph PS Label → List (Goal PS)
  /-- The verdict by hand from the definitions. -/
  hand : String

def eachMarked (_ : Graph PS Label) : List (Goal PS) :=
  [1, 2, 3].map fun k => .eventually (marked k)

def statesOf (g : Graph PS Label) : List PS := g.nodes

/-! ## The models of `tests/it/modules/fair_matrix/symmetry.rs`, read by hand -/

inductive Body | set | flip deriving DecidableEq
inductive Run | takes | neverEnabled | keepsEnabled | toggles deriving DecidableEq

def Body.ap : Body → PS → Nat → PS
  | .set, s, k => setMark s k
  | .flip, s, k => { s with marks := s.marks.set (k - 1) (1 - s.marks.getD (k - 1) 0) }

def Body.name : Body → String | .set => "Set" | .flip => "Flip"
def Run.name : Run → String
  | .takes => "Takes" | .neverEnabled => "NeverEnabled" | .keepsEnabled => "KeepsEnabled"
  | .toggles => "Toggles"
def strengthText : Strength → String | .weak => "Weak" | .strong => "Strong"

def Run.start (r : Run) : PS := { g := if r == .takes || r == .keepsEnabled then 1 else 0 }

def targets (b : Body) (name : String) (guarded : Bool) : Next := fun s =>
  if guarded && s.g != 1 then [] else [1, 2, 3].map fun k => ((name, k), b.ap s k)

def Run.other (r : Run) : Next :=
  match r with
  | .takes => fun _ => []
  | .neverEnabled | .keepsEnabled => spinNext
  | .toggles => flipNext

def Run.otherFair (r : Run) (g : Graph PS Label) : List (Clause PS) :=
  match r with
  | .takes => []
  | .neverEnabled | .keepsEnabled => fairOne g "spin"
  | .toggles => fairOne g "flip"

def holdsIf (b : Bool) : String := if b then "Holds" else "Counterexample"

/-- The verdict by hand. `each` and `repeats` need `t(k)` to come: a guard that stays true,
or strong fairness on a guard that toggles. `every` needs more with the flip body: a fair run
can flip each item back before the next one, so the three items are never 1 together. -/
def plainHand (s : Strength) (b : Body) (r : Run) (property : String) : String :=
  let comes := r == .takes || r == .keepsEnabled || (r == .toggles && s == .strong)
  holdsIf (comes && (property != "every" || b == .set))

/-- A clause must bind on the run: it fails when `t` stays enabled and no step takes it. -/
def refinesHand (s : Strength) (r : Run) : String :=
  holdsIf (r == .takes || r == .neverEnabled || (r == .toggles && s == .weak))

def axisRows : List Row :=
  [Strength.weak, .strong].flatMap fun s =>
  [Body.set, .flip].flatMap fun b =>
  [Run.takes, .neverEnabled, .keepsEnabled, .toggles].flatMap fun r =>
    let stem := s!"{strengthText s}-{b.name}-{r.name}"
    let plainNext : Next := fun x => targets b "t" true x ++ r.other x ++ [(("idle", 0), x)]
    let plainFair (g : Graph PS Label) := fairAll g s "t" ++ r.otherFair g
    let concrete : Next := if r == .takes then targets b "move" false else r.other
    let concreteFair (g : Graph PS Label) :=
      if r == .takes then fairAll g .weak "move" else r.otherFair g
    [ ⟨s!"sym-plain-{stem}/each", r.start, plainNext, plainFair, eachMarked, plainHand s b r "each"⟩,
      ⟨s!"sym-plain-{stem}/every", r.start, plainNext, plainFair,
        (fun _ => [.eventually fun x => marked 1 x && marked 2 x && marked 3 x]),
        plainHand s b r "every"⟩,
      ⟨s!"sym-plain-{stem}/repeats", r.start, plainNext, plainFair,
        (fun _ => [1, 2, 3].map fun k => .recurs (marked k)), plainHand s b r "repeats"⟩,
      ⟨s!"sym-refines-{stem}/a.fairness", r.start, concrete, concreteFair,
        (fun g => (absClausesOf (targets b "t" true) s (statesOf g)).map .clause),
        refinesHand s r⟩ ]

def holder (k : Nat) (s : PS) : Bool := s.who == k

def passRows : List Row :=
  [("weak", fun g => fairAll g .weak "t", "Holds"), ("strong", fun g => fairAll g .strong "t", "Holds"),
    ("no-fair", (fun _ => []), "Counterexample")].flatMap fun (name, fair, visits) =>
    [ (⟨s!"sym-pass-{name}/visits", {}, passBare, fair,
        (fun _ => [1, 2, 3].map fun k => .recurs (holder k)), visits⟩ : Row),
      ⟨s!"sym-pass-{name}/settles", {}, passBare, fair,
        (fun _ => [1, 2, 3].map fun k => .implies (fun _ => true) (holder k)), "Counterexample"⟩ ]

def handRows : List Row :=
  [ ⟨"serve-weak", {}, serve, (fairAll · .weak "t"), eachMarked, "Holds"⟩,
    ⟨"serve-strong", {}, serve, (fairAll · .strong "t"), eachMarked, "Holds"⟩,
    ⟨"serve-no-fair", {}, serve, (fun _ => []), eachMarked, "Counterexample"⟩,
    ⟨"pass-weak", {}, pass, (fairAll · .weak "t"), eachMarked, "Holds"⟩,
    ⟨"pass-strong", {}, pass, (fairAll · .strong "t"), eachMarked, "Holds"⟩,
    ⟨"pass-no-fair", {}, pass, (fun _ => []), eachMarked, "Counterexample"⟩,
    -- The goal "each process gets the token" holds. The orbit graph has one state with the
    -- token, and it can read only one process. So it gives a false counterexample.
    ⟨"pass-bare-weak", {}, passBare, (fairAll · .weak "t"),
      (fun _ => [1, 2, 3].map fun k => .eventually fun s => s.who == k), "Holds"⟩,
    ⟨"toggle-weak", {}, toggled, (fun g => fairAll g .weak "t" ++ fairOne g "flip"), eachMarked,
      "Counterexample"⟩,
    ⟨"toggle-strong", {}, toggled, (fun g => fairAll g .strong "t" ++ fairOne g "flip"), eachMarked,
      "Holds"⟩,
    -- `set.max` and `set.min` read as process 3 and process 1. The property
    -- is not symmetric, so the group must not apply. The runs where `who` is 3 and 1 exist.
    ⟨"max-not-symmetric", {}, take, (fun _ => []),
      (fun _ => [.always fun s => s.who != 3]), "Counterexample"⟩,
    ⟨"min-not-symmetric", {}, take, (fun _ => []),
      (fun _ => [.always fun s => s.who != 1]), "Counterexample"⟩,
    ⟨"refines-weak-keeps-enabled", { g := 1 }, spinNext, (fairOne · "spin"),
      (fun g => (absClauses .weak (statesOf g)).map .clause), "Counterexample"⟩,
    ⟨"refines-strong-never-enabled", {}, spinNext, (fairOne · "spin"),
      (fun g => (absClauses .strong (statesOf g)).map .clause), "Holds"⟩,
    ⟨"refines-weak-toggles", {}, flipNext, (fairOne · "flip"),
      (fun g => (absClauses .weak (statesOf g)).map .clause), "Holds"⟩,
    ⟨"refines-strong-toggles", {}, flipNext, (fairOne · "flip"),
      (fun g => (absClauses .strong (statesOf g)).map .clause), "Counterexample"⟩ ]

/-- The rebuilt graph has the same steps as the reachable part of the graph. -/
def sameSteps (a b : Graph PS Label) : Bool :=
  a.pairs.all (· ∈ b.pairs) && b.pairs.all (· ∈ a.pairs)

def rows : List Row := handRows ++ axisRows ++ passRows

def Row.run (r : Row) : String × String × String × Bool :=
  let verdict (g : Graph PS Label) := verdictOf g (r.fair g) (r.goals g)
  let u := unreduced r.start r.next
  let a := annotated r.start r.next
  (verdict u, verdict a, verdict (orbit r.start r.next), sameSteps u a)

def main : IO UInt32 := do
  let mut bad := 0
  for r in rows do
    let (u, a, o, same) := r.run
    let wrong := u != r.hand || a != u || !same
    if wrong then bad := bad + 1
    IO.println s!"SYM {r.name} {u}"
    IO.println s!"{r.name}: hand {r.hand}, unreduced {u}, annotated {a}, orbit {o}, same steps {same}{if wrong then " DIFF" else ""}"
  IO.println s!"symmetry: {rows.length} cases, {rows.length - bad} agree"
  return (if bad == 0 then 0 else 1)

end Talia.FairnessSymmetry

def main : IO UInt32 := Talia.FairnessSymmetry.main
