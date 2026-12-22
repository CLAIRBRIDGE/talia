import Talia.Search.DiscoveryOrder

/-!
# The proved model of `DiscoveryOrder.lean`, run on a finite graph

The definitions of `DiscoveryOrder.lean` are computable. This program runs them on a graph that
is given as data on standard input, and prints the numbering. It is used to compare the model
with the engine.

How to run (the file imports `Talia.Search.DiscoveryOrder`, which must be compiled to an `.olean`
in a folder on `LEAN_PATH`; no lake, no Mathlib):

    cd proofs
    lean -o $LIB/Talia/Search/DiscoveryOrder.olean Talia/Search/DiscoveryOrder.lean
    LEAN_PATH=$LIB lean --run Talia/Search/DiscoveryOrderRun.lean < graph.txt

Input, one item for each line (a state is a natural number, the label that the caller chooses):

    mode parity | plain      parity: the deadlock stop of `--tlc-parity` (`parRun` with parity = true)
    init  s0 s1 ...          the initial states in the order of the numbering, no duplicates
    succ  s : t0 t1 ...      the successors of `s` in generation order (a state with no line: none)

Output, one item for each line (the lines the caller reads start with a keyword):

    LEVELS n0 n1 ...         sizes of the levels (level 0 is the initial states), as published
    STATES n                 number of numbered states
    TRANS n                  number of transitions counted
    ENDED yes | no           the run ended by itself (an empty level or the parity stop), not by fuel
    DEADLOCK s | none        the first numbered state without successor (`reportedDeadlock`)
    NUM id s parent pos t    the state with number `id`; its parent number and its (pos, t)
                             (`-` for the initial states)
    PAR_EQ_SEQ yes | no      the same run with the candidates of each level arriving reversed and
                             rotated gives the same levels and counts (the content of
                             `parRun_eq_seqRun`, checked on this input)
-/

open Talia.Search.DiscoveryOrder

/-- The rows of the numbering. `start` is the number of the first state of the previous level,
`len` its size, `nextId` the number of the first state of this level (see `parentIds`). -/
def rowsFrom : Nat → Nat → Nat → List (List (Cand Nat)) → List String
  | _, _, _, [] => []
  | start, len, nextId, lv :: rest =>
    (lv.zipIdx.map fun (c, i) =>
      s!"NUM {nextId + i} {c.st} {start + c.pos} {c.pos} {c.t}") ++
    rowsFrom (start + len) lv.length (nextId + lv.length) rest

def natsOf (s : String) : List Nat :=
  ((s.splitOn " ").filter (· ≠ "")).filterMap String.toNat?

def key (levels : List (List (Cand Nat))) : List (List (Nat × Nat × Nat)) :=
  levels.map fun lv => lv.map fun c => (c.pos, c.t, c.st)

def rotate3 {α : Type} (l : List α) : List α := l.rotateLeft 3

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    lines := lines.push l.trim
  let mut parity := false
  let mut init : List Nat := []
  let mut table : Array (Nat × List Nat) := #[]
  for l in lines do
    if l.startsWith "mode " then
      parity := (l.drop 5).trim == "parity"
    else if l.startsWith "init" then
      init := natsOf (l.drop 4)
    else if l.startsWith "succ " then
      match (l.drop 5).splitOn ":" with
      | [a, b] => table := table.push ((natsOf a).headD 0, natsOf b)
      | _ => pure ()
  let succ : Nat → List Nat := fun s =>
    match table.find? (fun p => p.1 == s) with
    | some p => p.2
    | none => []
  let fuel := table.size + init.length + 3
  let r := seqRun succ parity fuel init init false 0
  let levels := r.1
  let trans := r.2.1
  let ended := r.2.2
  let nums := init ++ levels.flatMap fun lv => lv.map Cand.st
  let arr1 : Nat → List (Cand Nat) → List (Cand Nat) := fun _ cs => cs.reverse
  let arr2 : Nat → List (Cand Nat) → List (Cand Nat) := fun _ cs => rotate3 cs.reverse
  let p1 := parRun succ arr1 parity fuel 0 init init false 0
  let p2 := parRun succ arr2 parity fuel 0 init init false 0
  let same := key p1.1 == key levels && p1.2 == r.2 && key p2.1 == key levels && p2.2 == r.2
  IO.println s!"LEVELS {init.length} {String.intercalate " " (levels.map (fun lv => toString lv.length))}"
  IO.println s!"STATES {nums.length}"
  IO.println s!"TRANS {trans}"
  IO.println s!"ENDED {if ended then "yes" else "no"}"
  IO.println s!"DEADLOCK {match reportedDeadlock succ nums with | some s => toString s | none => "none"}"
  for (s, i) in init.zipIdx do
    IO.println s!"NUM {i} {s} - - -"
  for row in rowsFrom 0 init.length init.length levels do
    IO.println row
  IO.println s!"PAR_EQ_SEQ {if same then "yes" else "no"}"
  return 0
