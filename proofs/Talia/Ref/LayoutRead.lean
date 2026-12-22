import Talia.Ref.TraceRead
import Talia.View.Route

open Talia.Ref.JsonText
open Talia.Layout

namespace Talia.Ref

def layoutFormat : String := "talia-layout-check"

def asNat (what : String) : J → Except String Nat
  | .int i => if i < 0 then throw s!"{what} is negative" else pure i.toNat
  | _ => throw s!"{what} is no integer"

def natList (what : String) (j : J) : Except String (List Nat) := do
  let xs ← asArr what j
  xs.toList.mapM (asNat what)

def readItem (j : J) : Except String Item := do
  let kvs ← fieldsOf "an item" j
  match ← asStr "the kind of an item" (← need "an item" kvs "kind") with
  | "state" => pure (.state (← asNat "the state of an item" (← need "an item" kvs "state")))
  | "pass" => pure .pass
  | "label" => pure (.label (← asNat "the arrow of an item" (← need "an item" kvs "arrow")))
  | k => throw s!"an item of the unknown kind {k}"

def jsonInt (what : String) : J → Except String Int
  | .int i => pure i
  | _ => throw s!"{what} is no integer"

def intList (what : String) (n : Nat) (j : J) : Except String (List Int) := do
  let xs ← (← asArr what j).toList.mapM (jsonInt what)
  if xs.length != n then throw s!"{what} has not {n} numbers"
  pure xs

def readPt (j : J) : Except String Pt := do
  match ← intList "a point" 2 j with
  | [x, y] => pure (x, y)
  | _ => throw "a point has not 2 numbers"

def readBox (j : J) : Except String Box := do
  match ← intList "a box" 4 j with
  | [x0, y0, x1, y1] => pure ⟨x0, y0, x1, y1⟩
  | _ => throw "a box has not 4 numbers"

def readSide (j : J) : Except String Side := do
  match ← asStr "a side" j with
  | "l" => pure .l
  | "r" => pure .r
  | "t" => pure .t
  | "b" => pure .b
  | "f" => pure .f
  | x => throw s!"an end on the unknown side {x}"

def readEnd (j : J) : Except String (End × Nat) := do
  let kvs ← fieldsOf "an end" j
  onlyKnown "an end" ["side", "state", "slot"] kvs
  pure (⟨← readSide (← need "an end" kvs "side"), ← asNat "the state of an end" (← need "an end" kvs "state")⟩,
    ← asNat "the slot of an end" (← need "an end" kvs "slot"))

def readTrack (j : J) : Except String (Int × Nat) := do
  match (← asArr "a track" j).toList with
  | [c, t] => pure (← jsonInt "the gap of a track" c, ← asNat "a track" t)
  | _ => throw "a track has not 2 numbers"

def readKind (j : J) : Except String Kind := do
  match ← asStr "the kind of a node" j with
  | "state" => pure .state
  | "frame" => pure .frame
  | "dot" => pure .dot
  | x => throw s!"a node of the unknown kind {x}"

def knobNames : List String := ["rows", "port", "label", "state", "wrap", "lane", "track", "corner", "weight"]

def readRoute (j : J) : Except String Route := do
  let kvs ← fieldsOf "an arrow" j
  let out ← readEnd (← need "an arrow" kvs "out")
  let into ← readEnd (← need "an arrow" kvs "in")
  let label ← match ← need "an arrow" kvs "label" with
    | .null => pure none
    | b => pure (some (← readBox b))
  pure {
    points := ← (← asArr "the points of an arrow" (← need "an arrow" kvs "points")).toList.mapM readPt
    out := out.1
    into := into.1
    outSlot := out.2
    inSlot := into.2
    changes := ← asNat "changes" (← need "an arrow" kvs "changes")
    tracks := ← (← asArr "the tracks of an arrow" (← need "an arrow" kvs "tracks")).toList.mapM readTrack
    label
    loop := ← jsonBool "loop" (← need "an arrow" kvs "loop")
    least := ← asNat "least" (← need "an arrow" kvs "least") }

structure LayoutRecord where
  diagram : Diagram
  layered : Layered
  crossings : Nat
  dropped : Nat
  drawing : Option Drawing
  lane : Int

def readLayoutRecord (j : J) : Except String LayoutRecord := do
  let kvs ← fieldsOf "the record" j
  onlyKnown "the record"
    ["format", "version", "states", "initial", "arrows", "dropped", "items", "slots", "crossings", "exact", "size",
      "nodes", "dot", "start", "lanes", "unrepaired", "repair_rounds", "band_empty", "rings", "label_squeezed",
      "knobs", "down", "kinds"] kvs
  if (← asStr "the format" (← need "the record" kvs "format")) != "talia-layout-record" then
    throw "the record is no talia-layout-record"
  let version ← asNat "the version" (← need "the record" kvs "version")
  if version == 1 then throw "a record of version 1, which has no returns: this checker reads version 2"
  if version != 2 then throw s!"a record of version {version}: this checker reads version 2"
  let states ← asNat "the states" (← need "the record" kvs "states")
  let initial ← natList "the initial states" (← need "the record" kvs "initial")
  let arrowsJ ← asArr "the arrows" (← need "the record" kvs "arrows")
  let mut arrows := #[]
  let mut chains := #[]
  let mut reversed := #[]
  let mut returns := #[]
  let mut lanes := #[]
  for a in arrowsJ do
    let akv ← fieldsOf "an arrow" a
    onlyKnown "an arrow"
      ["from", "to", "reversed", "items", "return", "loop", "lane", "points", "out", "in", "tracks", "label",
        "changes", "least"] akv
    returns := returns.push (← jsonBool "return" (← need "an arrow" akv "return"))
    lanes := lanes.push (← asNat "the lane of an arrow" (← need "an arrow" akv "lane"))
    arrows := arrows.push ((← asNat "from" (← need "an arrow" akv "from")), (← asNat "to" (← need "an arrow" akv "to")))
    reversed := reversed.push (← jsonBool "reversed" (← need "an arrow" akv "reversed"))
    chains := chains.push (← natList "the items of an arrow" (← need "an arrow" akv "items"))
  let routes ← arrowsJ.toList.mapM readRoute
  let nodes ← (← asArr "the nodes" (← need "the record" kvs "nodes")).toList.mapM readBox
  let start ← match ← need "the record" kvs "start" with
    | .null => pure none
    | p => pure (some (← (← asArr "the start" p).toList.mapM readPt))
  let unrepaired ← asNat "unrepaired" (← need "the record" kvs "unrepaired")
  let size ← readPt (← need "the record" kvs "size")
  let dot ← match ← need "the record" kvs "dot" with
    | .null => pure none
    | p => pure (some (← readPt p))
  let knobsJ ← fieldsOf "the knobs" (← need "the record" kvs "knobs")
  onlyKnown "the knobs" knobNames knobsJ
  let knobs ← knobNames.mapM fun k => do jsonInt s!"the knob {k}" (← need "the knobs" knobsJ k)
  let lane := knobs.getD 5 0
  let lanesCount ← asNat "the lanes" (← need "the record" kvs "lanes")
  let drawing ← match field? kvs "down", field? kvs "kinds" with
    | some d, some ks => do
      let down ← jsonBool "down" d
      let kinds ← (← asArr "the kinds" ks).toList.mapM readKind
      pure (some { down, nodes, kinds, routes, start, unrepaired, size, dot, lanesCount, knobs : Drawing })
    | _, _ => pure none
  let items ← (← asArr "the items" (← need "the record" kvs "items")).toList.mapM readItem
  let slots ← (← asArr "the slots" (← need "the record" kvs "slots")).toList.mapM (natList "a slot")
  pure {
    diagram := { states, initial, arrows := arrows.toList }
    layered := { items, slots, chains := chains.toList, reversed := reversed.toList, returns := returns.toList,
                 lanes := lanes.toList }
    crossings := ← asNat "the crossings" (← need "the record" kvs "crossings")
    dropped := ← asNat "dropped" (← need "the record" kvs "dropped")
    drawing
    lane }

def yesNo (b : Bool) : String := if b then "yes" else "no"

def refusals (r : LayoutRecord) : List String :=
  (if r.diagram.closedCheck then [] else
    ["refused\tclosed\tan initial state or an end of an arrow is not a state of the diagram"]) ++
  (if wellLayeredCheck r.layered then [] else
    ["refused\twell-layered\tan item is in no slot or in two, a number in a slot or a chain is not an item, " ++
      "or an arrow skips a slot"]) ++
  (if representsCheck r.diagram r.layered then [] else
    ["refused\trepresents\tthe chains and the items do not draw the arrows and the states of the diagram, " ++
      "or a return is not a reversed arrow that goes back in the slots on a lane"])

def sideName : Side → String
  | .l => "l"
  | .r => "r"
  | .t => "t"
  | .b => "b"
  | .f => "f"

def outsideLine : Outside → String
  | .size => "outside\tsize"
  | .node n => s!"outside\tnode\t{n}"
  | .line i => s!"outside\tline\t{i}"
  | .label k => s!"outside\tlabel\t{k}"
  | .dot => "outside\tdot"

def routeLines (r : LayoutRecord) (W : Drawing) : List String :=
  let D := r.diagram
  let L := r.layered
  let sp : Spacing := { lane := r.lane, between := repairGap }
  ["routed\tyes"] ++
  (if W.unrepaired > 0 then [s!"unrepaired\t{W.unrepaired}"] else []) ++
  (insideFindings W).map outsideLine ++
  (slantedFindings W).map (fun i => s!"slanted\t{i}") ++
  (stateFindings W).map (fun (i, n) =>
    if W.kinds.getD n .frame = .dot then s!"through-dot\t{i}\t{n}" else s!"through-state\t{i}\t{n}") ++
  (sharedFindings W).map (fun (i, j) => s!"shared\t{i}\t{j}") ++
  (selfFindings sp W).map (fun (i, a, b) =>
    if decide (Close 1 (runAt W i a) (runAt W i b)) then s!"self-shared\t{i}\t{a}\t{b}"
    else s!"self-near\t{i}\t{a}\t{b}") ++
  (labelFindings W).map (fun (k, j) => s!"through-label\t{k}\t{j}") ++
  (labelBoxFindings W).map (fun
    | .state k m => s!"label-on-state\t{k}\t{m}"
    | .label k j => s!"label-on-label\t{k}\t{j}") ++
  (nearFindings sp W).map (fun (i, j) => s!"near\t{i}\t{j}") ++
  (orderFindings W L).map (fun (a, b) => s!"order\t{a.state}\t{sideName a.side}\t{a.port}\t{b.port}") ++
  (sideFindings W L).map (fun k => s!"sides\t{k}") ++
  (bendFindings W L).map (fun k => s!"bends\t{k}\t{drawnChanges W (W.route k)}\t{(W.route k).least}\t{splitJogs (W.route k)}") ++
  (laneFindings D L W).map (fun (a, b) => s!"lanes\t{a}\t{b}") ++
  (crossFindings D L W).map (fun (a, b) =>
    s!"crossings\t{a}\t{b}\t{crossings (W.route a).points (W.route b).points}")

def layoutLines (r : LayoutRecord) (W : Drawing) : List String :=
  let L := r.layered
  (if r.dropped > 0 then [s!"dropped\t{r.dropped}"] else []) ++
  ["closed\tyes", "well-layered\tyes", "represents\tyes"] ++
  (if L.total != r.crossings then [s!"count\t{r.crossings}\t{L.total}"] else []) ++
  (swapFindings L).map (fun (s, j) => s!"swap\t{s}\t{j}") ++
  (minimumFindings L).map (fun s => s!"minimum\t{s}\t{L.beside s (L.slot s)}\t{least L s}") ++
  routeLines r W

def renderLayout (bytes : ByteArray) : List String × UInt32 :=
  let head := s!"format\t{layoutFormat}\t1"
  match JsonText.parse bytes >>= readLayoutRecord with
  | .error e => ([head, s!"record\trejected\t{e}"], 1)
  | .ok r =>
    if !wellFormedCheck r.diagram r.layered then (head :: refusals r, 1)
    else match r.drawing with
      | none => ([head, "refused\troute facts\tthe record does not say the direction of drawing (down) " ++
          "or the kind of each node (kinds)"], 1)
      | some W =>
        if !knobsCheck W then
          ([head, "refused\tknobs\ta knob of the record is outside the range that the engine accepts"], 1)
        else if wellRoutedCheck r.diagram r.layered W then (head :: layoutLines r W, 0)
        else ([head, "refused\troutes\ta route does not start on the edge of its first node and end on the edge of " ++
          "its second node, a state, at the recorded sides; or it has a run of length 0, a label box with no size, " ++
          "a side f away from a frame point, changes that are not its least; or the ends of a side are not in " ++
          "the order of their slots; or the record has two dots, a wrong count of lanes, a start line that does " ++
          "not leave the dot for an initial state, or not one box and one kind for each node"], 1)

end Talia.Ref
