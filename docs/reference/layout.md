# Diagram layout

Given a list of nodes and arrows, the layout engine computes the position of each box and the
route of each arrow. The request and response use tenths of a pixel, so `123` means 12.3 px.

The docs site calls `talia_layout` through [WebAssembly](wasm.md), and the `talia serve`
workbench calls `POST /api/layout`. Both use `src/view/diagram_layout.rs` and return identical
output for the same request. The HTML renderer in `talia view --out` uses a separate
implementation.

<!-- figure:LayoutAnatomyFigure -->

## A small example

This request draws an arrow from the initial state on the left to a second state on the right.

```text
v 2                  # the version of the request
dir R                # left to right
node 600 360 1 0     # state 0: 60 px by 36 px, an initial state
node 600 360 0 0     # state 1: 60 px by 36 px
edge 0 1 400 170     # arrow 0 from state 0 to state 1, label 40 px by 17 px
```

Remove the `#` comments before sending it.

## Input

Put one item on each line, starting with `v 2`. The engine rejects a missing or unsupported version
so a page using a different protocol gets an error instead of an incorrect diagram.

| Line | Meaning |
|---|---|
| `v 2` | The version of the request. The first line, and only there. |
| `route ROWS PORT LABEL STATE WRAP LANE TRACK CORNER WEIGHT` | The drawing's nine numbers (below). Optional, at most once. |
| `dir R` or `dir D` | Left to right, or top to bottom. Optional, at most once. |
| `max W` | Top to bottom: the most room across the flow (a phone's width), 100 to 100000. Optional, at most once. |
| `sep NODE DUMMY` | The room between two states, and between other items, across the flow, each 0 to 3200. Without it, a `route` line gives `ROWS` and half of it. Optional, at most once. |
| `node W H INITIAL ANY BORDER DOT` | A node: its width and height, each 0 to 100000, then four flags (below). |
| `edge FROM TO LW LH` | An arrow between two nodes, by their places among the `node` lines, with the size of its label, each 0 to 100000. |

The four flags of a `node` line are each `1` or `0` (missing is `0`):

- `INITIAL`: an initial state.
- `ANY`: the `any` box.
- `BORDER` marks a zero-size frame point where an arrow from "any state" begins.
- `DOT`: the start dot.

The engine widens or heightens each state perpendicular to the flow until its arrow endpoints fit
with `port` spacing.

If the engine cannot lay out the diagram correctly, it returns an error in this format.

```text
v 2
error LINE TEXT
```

`LINE` identifies the input line, or is `0` for a problem with the whole request. Both the docs site
and the workbench display the explanation in `TEXT`. The table lists the rejection conditions.

| Cause | Example |
|---|---|
| The version line | A missing or other version line. |
| Line form | A line that is none of the above. |
| Line form | A line with too few or too many numbers. |
| Line form | A number that is not a whole number, or a number outside its range. |
| Line form | A `route`, `dir`, `max` or `sep` line given twice. |
| Size | More than 1000 nodes or more than 3000 arrows. |
| Arrows | An arrow whose end is not a node. |
| Arrows | A second arrow between the same two nodes, a second self loop on a node included (the page sends one arrow for each pair, with all its label lines). |
| Arrows | An arrow that ends on a [frame point](#input) or on the start dot. |
| Arrows | A self loop on a frame point or on the start dot. |
| Arrows | A second arrow from one frame point (the page makes one frame point for each arrow from the frame). |
| Nodes | A node that is two kinds at once (a state, the `any` box, a frame point, the start dot). |
| Nodes | A second start dot. |

The largest diagram of a model in this repository has 30 nodes and 65 arrows (`tests/self/spill`).

The table gives the nine numbers, with the defaults that the site and the workbench send. The request carries them in
tenths, and the engine refuses a number outside its range.

| Number | Default | Range | Used by |
|---|---|---|---|
| rows | 46 | 8 to 320 | the engine: the room across the flow between two states, half of it between arrows |
| port | 16 | 8 to 36 | the engine: between two arrows on one side of a state. A state is at least (arrows on its busier side + 1) × port across the flow |
| label | 14 | 10 to 22 | the page: the type size of the labels, from which it measures each label |
| state | 17 | 12 to 26 | the page: the type size of the state names, from which it measures each state |
| wrap | 12 | 6 to 26 | the page: the most characters on one line of a label |
| lane | 9 | 4 to 24 | the engine: between two level runs, and between a run and a state |
| track | 14 | 4 to 30 | the engine: between two upright runs in one gap |
| corner | 7 | 0 to 16 | the page: the radius of a corner |
| weight | 1.5 | 0.8 to 3.5 | the page: the width of a line |

Multiply each default by 10 when writing the `route` line. The defaults use pixels except for `wrap`, which counts characters.

```text
route 460 160 140 170 120 90 140 70 15
```

In table order, `rows` 46 becomes `460`, `wrap` 12 becomes `120` and `weight` 1.5 becomes `15`.

## Output, version 2

```text
v 2
size W H CROSSINGS EXACT UNREPAIRED
node X0 Y0 X1 Y1
dot X Y
start N X Y ...
route K OUT STATE SLOT IN STATE SLOT RETURN LANE N X Y ...
track K CHANNEL TRACK
label K X0 Y0 X1 Y1
```

- `v 2`: the version. A page that reads another version stops with a message.
- `error LINE TEXT`: a refusal (above), after which no other line follows. `error 0 ...` about a point outside the
  drawing is not a refusal of the request but a fault of the engine, so report it with the request.
- The `size` line contains five numbers. `W` and `H` give the drawing dimensions, `CROSSINGS` counts
  crossings for the chosen layer order, and `EXACT` is `1` if that order minimizes crossings.
  `UNREPAIRED` counts pairs of runs left side by side after routing. This count is always 0 (see below).
- `node`: each input node's box, in the order of the input. A frame point's box is the point where its arrow starts.
  The start dot's box holds the ports of its arrows: 10 px by 10 px for one arrow, longer across the flow for more,
  and the pages draw it as a bar with round ends.
- `dot` and `start`: the start dot's centre, and the start arrow the engine made room for. They are written for a
  diagram with one initial state and no `DOT` node. With a `DOT` node, the dot is the centre of that node, and the start
  arrows are its `route` lines.
- The `route` line identifies arrow K by its position among the `edge` lines.
  Each endpoint gives the side (left, right, top, bottom or frame), state
  and position on that side. The side codes are `l`, `r`, `t`, `b` and `f`
  respectively. Only the start can lie on the frame. The remaining fields
  give the return flag (1 for a return), the lane below the drawing and
  the corner points. Segments run horizontally or vertically.
- `track`: for each change of lane of arrow K, in order: the gap (the slot before it, `-1` before the first layer) and
  its track in that gap.
- `label`: the label box of arrow K.

The page draws straight runs through the corner points, each corner rounded with the `corner` radius. An arrow that
starts on the frame gets its first run extended to the frame's edge, and the arrow of a group starts where it leaves
its group's frame: the page draws both frames.

## What the engine does

An arrow's route consists of straight segments between corners. The layout engine uses three
terms to describe the route.

- A *run* is one horizontal or vertical segment.
- A *return* is an arrow that the engine reversed to break a cycle. It points back against the
  flow in the finished drawing.
- A *lane* follows the direction of flow. In a left-to-right drawing, a horizontal run follows a
  lane and a vertical run changes lanes in a gap. Returns use lanes below the drawing, or to its
  right for top-to-bottom flow.

### Guarantees

- In a left-to-right layout, a return leaves the bottom of its state, travels back below the drawing
  and enters the target from the left. In a top-to-bottom layout, it leaves on the right, travels
  back along the right side and enters from above. A return whose span
  lies inside another's is on a lane nearer the drawing, and returns whose spans do not meet share a lane. Two returns
  whose spans interleave strictly cross once, while two whose spans share an end cross once or not at all, by the order of
  their tracks.
- For every other arrow, the engine changes lanes as few times as available space permits. Endpoints
  along each side follow the order of the adjacent items.
- Every accepted layout must report `unrepaired` as 0 in both `size` and the record. The
  [algorithm](#algorithm-details) separates runs that are too close and keeps each repaired pair
  apart. If the value exceeds 0, report the engine bug with the original request.
- The engine uses at least 4.5 px for both `lane` and `track`. It leaves at least `lane` plus 0.1 px
  between items in a layer so rounding cannot reduce the gap below `lane`.
- The room beside a state with a self loop holds the loop and its label at every `lane`.
- The output writer checks that every point lies inside the drawing, and if one does not, it answers `error 0` (a fault of
  the engine) instead of a wrong drawing.

### Algorithm details

- The engine first sets aside the arrows it reversed to remove cycles. It computes the layers, the
  order within each layer and the positions across the flow without those return arrows.
- If a strip across the drawing contains no state, label or arrow segment and exceeds the normal gap
  between states, the engine narrows it to that gap. This keeps disconnected parts close together,
  including a state whose only arrow comes from the frame. The labels follow the levels of their runs, so a
  drawn band can still be somewhat wider.
- The lanes start beyond every label of the drawing. A return's label sits above its lane, between the uprights of the
  deeper returns. When no gap there is as wide as the label, the engine widens a slot or a channel in the gap nearest
  the middle until it is.
- The tracks of a gap follow pairwise costs, which count crossings and runs that lie close to each other. When the one
  initial state is not in the first layer, the start arrow is a track of the gap before it.
- Two runs that lie too close are repaired in two stages:
  1. When two runs still lie side by side closer than 4.5 px, one of them moves inside its room, at most 3 times.
  2. A pair that is still too close then, which happens when the order rules of a gap form a loop (two arrows that
     swap levels, for example), gets room instead: one of its two changes of lane is drawn as two upright runs
     through a free level of the gap, the first on the gap's first track and the second on its last, and the gap
     widens to hold the two tracks. When no gap of the gap's levels is wide enough, the free level lies a lane beyond
     the outermost of them.
- The repair could stop only on a pair where neither run can be split (both already split, a start arrow or a
  return), and such a pair would be counted in `unrepaired` (see [What holds](#what-holds-and-how-it-is-checked) for the
  evidence that no request has reached it).
- The start dot grows across the flow so that the ports of its arrows lie inside it, `port` apart. A side where
  returns leave a state (and, top to bottom, its self loop) grows so that their ends are at least `lane` apart.

## What holds, and how it is checked

The engine makes the following layout guarantees for every accepted request.

- Every run is level or upright, on whole tenths.
- No arrow goes through a state, and no arrow goes through the label of another arrow.
- The ends of one side of a state do not cross in the gap beside it.
- Every arrow has a route and uses the exit and entry sides specified above for its direction.
- A return whose span lies inside another's is on a lane nearer the drawing.
- Two runs of different arrows never lie on one line, and two that run side by side are at least 4.5 px apart.
- The same request gives the same bytes.

The table shows how to check each guarantee. These checks are tests, not proofs.

| Requests | Where | Result |
| --- | --- | --- |
| 346 recorded requests of the site | `tests/fixtures/layout/inputs.txt`, Rust tests | Every property holds. |
| 300 random requests of every form that the engine accepts (see below) | Rust tests | Every property holds. |
| The failing requests of earlier readings | `tests/fixtures/layout/`, Rust tests | Every property holds. |
| 70 hostile requests | Rust tests | Each answered right or refused. |
| 20,000 random requests of the same kinds, and 7,500 of another generator | searches | None broke a property and none gave `error 0`. |
| 2,000,000 graphs aimed at a pair that the repair cannot split | a search | No request reached it, here or in the tests above. |

The random requests have up to 40 states of the pages' sizes, several initial states and the start dot, up to 25
frame points, self loops, many returns, arrows from several states into one, labels of one to eight lines, both
directions, and come with and without the `route`, `sep` and `max` lines.

The Lean library checks the record of each recorded request against these properties except one: the fewest changes
of lane. The record holds `least` (the least count of changes) but not the room of each item, so only a Rust test
checks that one.

## Time

The table gives the best of 3 runs of a release build for a single layout, using requests like
those sent by the docs pages.

| States, arrows | Time |
|---|---|
| 50, 100 | 0.002 s |
| 200, 400 | 0.013 s |
| 500, 1000 | 0.08 s |
| 1000, 2000 | 0.42 s |
| 1000, 3000 (the most a request may hold) | 1.35 s |

A layout stays under a second up to 1000 states and 2000 arrows. Most of the time is in the steps before the routing
(the order and the places across the flow).

## Record

The public `talia_layout` interface returns text. Tests and the Lean checker also read a JSON
record identified by `format` set to `"talia-layout-record"` and `version` set to 2.

To support older requests, the record writer accepts input without a version line. It skips
arrows whose destination nodes are missing and counts them in `dropped`. The remaining fields
describe how the drawing was constructed.

| Record fields | What they describe |
| --- | --- |
| `items`, `slots`, `crossings`, `exact` | Layout order excluding return arrows |
| `size`, `nodes`, `dot`, `start`, `lanes` | Drawing dimensions and placement |
| `unrepaired`, `repair_rounds`, `band_empty`, `rings`, `label_squeezed` | Routing and repair details |
| `knobs` | Nine numbers in tenths |
| `down` | `true` for top-to-bottom layout |
| `kinds` | Each node is a `"state"`, `"frame"` point or start `"dot"`. The `any` box counts as a state. |

The `arrows` array has one entry per `edge` line.

| Arrow fields | What to read |
| --- | --- |
| `from`, `to`, `reversed` | Endpoints and whether cycle removal reversed the edge |
| `items` | Chain through the slots, empty for a return |
| `out`, `in` | Each end's `side`, `state` and `slot` |
| `return`, `lane`, `loop`, `points`, `tracks`, `label` | Route and label |
| `changes`, `least` | Actual lane changes and the minimum the available room allows |
