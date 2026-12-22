# Layout inputs

`inputs.txt` holds the engine inputs (`src/view/diagram_layout.rs`) of the layouts that the site draws for every
model under `examples/`, `tests/` and `skills/` that `talia view --json` gives at least one machine: 474 layouts of
170 models, each machine left to right and top to bottom. Each block starts with a line `=== NAME` (the path of
the model with `_` for `/` and for `-` and without `.tal`, the machine, the direction, and `plain` or `dotted` for the input without
or with the start dot); the lines after it, up to the next such line, are the input. An input that several layouts sent is written once,
under the first name: 346 inputs.

The inputs were made by the site's own code (`fromView` in `site/lib/model-view.ts`, then `plan` in
`site/lib/diagram-layout.ts`), run outside the browser. Four of them hold an `edge` line that the engine cannot read
(a target that was not a state); the site no longer writes such a line, and these inputs keep it so that the
record's count `dropped` is tested.

`known-order.tsv` lists today's findings of `view::layout_order` on these inputs, one per line: the name of the
input, a tab, and the finding (`swap SLOT POSITION`, `minimum SLOT NOW LEAST`, `count RECORDED REBUILT`,
`dropped N`). The list may only shrink: the test fails on a finding that is not in the list and on one in the list
that is gone.

The inputs use 36 px states and omit the `route` line. The tests supply the
`v 2` header. `route-preferences.tsv` records crossings, lane changes and small steps.
`route-reference.jsonl` gives fixed inputs and the points the router must reproduce.

The smaller text fixtures isolate label collisions, arrows crossing states,
misplaced start ports and runs that pass too close together.

`wrong/` contains drawings the Lean checker must reject. `expected.tsv` gives the
diagnostic for each one. The tests use these records directly so a repaired
router can still be tested against the same failures.

`known-lean-route.tsv` lists the accepted route faults for the fixtures and the first
50 seeds of `tests/it/view/layout_random.rs`. A new fault or the disappearance of
a listed fault fails the test. The list is empty.

`hostile/` holds records that are wrong on purpose, each one change away from `clean.json`, and `expected.tsv` names
the exit code of `talia-ref --layout` for each and the line it must print. The first 20 are the records of the Lean
reading of the route properties, completed with the fields that the engine always writes (`changes`, `lanes`, the
nine knobs, slots in the order of the ports); the next 8 are aimed at fields that no predicate read before;
the last 2 are records of its second look: a loop drawn out and straight back, and an arrow that folds back over
its own run (`self-shared`).

What reads each field of the record:

| Field | Read by |
|---|---|
| `format`, `version` | the reader: a record of another format or version is rejected |
| `states`, `initial` | `Diagram`, `Closed`; `initial` also the start line in `WellRouted` |
| `arrows[].from`, `to` | `Diagram`, `Closed`, `ChainsEnd`, `WellRouted` |
| `arrows[].reversed`, `return` | `ReturnsFit`, and the order properties (forward arrows only) |
| `arrows[].items`, `items`, `slots` | `WellLayered`, `Represents`, the order properties, `slotOfState` |
| `arrows[].lane` | `ReturnsFit` (at least 1), `ReturnLanes`, `WellRouted` (against `lanes`) |
| `arrows[].loop` | `WellRouted` |
| `arrows[].points` | every route property (`SelfApart` among them), `WellRouted` (ends on their nodes, no run of length 0) |
| `arrows[].out`, `in`: `side`, `state` | `WellRouted`, `SidesByDirection`, `OrderedEnds` |
| `arrows[].out`, `in`: `slot` | `WellRouted` (`SlotsOrdered`) |
| `arrows[].tracks` | `OrderedEnds`, `span`, `splitJogs` |
| `arrows[].label` | `ClearOfLabels`, `LabelsClear`, `InsideDrawing`, `WellRouted` (a size) |
| `arrows[].least`, `changes` | `BendsAsLeast`; `WellRouted` (`changes` equal to `least`) |
| `crossings` | the reader: `count RECORDED REBUILT` when it differs from the order's count |
| `dropped` | the reader: printed as `dropped N` |
| `size` | `InsideDrawing` |
| `nodes` | `ClearOfStates`, `LabelsClear`, `InsideDrawing`, `WellRouted` |
| `dot`, `start` | `InsideDrawing`, every route property (the start line is a line), `WellRouted` |
| `lanes` | `WellRouted` |
| `unrepaired` | the reader: printed as `unrepaired N`, a fault in the tool tests |
| `knobs` | `KnobsFit` (all nine) |
| `down`, `kinds` | every route property; the reader refuses a record without them |
| `exact` | none: the engine's own flag that its order is the least over all slots; that is the hard problem, not checked |
| `repair_rounds`, `band_empty`, `rings`, `label_squeezed` | none: counters of the engine's work, not facts of the drawing |

`stacked-fallback-levels.txt` reaches the fallback of the free level of a split jog twice in one channel, and
`empty-band-rstage.txt` is the workbench's request for `tests/self/confirm_commit` `rstage`, which had an empty band of
883 px above a frame arrow before the band repair.
