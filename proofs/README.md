# Talia proofs

Start with [When to update a Lean proof](../docs/development/lean-proofs.md) to trace a rule
through the library and choose the checks for a change. The [shared definitions](Talia/Core.lean)
describe transition systems, jobs and their assumptions.

## Update semantics proof pilot

This proves a mathematical update rule, not the correctness of the Rust compiler. Keep that limit in mind when you interpret the results.

`Updates.lean` proves:

- Applying an update satisfies the written-cell and unwritten-cell equalities.
- Every state satisfying those equalities is exactly the result of the update.
- Omitted cells are preserved and empty updates are identity.
- A swap reads both old values, preserves the third cell, and is its own inverse.

The definitions permit arbitrary key/value types and total pure RHS functions.
Distinct targets are built into the representation. They do not model indexed
maps, guards, errors, parsing, type checking, TLA+ text, or execution traces.

### Run

Lean is pinned to `leanprover/lean4:v4.24.0` by `lean-toolchain`. With an existing
elan installation, run from this directory:

```sh
lean Updates.lean
```

The checked local installation is project-only, under ignored `.tools`. From the
repository root, run the proof and its deliberate false variants together:

```sh
python3 scripts/lean/check_lean.py --out artifacts/lean-updates
```

Use a new output directory. Pass `--lean /absolute/path/to/lean` for another
installation of the pinned version. The runner uses this directory as its working
directory so an elan proxy observes the pin.

For a project-only macOS ARM64 installation, download and extract the official
[Lean 4.24.0 archive](https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-darwin_aarch64.tar.zst)
under `.tools`, after verifying its SHA-256:

```text
17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf
```

This is the release asset's published SHA-256, verified before the local
extraction. Other platforms can use the pinned toolchain through
[elan](https://github.com/leanprover/elan). No global Lean installation, shell
profile change, or Mathlib dependency is required by this proof.

### Evidence and limits

The mutation checks remove preservation from the transition relation or turn the
swap into two sequential writes. The first breaks completeness and the second
breaks the swap theorems. The successful proof uses the standard `propext` and
`Quot.sound` axioms. Several theorems need neither.

The proof report (`proofs.json`) and the successful proof log (`Updates.log`) are local,
ignored artifacts under `artifacts/`; they are not in the repository. Failed mutation logs may contain Lean's `sorryAx` recovery
placeholder because the mutated proof has errors; those runs must fail and are
never accepted as proofs.

Formal definitions can still encode the wrong intent. Review them against the
contracts. Connecting this pilot to the actual compiler remains open; the separate
TLC conformance tests provide bounded evidence for emitted artifacts.

## Checking actual compiler output

`BooleanConformance.lean` applies the proved update definition to concrete Boolean
snapshots. After `validate_semantics.py --out artifacts/semantic-conformance` has
completed, run:

```sh
python3 scripts/lean/check_lean_conformance.py artifacts/semantic-conformance \
  --out artifacts/lean-conformance-run
```

The Python bridge reads actual TLC graph values, not the Python oracle's expected
edges. Lean's kernel-checked `decide` verifies 27 complete finite relations and 108
initial-state checks. Each relation covers all four `x/y` combinations with `z`
initially true. The bridge also checks the union of observed states and rejects a
certificate with missing edges. It recompiles the recorded source inputs and
requires identical emitted artifacts before accepting old graph evidence.

The output directory contains `conformance.json` and the generated certificate
`Observed.lean`. The report includes compiler source, grammar and lockfile hashes.
The bridge trusts TLC, DOT decoding, the mapping from source to plan and the
association between inputs and runs. The proof covers the finite relations above.

## Actual ISLE output: scalar-next validation

[translation/ScalarNext.lean](translation/ScalarNext.lean) proves a structural
validator sound for all source plans, target formulas and before/after states in
its scalar literal/reference IR.

```sh
python3 experiments/emitter/certify.py --out artifacts/scalar-next-proof
python3 experiments/emitter/check_pilot_graphs.py artifacts/scalar-next-proof \
  --out artifacts/scalar-next-graphs
```

Five actual translations receive all-state certificates. Three compiled faults
in ISLE rules/Rust helpers are rejected by Lean. The Boolean graph proof
is a separate bounded check. The scalar theorem does not prove parsing,
witness encoding or text printing; production compilation does not invoke it.

## Direct IR loading and optional compile-time certification

The direct scalar backend now serializes the
same target IR that it prints. [ScalarCertificate.lean](translation/ScalarCertificate.lean)
uses standard `FromJson` derivation and typed quotation, then kernel-checks the
packet shape and transition-equivalence certificate. `CheckScalar.lean` is a fixed
entry point; Python no longer reconstructs Lean terms from witness JSON.

`compile scalar ... --certify` invokes this gate before publishing output, and
normal scalar compilation requires no Lean executable. The Talia CLI exposes this check through
`talia compile --certify-translation` and `talia check --certify-translation`.
Certification rejects unsupported models as a whole. The conformance workflow
checks that certification succeeds and that faulty compilers are detected.

## The Talia library: one core, the rules on it

[Talia/Core.lean](Talia/Core.lean) defines one transition system and the jobs that a check
runs on it. Each rule is stated on it: the frame, the instance and the assert
rules (`scripts/lean/check_lean_talia.py`), view safety ([Talia/View/](Talia/View/),
`scripts/lean/check_lean_view.py`) and the fairness reference below
(`scripts/lean/check_lean_fairness.py`). `lake build` in this folder builds the library.

## The order of a diagram's layout (`Talia/View/Layout.lean`)

The layout engine (`src/view/diagram_layout*`) draws the state machine of one variable in slots: a layer of
states, then the gap after it, where a long arrow has a pass or its label. Its record
(`diagram_layout::record`, JSON with `"format": "talia-layout-record"`, version 2) holds the diagram, the items of
each slot in order, the items of each arrow, the count of crossings that the engine computed, and the count of
edge lines of the input that the engine could not read or whose ends are not states (`dropped`). The engine lays
out the machine without its returns, the arrows that its removal of cycles reversed; a return has no items and
runs back on a lane under the drawing. So the slots, the chains and the count of crossings are those of the
forward arrows, and the order properties below are stated on the forward arrows only.

What is stated, on Core's `LSys`:
- `Diagram`: the states, the initial states and the arrows; `Diagram.toLSys` is the labelled system whose steps
  are the arrows. `Closed`: every end of an arrow is a state. A box that a page adds, such as the frame for
  "any state", is a state of the diagram like any other.
- `Layered`: the items, the slots in order, the chain of items of each arrow, whether the engine reversed it,
  whether it is a return, and its lane.
- `WellFormed` (`Closed`, `WellLayered` and `Represents`): a record is well formed when every initial state and
  every end of an arrow is a state of the diagram; every item is in exactly one slot, and every number in a slot
  or in a chain is an item; each step of a chain goes from one slot to the next; there is one chain and one
  "reversed" flag for each arrow; the chain of a loop is empty, and the chain of any other arrow starts at the
  item of its first state and ends at the item of its second state (in the engine's direction); between its two
  ends a chain passes only through place holders and the label item of its own arrow; every state item names a
  state of the diagram, and no state has two items; every state of the diagram has an item; every label item
  names an arrow of the diagram and is in that arrow's chain; and every place holder and label item is in exactly
  one chain. For the returns (`ReturnsFit`): an arrow is marked as a return exactly when the engine reversed it and
  it is not a loop; a return has no chain, has a lane of at least 1, and goes back: the slot of its second state
  is before the slot of its first (`GoesBack`). So a record cannot hide a forward arrow from the check of its chain
  by marking it as a return. The chain conditions above are for the arrows that are not returns. The theorems
  `noItem_refused`, `throughState_refused`, `strangerState_refused`, `strangerLabel_refused`,
  `emptyLayout_refused`, `strangerReturn_refused`, `forwardAsReturn_refused` and `returnUnmarked_refused` show
  records that break it, and `withLabel_wellFormed` and `withReturn_wellFormed` records that keep it.
- `count up down segs`: the crossings of the segments between two neighbour slots, as a function of the two
  orders. `count_rename`: an injective renaming of the items does not change it.
- `NoRemovable`: no swap of two neighbours of a slot lowers the count of crossings on the two sides of that slot.
- `LeastSmall`: for each slot of at most 7 items, with the order of every other slot fixed, no order of that slot
  (`orders`, complete by `mem_orders`) has a lower count.
- Each with a checker and the theorem that it says yes exactly when the predicate holds:
  `closedCheck_iff`, `wellLayeredCheck_iff`, `representsCheck_iff`, `wellFormedCheck_iff`,
  `swapFindings_eq_nil_iff`, `minimumFindings_eq_nil_iff`.

"Minimum" here is the least count of ONE slot with the others fixed. It is NOT the least count over all slots at
once: that is the hard problem (NP-hard already for two layers), and the engine's own flag `exact` is not checked.
A slot of more than 7 items is not checked for the exact minimum at all.

The diagram is not yet tied to the model. `Diagram` is a free list of states and arrows: nothing relates it to
`View.Graph` or to a Talia model, so these theorems speak of a drawing against a diagram, not yet of Talia's view of
a model.

How Lean meets Rust: `talia-ref --layout RECORD` reads a record and prints the result of the checkers
(`Talia/Ref/LayoutRead.lean`). It refuses a record that is not well formed: it names the condition that failed,
prints no answer on the order, and exits 1. It reads version 2 only: a record of version 1 has no marks for the
returns, and the reader refuses it with that message. The theorems are proofs that the checkers mean the predicates. That the engine's
layouts pass is a test: `certificate::reference::tool_lean::layout` runs `talia-ref --layout` on the record of
every layout of `tests/fixtures/layout/inputs.txt` and asks the same answers as the Rust test
`view::layout_order`, which keeps today's findings in `tests/fixtures/layout/known-order.tsv`.

## The routes of a diagram's layout (`Talia/View/Route.lean`)

The engine draws every arrow as straight runs between corner points, in whole tenths of a px, and writes them in the
record: for each arrow its points, its two ends (side and state), its changes of lane (`tracks`), its label box and
its `least`; for the drawing the box of each node, the start arrow, the knob `lane` and `unrepaired`, the count of
pairs of runs that its repair left side by side. `Route.lean` stands on `Layout.lean`: it uses `Diagram`, `Layered`,
its `returns` and `lanes`, `stateItem` and `slotOfItem`, and adds the geometry, which the library did not have:
`Pt` (a pair of integers), `segs` (the runs of a route), `level`, `upright`, `Box`, `meets` (a run that goes inside a
box less a tenth on each side), `Side`, `Kind`, `Route` and `Drawing`.

What is stated, each as a predicate with a function that lists the faults and the theorem that the list is empty
exactly when the predicate holds:
- `Straight` (`slantedFindings_eq_nil_iff`): every run of every arrow and of the start arrow is level or upright.
- `ClearOfStates` (`stateFindings_eq_nil_iff`): no run meets the box of a state, and no run meets the box of the
  start dot unless its arrow starts at that dot (`Drawing.Blocks`; the dot is a bar that holds its ports when it has
  two or more arrows). A frame point's box is the 0 by 0 box at the start of its arrow and meets nothing. Probes:
  `throughDot_found`, `ownDot_ignored`, `throughFrame_ignored`.
- `ClearOfLabels` (`labelFindings_eq_nil_iff`): no run of an arrow meets the label box of another arrow.
- `Apart sp` (`nearFindings_eq_nil_iff`): two runs of two different lines that are both
  level or both upright and share a stretch are at least `sp.least` apart, in every record. The distance asked is
  45 tenths (4.5 px) for every pair, whatever the record's knobs say: `Spacing.least` is never below
  `distanceFloor`, the engine's stated floor (it counts `lane` and `track` below 4.5 px as 4.5 px), and the record
  does not say in which slot a run lies. Inside a slot the engine claims its `lane`, which can be more; that is not
  checked. Probe: `near_lowKnob`. The engine leaves no pair to its repair any
  more (`unrepaired` is 0 by construction), so the reader prints `unrepaired N` for a record where it is not 0, and
  the tool tests count that line as a fault of the engine.
- `NoSharedStretch` (`sharedFindings_eq_nil_iff`): no two runs of different lines lie on the same line along a
  stretch (`Close 1`: both level or both upright, a gap of 0, an overlap longer than 0). Unlike `Apart`, it is asked
  whatever `unrepaired` says: two arrows on each other are a wrong drawing in every case. Probes: `shared_found`,
  `shared_unrepaired`, `shared_not_near`. It found the engine's runs on one line in records whose repair had not
  finished (`wrong/arrows_on_one_line.json`); the engine was then repaired.
- `SelfApart` (`selfFindings_eq_nil_iff`): the same for the runs of ONE line. No two of its runs share a stretch of
  positive length: a run that folds back over its own route, or a loop drawn out and straight back, is reported
  (`self-shared`); two neighbour runs that meet at a corner, or a straight run cut in two, touch at one point and are
  allowed. Two runs of one line that are not neighbours keep the floor where they are parallel and overlap
  (`self-near`); the only exception is the pair of neighbour runs, which meets at a corner. The engine draws no two
  such runs of one line closer than 90 tenths in its 896 test records. Probes: `foldBack_found`,
  `loopOutAndBack_found`, `tightTurn_found`, `cornersAndCuts_clear`.
- `OrderedEnds` (`orderFindings_eq_nil_iff`): on each side of a state that faces the flow, the ends of the arrows
  (not loops) keep their order in the channel beside it: sorted by their place on the side, the place of the next
  turn in that channel does not go back. The end of a return that comes in is after every other end, in any order
  among the returns.
- `SidesByDirection` (`sideFindings_eq_nil_iff`), for both directions of drawing: a forward arrow leaves on the far
  side or from the frame and comes in on the near side; a return leaves at the bottom (top to bottom: on the right)
  and comes in on the near side; a loop leaves on the right and comes in at the top.
- `ReturnLanes` (`laneFindings_eq_nil_iff`): if the span of a return lies inside the span of another (a strict
  inclusion), its lane is lower. The span of a return is from twice the slot before its second state to twice the
  slot before its first state, plus one when it drops straight down from its state (`span`).
- `ReturnsCross` (`crossFindings_eq_nil_iff`): two returns whose spans interleave strictly cross exactly once; two
  returns whose spans are strictly apart or strictly nested do not cross. Spans that share an end, or are equal,
  get no claim: the order of the tracks in the shared channel decides, and the fixture layouts have both 0 and 1
  crossings there. This is checked on each record; it is not proved from `ReturnLanes`, which would need the places
  of the tracks in a channel, a fact of the router.
- `BendsAsLeast` (`bendFindings_eq_nil_iff`) says only that the drawing agrees with the engine's own number: each
  forward arrow that is not a loop changes lane in its drawing exactly `least` times plus its split jogs
  (`splitJogs`: two neighbour entries of `tracks` in one channel, which is one change of level drawn as two uprights
  through a free level; probe `splitJog_counted`). `least` is the engine's own count over the room of each item; the
  record does not hold that room, so that `least` is the true minimum is NOT stated here.
- `LabelsClear` (`labelBoxFindings_eq_nil_iff`): no label box overlaps the box of a state or another label box
  (open boxes: touching edges is no overlap). Probes: `labelOnState_found`, `labelOnLabel_found`, `labels_clear`.
  The record does not hold the text of a label: an arrow whose `label` is null is taken as an arrow with no label,
  and that an arrow with a text has a box cannot be asked.
- `InsideDrawing` (`insideFindings_eq_nil_iff`): the width and the height of the drawing are at most `sizeMax`
  (2,147,483,647 tenths, the engine's own limit for its output), and every node box, label box, point of a route or
  of the start arrow, and the start dot lie inside the drawing. Probes: `tooTall_found`, `pointOutside_found`,
  `inside_clear`. Without it the checker passed a record whose height was 500,000,007,460 tenths, which the engine
  itself refused with `error 0`.
- `WellRouted` (`wellRoutedCheck_iff`), which the reader refuses a record for: one box and one kind for each node,
  at most one start dot, and one route for each arrow, with:
  - the arrow's two node numbers on its ends, the second node a state (an arrow may start at a frame point or the
    start dot, never end there), and a loop mark that fits;
  - two or more points and no run of length 0;
  - its first point exactly on the edge of the box of its first node at the recorded side (`onSide`), and its last
    point exactly on the edge of the box of its second node at the recorded side; a self loop has both on its one
    state; side `f` exactly when the first node is a frame point, whose box is the 0 by 0 box at that point; the
    engine's records meet this with no tenth of slack (all 896 records of the tests);
  - `changes` equal to `least`, and a label box, when there is one, with a width and a height;
  - the ends of one side of a node with distinct `slot` numbers, and in the order of their slots their places across
    the flow do not go back (`SlotsOrdered`);
  - `lanes` equal to the highest lane of a return;
  - a start line only for a dot that the engine draws (no dot node): it begins `startGap` (70 tenths) from the dot
    point along the flow and ends on the near edge of an initial state.

  Probes: `airEnd_refused`, `repeatedPoint_refused`, `frameSide_refused`, `frameStart_fits`, `wideFrame_refused`,
  `twoDots_refused`, `flatLabel_refused`, `otherChanges_refused`, `wrongLanes_refused`, `slotsInOrder_fit`,
  `slotsAgainstPorts_refused`, `startFromDot_fits`, `startAway_refused`, `endInDot_refused`, `shortKinds_refused`,
  `badEnd_refused`.
- `KnobsFit` (`knobsCheck_iff`): each of the nine knobs lies in the range that the engine accepts (`knobRanges`,
  the ranges of `docs/reference/layout.md` in tenths); the reader refuses a record otherwise (`knobs_fit`,
  `laneKnobZero_refused`).

The probes `twoStates_clear`, `slanted_found`, `throughState_found`, `throughFrame_ignored`, `throughLabel_found`,
`near_found`, `near_unrepaired`, `crossedEnds_found`, `wrongSide_found`, `extraBend_found`, `lanes_found`,
`crossings_found` and `badEnd_refused` show each check find its fault on a small drawing and find nothing on a clean
one. `scripts/lean/check_lean_view.py` has one false variant for each property.

`talia-ref --layout` prints the faults of each route property after the order (`slanted`, `through-state`,
`through-dot`, `shared`, `self-shared`, `self-near`, `through-label`, `label-on-state`, `label-on-label`, `near`, `order`, `sides`, `bends`, `lanes`, `crossings`, `outside`, `unrepaired`). It refuses a record whose
routes are not `WellRouted`, a record whose knobs are not `KnobsFit`, and a record that does not say the direction of drawing (`down`) and the kind of each
node (`kinds`). The tool test `certificate::reference::tool_lean::layout` runs it on the record of every input of
`tests/fixtures/layout/inputs.txt` and asks no route fault other than those of
`tests/fixtures/layout/known-lean-route.tsv`, which may only shrink and is empty today. Other tool tests run
it on the records of the first 50 inputs of the Rust random test (`view::layout_random`, about 17 s), on the repaired
layout of `tests/fixtures/layout/label-through-return.txt` (no fault) and on the same record with one return's label
moved onto another return (`through-label`), and change one fact of a record at a time and ask the matching fault.
`tests/fixtures/layout/wrong/` holds records of real wrong drawings of the engine, from the reading of its routes; a
tool test asks the fault line of each (`through-state`, `near`, `outside`, `shared`).

The order checks compute the two gaps of a slot once for all the orders that they try (`Layered.besideIn`, equal to
`beside` by `Layered.beside_eq`); before, each try computed them again, and the largest random record took 21 s in
place of 8 s.

Every route property is checked on the engine's records by tests: the record of every fixture input, of 50 random
inputs, the changed records and the known wrong drawings. No theorem says that the router always meets them.

Not stated: that the diagram is the view of a model (above); that `least` is minimal; the preferences (crossings
drawn, changes of lane, small steps), which `tests/fixtures/layout/route-preferences.tsv` records; that the same
input gives the same bytes, which is a Rust test.

## Fairness reference

[Talia/Fairness.lean](Talia/Fairness.lean) is a second judge for the fairness
matrix, so TLC is not the only one. It reads no Talia code. It stands on the core of the
library below (`Sys.Run`, `WF`, `SF`, `TemporalJob`). It defines a plain graph,
`WF_v(A)` and `SF_v(A)` on infinite behaviors, the temporal forms of the matrix, and
an executable checker. An action is enabled in a state when an edge with its label,
and a change of the frame, leaves that state. A step is a pair of states, so a guard
on the path counts, and another path with the same effect counts too. Stuttering is
allowed.

The file proves:

- `lasso_run_iff`, `lasso_clause_iff`, `lasso_goal_iff`: the decision on a lasso is
  equal to the definition on the infinite behavior of that lasso.
- `check_holds_sound`: if `check` returns `holds`, each fair infinite run satisfies
  the goal. This covers all behaviors, not only lassos.
- `check_counterexample_sound`: if `check` returns `counterexample l`, then `l` is a
  run, it satisfies all clauses, and it violates the goal.
- `check_agrees_on_lassos`: the two results above, stated on the lasso decision.
- `clauseOf_enabled_iff`: an action is enabled exactly when one of its steps leaves
  the state.
- `gated_strong_holds`, `gated_weak_fails`: the verdicts for one outer guard model.
  The kernel computes these two. All other cases run in the Lean interpreter, so
  they also trust the interpreter.

The file does not prove:

- That `check` never returns `internal`. That result means that the witness builder
  gave a lasso that the decision does not accept. It is never read as a verdict. The
  runner fails if a listed case gives it.
- That the graphs in `Cases.lean` and `Symmetry.lean` are the graphs of the Talia
  models. A person wrote them from the sources and the axes.
- Anything about the Rust code, TLC or Z3. It checks only the listed cases.
- That a quotient is sound. `Symmetry.lean` only compares verdicts on listed cases.

[Talia/Fairness/Cases.lean](Talia/Fairness/Cases.lean) writes each matrix case as a graph, from the
axes and from models read by hand. No graph, enabled set or verdict comes from a Talia
engine. It compares the verdict of `check` with the hand verdicts of the matrix.
[Talia/Fairness/Symmetry.lean](Talia/Fairness/Symmetry.lean) takes a graph plus a permutation group,
and compares the unreduced verdict with the verdict of the graph rebuilt from the
annotated quotient. It also shows where a plain orbit graph gives the wrong verdict.

The runner also requires each deliberate false variant to fail, and it keeps
`tests/fixtures/fair_matrix/lean_verdicts.txt` current. The matrix test reads that table.
From the repository root:

```sh
python3 scripts/lean/check_lean_fairness.py --lean /absolute/path/to/lean
```

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
They use no `sorry`, `admit`, added axiom or `native_decide`.

## Emitter rules

[emitter/](emitter/) proves that the TLA+ emitter rules keep the result of
TLC: under its side condition, the left and the right form of a rule give the same value or
the same failure.

- `Semantics.lean` is a model of TLC 1.7.4 evaluation, with failures and TLC's order of
  evaluation. Each clause cites the Java line. Its header lists the limits of the model.
- `Lemmas.lean` proves that evaluation reads only free names, and that a lazy name is its
  expression put in place.
- `Rules/Checks.lean` (R12, R13, `TaliaTypeOK`, the subset and fixed-key rules),
  `Rules/Facts.lean` (R10, R8), `Rules/Maps.lean` (R11), `Rules/Simplify.lean` (R7, R9,
  R14, R1, R6, R15) and `Rules/Membership.lean` (R3a to R3g) hold one theorem per rule.
- `Rules/Examples.lean` shows, for each rule it can, 2 different results when the side
  condition is false. `Rules/Axioms.lean` prints the axioms of each theorem.

From the repository root:

```sh
python3 scripts/lean/check_lean_emitter_rules.py --lean /absolute/path/to/lean \
  --java "$TALIA_JAVA" --jar "$TALIA_TLC_JAR" --out artifacts/lean-emitter
```

It builds each file with warnings as errors, checks the axioms, requires each false variant
to fail, and compares the model with TLC on the values of `tests/tla-rules/*.json`. Without
`--java` and `--jar` it skips the comparison. The proofs use only `propext`,
`Classical.choice` and `Quot.sound`.

## The Search files (`Talia/Search/`)

These files prove the algorithms of their specifications, not the Rust code (each header says
so). `SlotBloom.lean` models a filter that is partly built. Its filter core (the block `hi * S / 2^64`,
bits chosen from `lo`, a query that answers "maybe" when every bit is set) is what the opt-in
`src/explore/seen_filter.rs` builds, but that match is not proved. The per-slot run lookup, the
offset table and the OR merge are not built, and the Rust check that a "no" holds only where a
sealed run catalog covers the runs is not in the model.

### `ErrorStop.lean`: the stop at a run-time error under `--deterministic`

**The rule of the Rust code.**

- A level has one stop place: the earliest, in discovery order, of the event places that stop the search. These
  are a run-time error and, with `--stop-at-first`, a violation, a deadlock that is not allowed or a reach
  witness. With `--max-states`, the place is that of the first state over the limit.
- Everything before that place is complete, and the event at the place is reported.
- Nothing after it exists: an error after it is never named, and the counts of states and of transitions both end
  there.
- The initial states are one set, built and stored whole before their checks run. A violation of an initial state
  under `--stop-at-first` therefore keeps every initial state, as one worker without `--deterministic` does.
  `--max-states` counts states as they are stored, so it cuts the initial states at the limit.

This section is the description of `ErrorStop.lean`. The file has no header comment, because new files get no
comments (the comment ratchet of `scripts/ci/check_comments.ts`).

**What it states, and on which definitions.** It imports `DiscoveryOrder.lean`, which imports `Core.lean`.

- It uses these definitions of `DiscoveryOrder.lean`: `Cand`, `Cand.key`, `levelCands`, `IsWinner`, `nextLevel`,
  `sortCands`, `Distinct`, `deg` and `initDet`.
- It adds: `Fail`, `Failures`, `failOf`, `failing`, `errPlace`, `keyLt`, `beforePlace`, `cutCands`, `cutDeg`,
  `runE`, `runP`, `PartialArrival`, `oneWorker`, `keptRecords`, `initOne`, `initJoin` and `InitAgrees`.
- The level is one level of the discovery-order search, in which an expansion or the check of a new state fails
  at run time.
- The place of an error is a key in discovery order:
  - an expansion error has the key of its source and transition;
  - a check error has the key of the winner of its state (the smallest key that reaches the state, `IsWinner`),
    plus one transition.
- The smallest place wins (`errPlace`).
- The run `runP` keeps every candidate before the place and the failing one, and counts their transitions. It
  keeps nothing after the place.

**The main theorem.** `runP_eq_oneWorker`: take any arrival at each level that holds every candidate before the
place and the failing candidate, in any order, with any part of the candidates after the place. The levels, the
transition count, the kept check records and the named error then equal those of one worker. Without an error,
the arrival is any order of all candidates. `runE_eq_oneWorker`, the earlier statement for complete arrivals, is a
corollary.

**A property violation and an error in the same level.** Without `--stop-at-first`, a violation does not stop the
search, and the file covers it:

- `violation_before_error_kept_cut`: a violating state whose candidate lies before the place stays in the result
  of the cut-short run.
- `cut_only_before_place`: nothing after the place is kept at the level of the error.
- `cli.md` promises that the results found before the stop stay.

**The initial states.** `initOne` checks the initial states in their order up to the first failure. `initJoin`
joins the results of chunks.

- `initJoin_eq`: when each chunk before the first failing chunk is checked whole, and the failing chunk up to its
  failure, the join equals one thread, whatever the chunks after it did.
- `initJoin_initDet` states it on the initial level of `DiscoveryOrder.lean`.
- `initOne_prefix` and `initOne_failure` say what is kept: the states before the failure, all passing, and the
  failing one.
- In the Rust, a constraint that fails at run time and a check that fails at run time are both an initial error;
  Lean has the one predicate `F.check`.

**What it does not cover.**

- A seen set that moves to disk in the middle of a level (`seen_disk.pending_stop()` makes the workers leave the
  loop at a join inside the level). The tests and the map move it only at the end of level 0, or at the start.
- A run-time error from a fairness condition, or any error after the search (the liveness phase). The file speaks
  only of the expansion and of the check of new states and of the initial states.
- A stop by a violation under `--stop-at-first`, or by `--max-states`, also beside an error. The Rust uses the one
  stop place above: `Cut::first` in `cut_level` and `cut_empty_level`, and `drop_error_after` for an error after
  it. `runP` knows only errors.
  - Lean needs a third kind of failure, a violation kept at its place like a check.
  - It also needs a limit place, at the N-th new state in discovery order.
  - The tests are `native::seen_disk::stop_place::*`.
- The per-site counts (`transitions_by_site`) of the source at the place: they count that whole source. Cutting
  them inside a source needs the sites of each transition, which the evaluator does not keep.
- That the Rust code builds these definitions. The tests below are the link.
- A stop by the clock or by Ctrl-C (`should_stop()`): such a run is outside the promise of `--deterministic`.

**The link between the proof and the code: the tests.**

- In the third column, **(hooks)** marks a test that runs only in a build with `--features test-hooks`.
- The join lists of `scripts/testing/select_tests.ts` build with that feature, and their filter selects
  `native::seen_disk::error_stops::*`. So does `just test-release`, and `just test-hooks-only` beside `just test-default`.
  A plain `cargo test` does not.

| Hypothesis | Where the Rust code establishes it | The test that fails when it does not |
|---|---|---|
| The arrival holds every candidate before the place (`PartialArrival`, last part) | the workers do not stop at an error: `fail_at` records the place, and `past_error_place` stops only a source at or after it (`error_place.rs`, `worker_expand.rs`, `worker_levels.rs`) | `native::seen_disk::error_stops::a_source_before_the_error_is_finished_while_it_waits` (hooks): the held source must be released by the place, not by the 5 s limit |
| The same, on the sorted route | `fail_at` does not stop the workers there either (`places_errors`) | `native::seen_disk::error_stops::a_source_before_the_place_is_finished_on_the_sorted_route` (hooks): released by the place |
| A check fails at the winner of its state (`failOf` uses `IsWinner`) | `place_check_errors_at_winners` moves the place to the smallest key at the end of the level (`error_place.rs`, called by `cut_level`); on the sorted and disk routes the check runs at publication in key order | `native::seen_disk::error_stops::a_check_error_has_the_place_of_the_smallest_source_that_reaches_the_state` (hooks): source 6 claims first; released by the place |
| Nothing after the place is counted (`cutCands`, `cutDeg`) | `cut_level` and `recount` (`renumber_cut.rs`) | `native::seen_disk::error_stops::the_counts_at_a_run_time_error_follow_the_definition` |
| On the disk route and the sorted route, publication stops at the place and the counts are cut there | `publish_late` stops at `past_publish_place`; `cut_published_level` cuts at the level end (`seen_late.rs`, `error_place.rs`, `seen_disk.rs`) | `native::seen_disk::error_stops::sources_after_the_place_are_not_counted_on_the_disk_route` (hooks): the failing source is held until the 5 s limit, and more than 2,501 sources must have been expanded; `the_counts_at_a_run_time_error_follow_the_definition` |
| A violation before the place stays and one after it is absent (`violation_before_error_kept_cut`, `cut_only_before_place`) | the same cuts, which keep the records before the place (`retain_records`) | `native::seen_disk::error_stops::a_violation_before_the_place_stays_and_one_after_it_is_absent`: the route in memory, the sorted route, a memory limit of 64 MB, and 5,001 sources on disk |
| Every chunk of initial states before the failing one is checked whole (`InitAgrees`) | `check_range` in `worker_initial_placed.rs` stops only at an index after the smallest error found | `native::seen_disk::error_stops::the_first_initial_error_wins_when_a_later_chunk_fails_first` (hooks): released by the place |
| One stop place for a level: the earliest of an error, a stopping violation and the first state over the limit (not in Lean) | `Cut::first` and `drop_error_after`; publication stops at the stop key and at the limit (`seen_late.rs`, `renumber_cut.rs`, `error_place.rs`) | `native::seen_disk::stop_place::the_first_stop_place_of_a_level_ends_the_states_and_the_transitions`, `a_violation_before_an_error_stops_a_wide_level_on_the_disk_route` |
| The ordered route (`--disable-opt seen-disk`): every candidate before the stop place arrives, in discovery order, and a check fails at the winner of its state | `ordered_publish::publish` publishes the candidates of a batch in their order (sources by ID, transitions in order), checks each new state when it stores it (`ordered_checks::apply`), and applies the end of each source (`search_level::close_source`) when publication passes it | `native::seen_disk::ordered_route::the_ordered_route_gives_the_default_output_at_every_error_and_stop`, `the_work_before_an_expansion_error_is_kept_on_both_routes` |
| The smallest place wins (`errPlace`) | `place_error` keeps the error with the smallest place | `native::seen_disk::error_stops::a_run_time_error_gives_the_one_worker_output_at_every_worker_count` (`error_two_checks.tal`, and `error_symmetric.tal` for the symmetric route) |

`scripts/lean/check_lean_search.py` checks the proofs, and three of its nine false variants are of `ErrorStop.lean`:

- the place taken as the first failing candidate to arrive;
- an arrival that may miss a candidate before the place;
- a chunk of initial states before the failing one that stops early.

It reads no Rust, so it cannot see whether the Rust rule and the Lean rule differ. Only the tests above can. The
Lean unit of the join compiles `ErrorStop.lean` (`lake build`), but it does not run `check_lean_search.py`.
