# ewd998 port notes

Native checks (`talia check ENTRY --max-millis 15000`):

- `model.tal` finishes with 4,097 states, and all properties hold.
- `mc_ewd998_small.tal` finishes with 1,520,618 states, and all properties hold.
- `ewd998_pcal.tal` finishes with 321,370 states, and all properties hold.
- `mc_ewd998_chan_id.tal` finishes with 14 states. Talia does not prove the view of this entry safe
  (item 14), so each result is "conditional on an unverified view" and the run exits 1 unless
  `--unverified-view` is given.
- `mc_ewd998.tal`, `mc_ewd998_chan.tal`, `ewd998_chan_id_export.tal` and `ewd998_chan_id_shiviz.tal` are stopped
  by the time limit and give no full count.
- `mc_smoke_ewd998.tal` is stopped by the time limit too. It reports `td` as a Counterexample before the stop
  (item 13).

Entries (one per model-bearing group of `.cfg` files; `validate` passes for each):

| Entry | Models (scenario) | Module(s) it instantiates |
| --- | --- | --- |
| `model.tal` | AsyncTerminationDetection.cfg (`async_termination_detection`) | `async_termination_detection.tal` |
| `mc_ewd998.tal` | EWD998.cfg (`ewd998`) | `ewd998.tal` |
| `mc_ewd998_small.tal` | EWD998Small.cfg (`ewd998_small`) | `ewd998.tal` |
| `mc_ewd998_chan.tal` | EWD998Chan.cfg (`ewd998_chan`) | `ewd998_chan.tal` |
| `mc_ewd998_chan_id.tal` | EWD998ChanID.cfg (`ewd998_chan_id`) | `ewd998_chan_id.tal` |
| `ewd998_chan_id_export.tal` | EWD998ChanID_export.cfg (`ewd998_chan_id_export`) | `ewd998_chan_id.tal` |
| `ewd998_chan_id_shiviz.tal` | EWD998ChanID_shiviz.cfg (`ewd998_chan_id_shiviz`) | `ewd998_chan_id.tal` |
| `ewd998_pcal.tal` | EWD998PCal.cfg (`ewd998_pcal`) | none (the model is in the file) |
| `mc_smoke_ewd998.tal` | SmokeEWD998.cfg (`smoke_ewd998`) | `ewd998.tal` |

The `*.tal` files without an entry row are modules (`async_termination_detection.tal`,
`ewd998.tal`, `ewd998_chan.tal`, `ewd998_chan_id.tal`). A module has no scenario, so `validate`
needs one of the entries. Like the allocator and MisraReachability ports, a module is
instantiated with `inst` and a refinement target is a mapped `inst`.

Not ported: EWD998ChanTrace.cfg and SmokeEWD998_SC.cfg (see the end).

## Deliberate differences

1. **TLC state constraints are `constraint` clauses.** Each module declares its
   StateConstraint as `pub derived state_constraint`, and each entry whose cfg has the
   CONSTRAINT names it (`constraint ewd.state_constraint`). As in TLC, the checker checks a state
   that fails the constraint but does not expand it. The refinement targets have no constraint.
   - AsyncTerminationDetection.tla line 80 `\A n \in Node : pending[n] <= 3`.
   - EWD998.tla lines 120-122 `counter[i] <= 3 /\ pending[i] <= 3` and `token.q <= 9`.
   - EWD998Chan.tla lines 151-157 `NumberOfMsg(inbox[i]) < 3 /\ counter[i] <= 3`.
   - EWD998ChanID.tla line 259 `EWD998ChanStateConstraint == EWD998Chan!StateConstraint`
     (the other cfgs of this module have no constraint).
   - EWD998PCal.tla lines 167-168 `counter[i] < 3` (`derived state_constraint` in
     `ewd998_pcal.tal`).
2. **`CHECK_DEADLOCK FALSE` is `allow Deadlock`** (EWD998.cfg, EWD998Small.cfg, EWD998Chan.cfg,
   EWD998ChanID*.cfg, SmokeEWD998.cfg). AsyncTerminationDetection.cfg and EWD998PCal.cfg do not
   set it, so deadlock stays checked there.
3. **Properties are per entry file.** A spec runs every property of its entry file, so the
   `.cfg` property lists become separate entries: EWD998Small.cfg has its `PROPERTIES` commented
   out, so `mc_ewd998_small.tal` has only the three invariants and no refinement, while
   `mc_ewd998.tal` has `Liveness` and `TDSpec`.
4. **Refinement properties are `refines`.** `TDSpec == TD!Spec` is `refines td` (mc_ewd998.tal,
   mc_smoke_ewd998.tal). `EWD998Spec == EWD998!Spec` is `refines abstract.main`
   (mc_ewd998_chan.tal). EWD998PCal's `EWD998Spec == EWD998!Init /\ [][EWD998!Next]_EWD998!vars`
   has no fairness, so it is `refines abstract.safety`, a second spec of `ewd998.tal` with no
   `fair` clause. `EWD998ChanSpec` is `refines chan.main` (mc_ewd998_chan_id.tal). A refinement
   target must be a mapped `inst` of the entry file, so `EWD998.tla`'s own `TD == INSTANCE` is
   declared again in each entry that checks `TDSpec`.
5. **`EWD998Safe` and `EWD998Live` of EWD998ChanID** (`EWD998Chan!EWD998!TD!Safe` and `!Live`,
   EWD998ChanID.tla lines 267-268) are `td.safe` and a temporal property over `td.terminated`
   and `td.termination_detected`, with `td` the AsyncTerminationDetection instance mapped
   directly from the identifier model (`active` and `pending` through `nat2node`, and the
   position-0 formula of `terminationDetected`). The port does not map through the intermediate instance
   `EWD998Chan!EWD998` (a mapped instance reading another mapped instance). The composed
   `terminationDetected` is the one of `ewd998_chan_id.tal` written with positions, equal to
   `EWD998!terminationDetected` because there is exactly one token.
6. **Colors are strings, the record `token` is three states, a Chan message is a tuple.**
   A small mapped instance of a module that declares a type checks (`talia check`: `a.main holds`).
   The port keeps its form: `ewd998.tal` and
   `ewd998_chan.tal`, both refinement targets, declare no type:
   - `Color == {"white", "black"}` stays the strings of the TLA+;
   - `token \in [pos, q, color]` (EWD998.tla line 18) is the states `token_pos`, `token_q`,
     `token_color` (a bijection on the state space);
   - EWD998Chan's `Message` (EWD998Chan.tla lines 24-26) is the tuple `(type, q, color)`:
     `("tok", q, color)` and the payload `[type |-> "pl"]` as `("pl", 0, "")`. The padding
     `0, ""` is the only value the payload ever has.
   `ewd998_pcal.tal` uses the same tuple for its bags. `ewd998_chan_id.tal` is not a target and
   declares `NodeId` and the message type `Message` (with `src` and `vc`).
7. **`FoldFunctionOnSet(+, 0, f, S)` uses the builtin `map.sum_on(f, S)` in
   `ewd998.tal`**. The native engine sums the selected map values in a loop. The generated TLA+
   calls `FoldFunctionOnSet` and includes a standalone `Functions` support module.
   The generated module is named `Functions`, as upstream, so the supplied CommunityModules jar
   can use its Java fold. With no CommunityModules jar, the same generated
   function retains its standalone TLA+ implementation.
   Missing keys are lookup errors. The previous local recursive function and its
   decreases checks are gone. A mapped instance of a module whose file uses `talia:functions` compiles and checks in a small
   regression and in the full EWD998Chan port with `functions.sum_on`.
8. **Token selection in the refinement mapping.** `mc_ewd998_chan.tal` now uses
   direct picks for the unique token owner and slot, then reads q and color.
   This matches the original tpos/token operators and removes the 3*N*N value
   scan and its artificial bound. `mc_ewd998_chan.tal` compiles and checks with these picks.

   **The EWD998PCal mapping still uses counting**
   (EWD998Chan.tla lines 164-170 `tpos`, `token`; EWD998PCal.tla lines 141-147). Earlier, a `pick` or a
   state-reading call inside a mapped value failed with `... is ambiguous: the prime also
   applies to ...`. With exactly one token message (EWD998Chan's `TypeOK`, lines 36-42):
   - `token.pos` is the number of nodes `p` such that some node after `p` holds the token;
   - `token.q` is `#{l in 0..B : q > l} - #{l in 1..B : q <= -l}` with `B = 3*N*N`, which is
     exact for `|q| <= B`. Under the constraint every counter is between `-3*(N-1)` and `3`
     (the counters sum to the number of in-flight payload messages, which is at least 0), and
     `q` sums at most `N-1` counters, so `B` covers every reachable `q`. In TLA+ `q` is
     unbounded. With a larger `counter` bound the mapping would need a larger `B`.
   - `token.color` is `"black"` exactly when some token message is black.
9. **Ring and node numbering of EWD998ChanID** (lines 33-47). `Initiator` is `pick node`.
   `RingOfNodes == CHOOSE r \in [Node -> Node] : IsSimpleCycle(Node, r)` is `pick` over the
   functions that send each node to the next one of a permutation of `Node` (the simple
   cycles are exactly these functions), with `assume ring_is_simple_cycle` using
   `graphs.is_simple_cycle`. The element picked can differ from TLC's `CHOOSE`, but the cycles
   are isomorphic, so the reachable state space has the same size. `nat2node` is the
   predecessor chain from the initiator written as `cycle[(N - i) % N]`, with `assume
   nat2node_definition` stating the TLA+ recursion. `node2nat` is `functions.inverse`.
10. **Init variants.** EWD998ChanID_export.cfg and EWD998ChanID_shiviz.cfg replace `Init` by
    the `MCInit` of their modules, and SmokeEWD998.cfg by `SmokeInit`. A module has one `init`,
    so `ewd998_chan_id.tal` has `param init_kind` ("default", "export", "shiviz") and
    `ewd998.tal` has `param init_kind` ("default", "smoke"). The entry passes `init_kind` to `inst`.
11. **Message index, vector clocks and `Merge`.** Inbox indexes are zero-based (`1..Len(inbox)`
    becomes `0..(size - 1)`). `Merge(n, r, l)` is written inline in each action (the port keeps the inline form; see "Shapes that the port avoids"). `clock'[n][n] = @ + 1` is
    the map update `{..clock[x], x: clock[x][x] + 1}`.
12. **`RecvMsg`/`SendMsg` choices.** `\E j \in Node \ {i}` is `choose j in nodes - {i}`.
    For `N = 1` the set is empty and the action is disabled, as in TLA+.
13. **SmokeEWD998.** `RandomSubset(k, S)` (SmokeEWD998.tla lines 23-27) is the whole set `S`. The
    second disjunct of `SmokeInit` enumerates every `pending \in [Node -> 0..(N-1)]`,
    `counter \in [Node -> -(N-1)..(N-1)]`, `active`, `color` and `token`, restricted by
    `Inv!P0`. This is a superset of any random sample. The model has no state constraint, so
    its reachable state space is unbounded, as in TLC (which runs it in simulation mode).
    `ASSUME TLCGet("config").mode \in {"generate", "simulate"}` (line 5), `StopAfter`
    (lines 33-38), `BF` and `PN` (lines 40-46) are TLC run control and have no source form.
    `refines td` does not hold for this model. `async_termination_detection.tal` starts with `pending` 0 at every
    node, and the second disjunct has initial states with `pending` above 0. `talia check mc_smoke_ewd998.tal
    --max-millis 15000` reports a Counterexample for `td` whose trace is one such initial state. With
    `constraint ewd.state_constraint` added to `spec main` and `n = 2` the space is finite, and `--engine parity`
    gives 9,052 states on both engines and the same Counterexample for `td`.
14. **EWD998ChanID.cfg `VIEW View`** (lines 271-273, `<<active, color, counter,
    EWD998ChanInbox, passes>>`) is `derived view` in `mc_ewd998_chan_id.tal`, named by `view`:
    the state without the vector clocks, and the inboxes without `vc` and `src`. Talia's rule
    accepts only a tuple or a record of state variables as a safe view, so it does not prove this view
    safe. Each result of that entry is conditional, and `talia check` exits 1 without `--unverified-view`.

## Not covered

- **EWD998ChanTrace.cfg.** EWD998ChanTrace.tla reads `EWD998ChanTrace.ndjson`
  (`ndJsonDeserialize`, line 13), orders it with `CausalOrder` over vector clocks (line 24),
  and constrains each step by `TLCGet("level")` and the log line (`TraceNextConstraint`,
  `TraceView`, `ACTION_CONSTRAINT`, `POSTCONDITION TraceAccepted`). Talia has no file input, no
  level and no postcondition. The checked module it extends, EWD998Chan, is ported in full.
- **SmokeEWD998_SC.cfg.** The `.cfg` is empty and SmokeEWD998_SC.tla (lines 1-34) forks nested
  TLC processes and writes a CSV (`IOEnvExec`, `CSVWrite`), and it has no state machine.
- **EWD998ChanID_export.cfg `INVARIANT PostInv`** (EWD998ChanID_export.tla lines 30-57):
  `RealInv` is `terminationDetected => TLCGet("level") < 23` and `PostInv` posts the trace with
  `IOExecTemplate`. `TLCGet("level")`, `Print` and `Trace` have no source form. The scenario
  keeps `Init <- MCInit` and `Spec`, with no property, and no constraint (unbounded).
- **EWD998ChanID_shiviz.cfg `INVARIANT Inv`** (EWD998ChanID_shiviz.tla line 50,
  `TLCGet("level") < 666`) and `ALIAS Alias` (lines 64-83). `TLCGet("level")` has no source form,
  and `Alias` is a display-only record.
- **EWD998PCal.cfg `ALIAS Alias`** (EWD998PCal.tla lines 157-165): a display-only record.
- **Not checked by any `.cfg`:** the `THEOREM` statements, the proof modules, and the
  Apalache-oriented definitions `IndInv`, `QuiescenceAsActionInv`, `QuiescenceAsTraceInv`,
  `StableActionInvariant` and `NextOrUnchanged` of AsyncTerminationDetection.tla, and `Folds.tla`
  and `Utils.tla` (their `IsSimpleCycle` is `graphs.is_simple_cycle`).

## Shapes that the port avoids

- A function whose signature uses a type declared in a used or instantiated module (for example
  `fn is_a(v: Kind) -> Bool { v == A }` in a file loaded with `use`), and a function that returns such a type,
  check in a small file (`talia check`: "2 states", the invariant holds). The port declares no such functions.
- A mapped `inst` of a module that declares a type checks in a small file (item 6). A mapped `inst` of a module
  whose file uses `talia:functions` checks too (item 7).
- A mapped value that contains `pick` over state, or a derived value that reads state, compiles in
  `mc_ewd998_chan.tal` (item 8).
- A binder name in a mapped value that is also used inside the abstract module fails with
  `duplicate local binding`, so the mapped values use binder names that the modules do not use
  (`owner`, `before`, `holder`, `level`, `ring_pos`).
- A mapped instance cannot itself contain a mapped instance that the entry refines or reads
  (`instance conc has no name abs`), so the `TD` instances are declared in each entry.

The TLC emitter uses the fact that a successful `pick` belongs to `Node`. A picked token slot
belongs to the same inbox's index range. The emitter keeps the pick operation and its empty-set error,
and omits repeated membership and bounds guards around the resulting reads. For `mc_ewd998_chan.tal` the
default TLA+ text has 1,210 lines, and the text with `--emitter-facts no-proofs` (which keeps every check) has
1,541.
