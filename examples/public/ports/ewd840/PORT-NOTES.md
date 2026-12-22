# ewd840 port notes

The port has everything that the six .cfg files check. No model was checked (validate only).

## Structure

- `ewd840.tal`, `sync_termination_detection.tal`: the modules EWD840 and SyncTerminationDetection
  (state, actions, step, fairness spec). Entries instantiate them (`inst ewd`, `inst sync`).
- `model.tal` (APEWD840.cfg), `mc_ewd840.tal` (EWD840.cfg), `ewd840_json.tal`,
  `ewd840_anim.tal`, `mc_sync_termination_detection.tal`, `ap_sync_termination_detection.tal`:
  one entry per .cfg. Talia allows one `step` per entry, so each entry writes it.
- APEWD840 and APSyncTerminationDetection only add Apalache type annotations through
  `INSTANCE`, so their entries check the same model as the plain modules.
- `Init` of EWD840 is the `init` of `ewd840.tal`, because an instance keeps its own init. The
  param `token_at_last` gives AnimInit of EWD840_anim (the token starts at N - 1).
- Fairness `WF_vars(System)` is `fair ewd.system` in each EWD840 spec (instance specs are not
  carried over). `Environment` is an `env action`, and it is not fair.
- The state types enforce the `TypeOK` conjuncts on `active`, `color` and `tcolor`
  (`Color` is an enum for the strings "white" and "black").

## TDSpec

`mc_ewd840.tal` declares `inst td = sync_termination_detection(n = n) maps { ... }` and
`refines td` (EWD840.tla lines 189-190). The mapping of `terminationDetected` writes the body of
EWD840's `terminationDetected` (lines 94-96) instead of reading `ewd.termination_detected`.
A small mapping that reads a derived value of the instantiating model checks (`talia check`: `a.main holds`).

## EWD840_anim: TLCGet("level")

`AnimInv == terminationDetected => TLCGet("level") < 20` (EWD840_anim.tla last definition) reads
the TLC state depth. The port adds `state level`, 1 in the initial state and
`min(level + 1, 20)` after each step, which is exactly what `level < 20` can observe. This adds
a state variable (more distinct states than TLC counts). The ALIAS `Alias` (SVG strings) is not
ported. The manifest runs the model in simulation mode (100 traces) and reports a safety failure,
and the spec expects `Counterexample for anim_inv`.

## EWD840_json: Export

`JsonInv == RealInv:: Inv \/ Export:: JsonSerialize("trace.json", Trace) /\ TLCSet("exit", TRUE)`
(EWD840_json.tla lines 16-21). The Export disjunct is only evaluated when `Inv` is false and only
writes a file and stops TLC. The ported invariant is `Inv`, which holds in the manifest run.

## Other

- `ASSUME NAssumption` is `assume n_assumption { n > 0 }`.
- `Inv`'s labels P0, P1, P2 are the three disjuncts of `derived inv`.
- Not ported because no .cfg uses them: TokenAlwaysBlack, NeverChangeColor, FalseLiveness,
  SpecWFNext, AllNodesTerminateIfNoMessages, CheckInductiveSpec, and the proof modules
  EWD840_proof.tla and SyncTerminationDetection_proof.tla.
