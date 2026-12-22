# c1cs port notes

- `APc1cs.tla` only adds Apalache type annotations and instantiates `c1cs`, so both models share one
  behavior. They are separate specs (`ap_c1cs`, `c1cs`) with identical scenarios. `APc1cs.cfg` checks
  four invariants, and `ap_c1cs` checks those four (`check`).
- `Values = {v1, v2}` is a `const`, not a param, because the initial `v \in [Proc -> Values]` is encoded
  with `set.subsets(procs)` (the processes proposing `V1`), which is specific to two values.
- `msg.type` is the field `kind` of an enum `Kind` (`Proposed`/`Decision`). The string `type` tags and
  the string-valued APc1cs model values map to the same `Val` enum.
- `Receive(i)`'s unused `\E sndr \in Proc` adds no states and is dropped.
- `Spec`'s `WF_vars(\E i : Receive \/ Propose \/ Core_T1 \/ T2)` is `fair progress`.
- `manifest_result` of `c1cs.cfg` is `unknown`. The expectations are `Holds`. `talia check model.tal --max-millis 25000` is stopped by the time limit and gives no full count and no verdict.
