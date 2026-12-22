# chang_roberts port notes

- `Terminating` (ChangRoberts.tla, `Next == ... \/ Terminating`) is dropped. It needs
  `pc[self] = "Done"` for all nodes, and no action ever sets `Done`, so it is never enabled
  and does not change the reachable states. `Done` stays in the `Pc` type for `TypeOK`.
- The TLA+ variable `state` is renamed `status` (`state` is a Talia keyword). `Id` is the
  list parameter `id` (zero-based, so `Id[i]` is `ident(i)` = `id[i - 1]`).
- `initiator \in [Node -> BOOLEAN]` is `choose chosen in set.subsets(node)`, which gives the same
  2^N initial states.
- Neither cfg checks `Termination`, and it is not ported.
- `TypeOK`: the declared state types enforce the `pc`, `initiator` and `state` clauses.
  Only the `msgs` clause is written as `type_ok`.
- APChangRoberts.cfg uses INIT/NEXT with no fairness and checks only TypeOK and Correctness.
  Each spec has a `check` list with the properties of its cfg, so `ap_spec` does not check
  `liveness`.
- `Liveness` is `P => <>Q` at the initial state, so the port writes it without an outer `always`.
- Both cfgs use `CHECK_DEADLOCK FALSE`, ported as `allow Deadlock`.
