# Port notes: barriers

Layout: `model.tal` ports Barriers.tla (translated PlusCal only; TLAPS proofs,
`Barriers.tla` lines after `ASSUME N_Assumption`, are skipped). `barrier.tal`
ports Barrier.tla and, through the `ap_barrier` scenario, APBarrier.tla (which
only adds Apalache annotations and INSTANCEs Barrier). The `ap_barrier` and
`barrier` scenarios and their `main` spec are in `barrier.tal`. Check that file
as an entry for those two models. `model.tal` is the entry for Barriers.cfg.

Deliberate differences:

- `pc` in Barrier.tla holds the strings "b0"/"b1" (Barrier.tla lines 20-27). In the port
  `pc` is a `String` map, not an enum. An enum that the module declares, used as the value
  of a state map whose key is a range sized by a parameter (`state pc[1..n]: Phase`), gives no
  `unsupported type` error in a small instance with `maps` (`talia check`). The upstream spec uses strings too.
- TLA+ `Nat`/`Int` membership in TypeOK (Barriers.tla `gate_1 \in Nat`, `rdv \in Int`)
  is kept as `Int` state with `gate_1 >= 0` and `gate_2 >= 0` in `type_ok`.
- `BarrierProperty` (`[][...]_vars`, Barrier.tla lines 43-44) is a step invariant
  `barrier_property`. The checker checks it on transitions that change state, which is
  equivalent to the `_vars` subscript.
- `BSpec == B!Spec` (Barriers.tla `B == INSTANCE Barrier WITH pc <- ...`) is the
  mapped instance `b` with `refines b`. The mapping inlines the pc_translation.
- The port declares no fairness, as in `Spec == Init /\ [][Next]_vars`.
