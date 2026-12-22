# Port notes: StaleViewShrink

- The `Spec == Init /\ [][Next]_vars` formula is the default Talia behavior (`init` plus `step`). The four `.cfg` files differ only in constants, so each is one scenario, and the specs `holds_cases`, `v3_cascade` and `v6_too_short` carry the expectations.
- `TypeOK` (StaleShrink.tla lines 109-114) is kept as the invariant `type_ok` over plain `Int`, `Set(Int)` and `List` state, not as range types, because a range violation is a tool error in Talia rather than an invariant counterexample. The `List((Set(Int), Set(Int)))` type guarantees `snapshots \in Seq(...)`. The invariant writes out the element-subset and `Len <= L` parts of that conjunct.
- The strings `"tb"`/`"patient"` for `Rule` and the results `"go"/"wait"/"withdraw"` of `Decide` are enums `Rule` and `Decision`.
- For the failing configs the port expects `Counterexample for safety`, and it expects `type_ok` and `progress` to hold there (the manifest only says "safety failure"). The native check confirms them: `safety` holds in scenarios `stale_shrink` (16,848 states) and `stale_shrink_v6_wait_2x` (43,348 states), and has a counterexample in `stale_shrink_v3_cascade` (38,157 states) and `stale_shrink_v6_too_short` (8,810 states). `type_ok` and `progress` hold in all four.
- TLC counts `Done` stuttering as an action. Here it is the `done` action.
