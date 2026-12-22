# diskpaxos port notes

- HInv5 (HDiskSynod.tla lines 99-104) is not ported, because MC_HDiskSynod.cfg line 9 checks only HInv1 HInv2 HInv3 HInv4 HInv6.
- The cfg `Ballot <- BallotImpl` and `IsMajority <- IsMajorityImpl` overrides are the `ballot` and `is_majority` functions (MC_HDiskSynod.tla lines 4-8).
- The `ASSUME` at DiskSynod.tla lines 21-26 is ported literally, including `S \cup T # {}` (a union, as written upstream).
- `input \in [Proc -> Inputs]` (DiskSynod.tla line 29) is a bound `choose` in `init` over `function_set`, a recursive helper building all functions. Talia has no function-set operator.
- HNext's `chosen'` and `allInput'` conjuncts (HDiskSynod.tla lines 12-18) are the `track()` update, called in the `next` of every action.
- Talia has no nested indexed writes, so `![p][d] = @ \cup {...}` and `![d][p] = ...` are written as `{..m, key: value}` updates of the outer map.
- The cfg does not check the DiskSynod.tla `THEOREM DiskSynodSpec => SynodSpec` or the Synod.tla `\EE` spec, and they are not ported.
- The port writes no expectations. The manifest result is unknown, so every property uses the default `Holds`. `talia check model.tal --max-millis 25000` is stopped by the time limit and gives no full count and no verdict.
