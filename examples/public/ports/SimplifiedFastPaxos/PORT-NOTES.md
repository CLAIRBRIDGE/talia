# SimplifiedFastPaxos port notes

Everything the two .cfg files check is ported. These are the deliberate differences.

## One model, two scenarios

`FastPaxos.tla` EXTENDS `Paxos.tla`, but each has its own `Init`/`Next`
(`FastInit`/`FastNext`, `PaxosInit`/`PaxosNext`). Talia allows one `init` and one
`step` per loaded model, so `model.tal` has `param fast: Bool` and the `step` is
`when fast { FastNext actions } else { PaxosNext actions }`.
Scenario `fast_paxos_cfg` (FastPaxos.cfg) sets `fast = True`, and `paxos_cfg`
(Paxos.cfg) sets `fast = False`. In `paxos_cfg` the extra `c_value` state stays
`NoValue`, so the reachable state space is the one of Paxos.tla.

Properties are shared by every scenario, so `paxos_nontriviality` is
`fast || PaxosNontriviality` and `fast_nontriviality` is `!fast || FastNontriviality`
(Paxos.tla lines 169-173, FastPaxos.tla lines 156-157). Each is checked in full in
its own scenario and is vacuous in the other.

## Constants

`Quorums` (Paxos.cfg line 13 / FastPaxos.cfg line 13) is a `const`, not a scenario
parameter, because a scenario literal naming `R1..R4` is rejected under `symmetric replicas`.
It has the same value in both .cfg files. `FastQuorums` is `const fast_quorums = quorums`
(same value as in FastPaxos.cfg; unused when `fast` is False). `Replicas` and `Values`
are consts for the same reason. `Ballots`, `FastBallots` are scenario params.
`any`/`none` are the constructors `AnyValue`/`NoValue` (`None` belongs to `Option`).

## Equivalent rewrites

- No `\div`: `n \div 2 < k` is `n < 2 * k`; `(3 * n) \div 4 <= k` is `3 * n < 4 * (k + 1)`
  (Paxos.tla line 38, FastPaxos.tla lines 25 and 31).
- `ForcedValue(M)` uses `CHOOSE` over messages (Paxos.tla line 55), and `pick` of a message is
  forbidden under `symmetric`. The port writes it as "some promise with the greatest
  `max_vballot` carries `v`". This differs from `CHOOSE` only if two promises with the
  same greatest ballot carry different values, which is unreachable (one P2a per ballot
  in Paxos mode, and no P1b messages in fast mode).
- `IsMajorityValue` is inlined in `classic_accept` (a helper `fn` with a parameter of a
  type declared in another module checks in a small file; the port keeps the inlined form).
- `ClassicAccepted` is `classic_accepted { paxos_accepted }`.
- `SF_vars(...)` clauses are `strong fair` spec clauses with the default frame.
- `PaxosConsistency` is the step invariant `decision' != decision => decision == NoValue`.
- `PaxosLiveness == FALSE` is not referenced by either .cfg and is not ported.
- `P1aMessage ... Message` set membership in `PaxosTypeOK` is checked constructor by constructor.
