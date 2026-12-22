# Talia lamport_mutex port notes

The port compiles. `talia check --engine parity` of `mc_lamport_mutex.tal` finishes with 724,274 states and 2,729,078
transitions (TLC and native agree), and `mutex`, `type_ok` and `bounded_network` hold.

Layout: `lamport_mutex.tal` is LamportMutex.tla (state, init, step, actions, `mutex`).
`model.tal` is APLamportMutex.cfg and `mc_lamport_mutex.tal` is MCLamportMutex.cfg. Each
`use`s the shared module, because a project has one `init` and one `step`.

## Deliberate differences

- ClockConstraint (`\A p \in Proc : clock[p] <= maxClock`, LamportMutex.tla line 118; used only
  by MCLamportMutex.cfg line 7) is `derived clock_constraint`, named by `constraint` in the MC
  spec. As in TLC, the checker checks a state that fails it but does not expand it. APLamportMutex.cfg has no
  CONSTRAINT.
- `Nat <- NatOverride` (MCLamportMutex.cfg, `NatOverride == 0 .. MaxNat`): `Clock` becomes
  1..max_nat and `req` values 0..max_nat. State is typed `Int`, and `type_ok` in
  `mc_lamport_mutex.tal` checks the bounds (TypeOK, LamportMutex.tla lines 53-63).
  `network \in [Proc -> [Proc -> Seq(Message)]]` is the list element type plus a per-message check.
- Messages now use the record `Message(kind: String, clock: Int)`. The original
  `type` field is named `kind`. Requests
  carry the clock, and both ack and release carry clock 0, as upstream does.
  Receive actions guard against an empty queue, then inspect the head directly.
  `list.rest` matches Tail. There is no slice-to-set conversion to read a head.
- Queue and request updates use direct two-key writes, as the original `EXCEPT`
  does. ReceiveRequest writes two disjoint queues because p != q.
- `Broadcast(s, m)` (LamportMutex.tla lines 89-90) is written inline in `request` and `exit`.
- APLamportMutex.tla only adds Apalache type annotations. `maxClock = 10` is bound but unused
  since there is no constraint. The AP model checks only `Mutex`, not TypeOK or BoundedNetwork
  (APLamportMutex.cfg comment, line 1-2).
- The original MC state count is 724,274.

TypeOK states both inner map domains explicitly, as the original nested
function sets do. Message membership visits the original queue slots and
checks membership in the finite message set. All clock bounds and queue
length checks remain.

NatOverride also applies to upstream ASSUME N in Nat and maxClock in Nat.
The MC entry therefore checks both upper bounds against MaxNat. All selected
constants satisfy them (N=3, maxClock=6, MaxNat=7). Clock value 7 remains a
checked boundary state and is not expanded by ClockConstraint.

The port keeps all five state variables, nested maps, kind/clock
messages, six actions, TypeOK, BoundedNetwork, NatOverride bounds and the
clock constraint. `beats` reads `req[p]` once, into `row`. TypeOK checks every queue
slot against the original finite request/ack/release message set. Inner domains and all message
clock bounds remain explicit. The emitter infers a fixed inner domain only
when every initialization and write preserves it. The emitter then uses direct reads
and EXCEPT updates. This inference uses no unchecked invariant as a proof premise.

The MC TypeOK predicate uses the original finite Nat and Clock sets for
membership. Messages are the nine allowed records (MaxNat=7), with `kind`
renaming the original `type` field. The emitter removes a list bounds check
only when its index is bound by that same list's `0..size-1` range. Other
indices retain their checks. No queue-to-set conversion is needed.

The TLA+ text of `type_ok` tests membership in the original nested function sets
(`[Proc -> [Proc -> Seq(Message)]]` and the like). The emitter writes these after it proves
the exact domains and the total constant ranges.
