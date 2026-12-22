# Disruptor port notes

MPMC scenarios use `model.tal`, and SPMC scenarios use `spmc.tal`. Each entry
loads one protocol. `port.json` selects the entry for each upstream cfg.

## Layout

| File | Upstream |
| --- | --- |
| `model.tal` | MPMC wrappers and three MPMC cfgs |
| `spmc.tal` | SPMC wrappers and two SPMC cfgs |
| `ring_buffer.tal` | `RingBuffer.tla` |
| `disruptor_spmc.tal` | `Disruptor_SPMC.tla` |
| `disruptor_mpmc.tal` | `Disruptor_MPMC.tla` |
| `disruptor_common.tal` | `Access`/`Advance` of both Disruptor modules |

`APRingBuffer.tla` has no `.cfg` (its own comment says to only typecheck it) and is not ported.

## Deliberate differences

| What | Why | Upstream lines |
| --- | --- | --- |
| `RingBuffer` is a stateless library of functions over a `Ring` value. Each Disruptor keeps `state ringbuffer`. | `Buffer == INSTANCE RingBuffer` shares the caller's `ringbuffer` variable, and an `inst` cannot be written by the caller's `next`. | `Disruptor_SPMC.tla` 62, `Disruptor_MPMC.tla` 63, `RingBuffer.tla` |
| NULL is the integer -1 in slots and consumed values. The AP cfgs use -1, and the MC cfgs use a model value. All stored sequence numbers are natural numbers, so this is a one-to-one renaming. `TypeOk` checks `event >= 0`. | The integer removes Option constructors and projections from reads. No writer can store the sentinel. | `RingBuffer.tla` 21, 26, 45, 87; all `.cfg` `NULL =` lines |
| `StateConstraint` is `derived state_constraint`, and the MC specs name it with `constraint`. As in TLC, the checker checks a state outside the constraint but does not expand it. | Same as the cfg. | `MCDisruptor_SPMC.tla` 23; `MCDisruptor_MPMC.tla` 24 |
| `Liveliness` is two properties, `spmc_liveliness` and `mpmc_liveliness`. Each spec's `check` names the properties of its cfg. `MCDisruptor_MPMC.cfg` and `MCDisruptor_MPMC_liveliness.cfg` are two specs. | Sequences are zero-based, so `consumed[r][i + 1]` is `consumed[r][i]`. | `MCDisruptor_MPMC.tla` 37, `MCDisruptor_SPMC.tla` 36 |
| `TypeOk` is `type_ok`, checked by the MC specs only. The AP cfgs and spec `ap` check only `NoDataRaces`. Only the `Nat` content is written, because the declared types carry the rest. | The AP cfgs skip it for `Seq(Nat)`. | `Disruptor_SPMC.tla` 150; `Disruptor_MPMC.tla` 199 |
| `sequence \div Size` is not available (no `/`), so `is_even` is `sequence % (2 * size) < size`, which is equal for every integer, negatives included. | `IsPublished` is also asked about `-1` and `-2`. | `Disruptor_MPMC.tla` 83-87 |
| `CHOOSE min \in Range(f) : ...` is `set.min` of the image, and the `AvailablePublishedSequence` `CHOOSE` is `pick`. | `pick` is TLC's `CHOOSE`. It runs on the native engine and on TLC only. | `Disruptor_SPMC.tla` 67, `Disruptor_MPMC.tla` 70, 105-108 |
| `Transition(t, from, to)` is a `require` on `pc[t]` plus a write of `pc'[t]` in each action. The local `next` is `next_write` or `next_read` (`next` is a keyword). `seq` is `sequence`. | Naming only. | both Disruptor modules |
| `ASSUME ExactlyOneWriter` is in `spmc.tal`. | No inactive instance is loaded. | `Disruptor_SPMC.tla` 25 |
| Fairness is `fair spmc.begin_read`/`end_read` (and `mpmc`) in the MC specs, replacing the `Fairness` conjunct of `Spec`. The `ap` spec has none, as the AP cfgs use `INIT`/`NEXT`. | | `Disruptor_SPMC.tla` 139, `Disruptor_MPMC.tla` 186 |
| The AP models are unbounded: `consumed` and the sequence numbers grow forever. Exhaustive native or TLC exploration does not end, so use a bounded engine (`--engine apalache --length N`). | The upstream model is the same. | `APDisruptor_*.cfg` |

`allow Deadlock` on the MC specs is `CHECK_DEADLOCK FALSE`.

## Native and TLC counts

`talia check --scenario NAME --engine parity` finishes with 112,929 states for `mc_disruptor_mpmc`, 14,365 states for
`mc_disruptor_mpmc_liveliness` and 8,496 states for `mc_disruptor_spmc`. TLC and native agree on each count, and every
property of these scenarios holds. The check of the original upstream model with TLC was not rerun.
