# Public baseline results

These checks run the TLA+ references directly in TLC. Use [the baseline command](README.md#run-the-baselines) to reproduce them with depth-first iterative deepening.

| Case | Observed result | Distinct states reported | TLC exit |
| --- | --- | --- | --- |
| Jug safety | Completed without an invariant violation | 16 | 0 |
| Jug reachability | `NotSolved` violated; four-gallon witness found | 14 before stopping | 12 |
| Jug overflow fault | `TypeOK` violated | 4 before stopping | 12 |
| Ring, 2 participants | Completed without an invariant violation | 13 | 0 |
| Ring, 3 participants | Completed without an invariant violation | 51 | 0 |
| Ring, 5 participants | Completed without an invariant violation | 723 | 0 |
| Ring read-before-publish fault | `PCorrect` violated | 51 before stopping | 12 |

Four safety runs completed, one goal witness was found, and both deliberate faults were detected. All seven outcomes matched their configured expectations.

## Witnesses

The jug trace reports these `(big, small)` states:

```text
(0, 0) -> (5, 0) -> (2, 3) -> (2, 0) -> (0, 2) -> (5, 2) -> (4, 3)
```

The ring fault trace lets all three participants read zero before any participant publishes. They then all publish and finish. Every observation remains zero, which violates the completion condition.

## Execution details

- TLC reported version 2.19, revision `5a47802`, dated 08 August 2024.
- Jar SHA-256: `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`.
- One worker, seed 1, fingerprint polynomial 0, 512 MiB maximum heap.
- These counts use `-dfid 20`. Breadth-first search can visit a different number of states before finding a fault.
- Each invocation had a 60-second timeout. None reached it.

## Limits

The positive results apply to the listed finite configurations. No temporal liveness property, arbitrary-size theorem, Talia translation, or graph equivalence was checked. TLC uses state fingerprints; the full logs include its collision estimates.

[Source provenance](README.md#source-provenance) lists the pinned upstream files and the local adaptations.
