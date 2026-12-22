# Two-phase handshake specialization

The upstream [TwoPhase.tla](upstream/TwoPhase.tla) specifies a producer/consumer
handshake with phase bits `p`, `c` and abstract payload state `x`. It leaves
`XInit` and `XAct` as operator parameters and proves a refinement to `Alternate`.

Our executable reference specializes those operators:

```text
XInit(value) = (value = FALSE)
XAct(actor, before, after) = (after = (actor = 0))
```

Thus the producer writes True and toggles `p` when `p = c`; the consumer writes
False and toggles `c` when `p != c`. Initial bits and payload are zero/False.
The payload is a concrete handshake marker, not a general queue or message value.
Proof text, TLAPS and the `Alternate` instance are omitted. This comparison does
not establish the upstream refinement theorem or arbitrary `XAct` conformance.

The [Talia model](drafts/handshake.tal) and [independent reference](reference/Handshake.tla)
use the same `p`, `c`, `x` values; generated names have the `v_` prefix. The decoder
checks the two integer bits and Boolean payload separately, rejecting Boolean/Int
confusion and unexpected fields.

| Case | Complete explicit Next graph | Property outcomes |
| --- | --- | --- |
| Normal | 4 states, 4 edges, 1 initial state | Phase bits and payload/phase relation hold; consumer-run witness exists; eventual consumer run has a counterexample |
| Lost producer guard | 6 states, 8 edges, 1 initial state | Phase bits hold; payload/phase relation has a counterexample; consumer-run witness exists; eventual consumer run has a counterexample |

The fault is separately authored in [Talia](../../tests/fixtures/integration/handshake-unguarded.tal)
and [TLA+](reference/HandshakeFault.tla). It permits a second producer operation
before acknowledgement. All states, initial states and directed edges are compared,
not only counts or property outcomes. The changed graph must differ from the
normal graph.

Both specs permit arbitrary stuttering and add no fairness. Therefore an infinite
execution can remain in the initial state and the consumer need never run. The
temporal counterexample is intentional; the reachability witness asks a different
question. The graph comparison covers explicit Next edges rather than adding the
spec's implicit unchanged edges to the dump.

```sh
python3 scripts/conformance/validate_handshake.py --out artifacts/handshake-check
```

The runner checks pinned source/adaptation/jar hashes, all ten generated job
expectations and eight independent reference jobs using BFS. It records input
hashes, raw logs and `handshake.json`.
