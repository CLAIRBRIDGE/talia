# Huang port notes

| Upstream | Port | Difference |
| --- | --- | --- |
| `CONSTRAINT StateConstraint` (`weight[p].den <= 8`, Huang.tla lines 99-102, Huang.cfg `CONSTRAINT`) | `derived state_constraint`, named by `constraint` | As in TLC, a state that fails it is checked but not expanded. |
| `Alias` (Huang.tla lines 104-117, cfg `ALIAS`) | not ported | It only pretty-prints traces (`PrettyPrint`). |
| `active \in [Procs -> BOOLEAN]` in `TypeOK` | `state active[procs]: Bool` | The type enforces it. |
| `Next` split `\E p \in Procs \ {Leader}: RcvMsg(p) \/ Idle(p)` | `rcv_msg(p)` and `idle(p)` carry `require p != leader`, and `step` ranges over all `procs` | The transitions are the same. This form lets `fair rcv_msg` and `fair idle` mean exactly `\A p \in Procs \ {Leader}: WF_vars(...)`. |
| `Spec == Init /\ [][Next]_vars /\ WF...` | `spec main` with `fair` clauses | `CHECK_DEADLOCK FALSE` becomes `allow Deadlock`. |
| `Sum`/`FoldFunction(Add, Zero, ...)` | `functions.fold_list` with `dyadic.add` over each message list, `dyadic.sum` over the map of per-process totals | Dyadic addition is associative and commutative, so order does not matter. |
| `RemoveAt`, `1..Len(msgs[p])` | `list.remove_at` and `0..(size - 1)` | Indices are zero-based. |
| Manifest distinct states | unknown | The manifest records none. |

The native check of `model.tal` finishes with 81,256 states and 1,102,206 transitions, and `type_ok`, `safe` and `live` hold.
