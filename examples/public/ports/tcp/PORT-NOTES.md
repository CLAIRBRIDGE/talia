# tcp port notes

Both models are scenarios of one `model.tal` (`aptcp`, `mctcp`).

## Deliberate differences

| What | Why | Upstream lines |
| --- | --- | --- |
| One file instead of `tcp.tal` + wrappers. | The port keeps one file; the shapes below check in small files. | all |
| `Init` and `MCInit` are one `init` selected by `param mc_init`. | A model has one `init`, and `init` takes no `when`. The `choose node` only matters for `MCInit`. For `Init` every choice gives the same state. | `tcp.tla` 27-30, `MCtcp.tla` 8-15 |
| `CONSTRAINT NoRetransmission` is `derived no_retransmission`, named by `constraint` on spec `mc`. | As in TLC, a state that fails it is checked but not expanded. | `MCtcp.tla` 17-21, `MCtcp.cfg` |
| `ACTION_CONSTRAINT SingleActiveOpen` is an `action constraint` on spec `mc` that tests the step with the action predicates `active_open`, `passive_open` and `send`. | As in TLC, a step that fails the action constraint is taken, its target state is checked but not expanded, and it is not a deadlock. | `MCtcp.tla` 23-29 |
| `WF_vars(System)` is `fair system` on a group. `WF_vars(\E l, r: CLOSE_SYN_SENT)` is `fair close_syn_sent_any`, a group wrapper (`fair close_syn_sent` would mean each instance). The `Spec` formula is not written. Fairness is on spec `mc` only. | A Talia spec states fairness with `fair` clauses, in place of the temporal formula `Spec`. | `tcp.tla` 233-237 |
| `TypeOK` `Seq(...)` is `list.to_set(...) subseteq messages`. The field types are in the declarations. | Talia has no membership test in an unbounded `Seq(...)`. | `tcp.tla` 24-27 |
| States and messages are enums (`SynSent`, `SynAck`, `AckOfFin`, ...). Peers are `A`, `B` (AP strings `"p1_OF_PEER"`, `"p2_OF_PEER"` map to them). Sequences are zero-based. `SYMMETRY` is commented out in `MCtcp.cfg`, so there is no `symmetric`. | Enum constructors replace the TLA+ strings and numbers. | `APtcp.tla` 22, `MCtcp.cfg` |
| `APtcp` is unbounded (`Note3` can append RST forever). Upstream ran it symbolically with Apalache, and the manifest has no state count. | | `tcp.tla` 237 |

## Shapes that check

1. A `fn` with a `Map(Peer, ...)` parameter that indexes it by a bound variable of a module-level param set, in a file loaded with `use`.
2. A `fn` taking `List(Msg)` (enum declared in the used file) and indexing it.

`talia check` of a small file with each shape (`Map(Peer, Int)` indexed by a bound variable of a param set, and a `List(Msg)` indexed in a `fn`, both loaded with `use`) gives "2 states, 2 transitions" and the invariants hold. The port keeps the single file.
