# ewd426 port notes

All three models are in `model.tal`. APTokenRing.tla only adds Apalache type annotations and `INSTANCE TokenRing`, and SimTokenRing.tla extends TokenRing with tooling, so none has behavior of its own beyond the .cfg differences below.

| What | Talia | Upstream |
| --- | --- | --- |
| `CONSTRAINTS AtStabilization` (SimTokenRing.cfg) | `derived at_stabilization = !unique_token`, named by `constraint` in `spec sim`. The port drops the CSV and IOExec side effects. What is left is `UniqueToken => FALSE`. As in TLC, the checker checks a stabilized state but does not expand it. | SimTokenRing.tla 6-31 |
| CSV statistics, `IOExec` of Rscript, `TLCGet`, `ASSUME TLCGet("config").mode = "generate"` | Not covered: TLC tooling and side effects in the constraint. The `/\ FALSE` branch is the pruning above. | SimTokenRing.tla 6-31 |
| `PROPERTIES Stab` only in TokenRing.cfg | The port has one spec for each cfg. Each `check` names the cfg's properties. | |
| `ALIAS Alias` | Not ported. It only changes the trace display. | TokenRing.tla 57-62, TokenRing.cfg |
| `c \in [Node -> 0..M-1]` in `Init` | `choose f in maps(nodes, 0..m - 1)` with a recursive function-space helper. It is typed `Int -> Int`. A generic version (`Set(k)`, `Set(v)`) validates and gives the same state counts (46,656 and 823,494). | TokenRing.tla 31 |
| `Spec == Init /\ [][Next]_vars /\ WF_vars(Next)` | `fair next_action`, the group of `create_token` and `pass_token(i)`. `pass_token` carries `require i != 0`, and the group ranges over all nodes, which equals `\E i \in Node \ {0}`. | TokenRing.tla 41-48 |
| `NAssumption`, `MAssumption`, `NMAssumption` | `assume` declarations on `n` and `m` (`Nat \ {0}` is `>= 1`). | TokenRing.tla 12-15 |
| Apalache `Int` annotations of N, M, c | Not needed. `c` is a map of ranged ints. | APTokenRing.tla |

**`sim_token_ring` has no TLC equivalent.** SimTokenRing.tla runs only in TLC's `-generate` mode (`ASSUME TLCGet("config").mode = "generate"`), which samples random runs. The port searches the same model exhaustively (823,494 states for n = m = 7). It stays as a Talia-only scenario and a native scaling test. It is not compared with TLC and is not used for speed claims against TLC.
