# KnuthYao port notes

| Upstream | Port | Difference |
| --- | --- | --- |
| `CONSTRAINT Stats` (SimKnuthYao.tla lines 76-85, cfg `CONSTRAINT`) | not ported | It only logs samples (`CSVWrite`, `TLCSet`, `IOExec` of Rscript). It never prunes states. |
| `POSTCONDITION PostCondition` (lines 91-98) | not ported | It is a statistical chi-square test over TLC's random traces. Talia has no equivalent. |
| `ASSUME ... TLCGet("config").mode = "generate"` (lines 55-70) | not ported | These assumptions only check the TLC mode. |
| `-generate` simulation | exhaustive search with a Talia-only bound: `constraint bounded` (`p.den <= max_den`, 1024 in `sim_knuth_yao_bounded`) | Without the bound the state space is infinite (`p.den` doubles on the s1/s3 and s2/s6 loops). **No TLC equivalent:** TLC samples random runs of the original. This scenario is not compared with TLC and is not used for speed claims. |
| `Spec == Init /\ [][Next]_vars /\ WF_vars(Next)` with `Init <- SimInit`, `Next <- SimNext` | `init`, `step`, `spec main { fair sim_next }` | `sim_next` is the group of `start` and `advance`. `CHECK_DEADLOCK FALSE` becomes `allow Deadlock`. |
| `state` variable | `phase` | `state` is a Talia keyword. |
| `TossCoin == flip' \in Flip` | `choose f in {H, T}` in each action | Same. |
| `IsDyadic` (commented out in the cfg) | not checked | No invariant is configured, so none is declared. |
| `StatelessCrookedCoin`, `StatefulCrookedCoin` | not ported | They are unused, because their cfg overrides are commented out. |
