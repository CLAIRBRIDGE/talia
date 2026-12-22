# N-Queens port notes

- `model.tal` ports Queens.tla (FourQueens), and `pluscal.tal` ports the translated part of QueensPluscal.tla. They are separate entry files because a Talia project has one `init` and one `step`, so they cannot be loaded together with `use`. Scenario `four_queens` (`n = 4`) is in each.
- `ASSUME N \in Nat \ {0}` (Queens.tla line 14, QueensPluscal.tla line 14) is `assume n_positive` in both files.
- Sequences are 0-based lists. `Attacks` keeps TLA+ 1-based `i`, `j` and indexes with `- 1`. `Seq(1..N)` membership in `TypeInvariant` is written as range checks on the elements (`list.to_set`).
- Queens.cfg has `CHECK_DEADLOCK FALSE`, which is `allow Deadlock`. That cfg does not check `Termination` (Queens.tla line 70). The port has it as `temporal termination`, so it runs as an extra job with the default `Holds` expectation.
- PlusCal `nxtQ` (one TLA+ action with an IF/ELSE) is a group `nxt_q` of `place_queen` and `finish`. `fair nxt_q` covers both, which matches `WF_vars(nxtQ)`.
- The native check of scenario `four_queens` finishes with 785 states for `model.tal` and 786 states for `pluscal.tal`. `type_invariant`, `solutions_ok` and `termination` hold, and `no_solutions` has a counterexample, which the spec expects.
