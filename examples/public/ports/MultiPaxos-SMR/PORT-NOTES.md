# MultiPaxos-SMR port notes

The port covers everything that the two cfgs check (state, Init, all seven replica
branches, `Terminating`, `TypeOK`, `Linearizability`, symmetry).
These deliberate encodings differ from the original in form, not in meaning:

- `pc` is kept as state (`Rloop`/`Done`), so the state space includes the
  replicas' exit steps (MultiPaxos.tla translation, `rloop` ELSE branch and
  `Terminating`).
- `CHOOSE` becomes `set.min` (not `pick`) in `first_empty_slot`
  (MultiPaxos.tla lines 106-109), `ReqPosOfCmd`, `AckPosOfCmd`,
  `OrderIdxOfCmd`, `LastWriteBefore` (MultiPaxos_MC.tla lines 44-62). Each
  condition has exactly one solution, or TLC returns the smallest, so the value
  is identical. The compiler rejects `pick` under `symmetric` ("pick can choose a
  different value after a permutation"). `set.min` is allowed here, because the
  set holds only Int values.
- `PeakVotedCmd` (MultiPaxos.tla lines 141-149): the `CHOOSE` of a
  (ballot, command) pair is the command of the highest-ballot vote. All votes
  at one ballot and slot carry one command, so it is the fold of the commands
  voted at the top ballot with `the_one_command`. That operation fails on two
  different commands, so it is commutative and also checks this claim. `set.max`
  reads the order of commands, and the compiler rejects it under `symmetric`.
- `InitPending` (lines 82-87): the port starts from every sequence of the writes
  followed by every sequence of the reads, with `choose` over `list.permutations`.
  The upstream comment says any choice is W.L.O.G. All choices are one symmetry
  orbit, so the count of orbits does not change. `set.to_list` reads the order of
  commands, and the compiler rejects it under `symmetric`.
- `Linearizability` is written `if terminated { any order in
  list.permutations(commands) {...} } else { True }`. `[1..N -> Commands]`
  with `{order[j]} = Commands` is exactly the permutations of `Commands`.
  Sequence indices keep the TLA+ 1-based numbering through `nth`.
- `"nil"` is the `Nil` constructor of `Command`, and `"none"` is `None`.
- `MaxBallot <- ConstMaxBallot` is the param `max_ballot = 2`.
- `THEOREM` lines are not ported (not checked by either cfg).
- `nth`/`nth_event` are not one generic `fn nth(seq: List(a), i) -> a`, because the port
  keeps two functions. A small generic `fn nth(l: List(t), i: Int) -> t` checks (`talia check`: the invariant holds).
- `manifest_distinct_states` 343796 for `small` is TLC's symmetry orbit count.
  `talia check model.tal --scenario small --max-millis 25000` gives 343,796 states and 735,847 transitions, the same count, and `type_ok` and `linearizability` hold.
