# Stones port notes

- Upstream has no variables, Init or Next. TLC only evaluates the `ASSUME` (Stones.tla, the
  `ASSUME \/ \E p \in Partitions(<< >>, W) : IF \A wt \in 1..W : Weighs(p, wt) THEN PrintT(p) ELSE FALSE
  \/ PrintT("No solution")` block). Talia requires a state, an init and a step, so the port adds
  an inert `state idle: Bool` with `next {}`. This state plays no part in the assumption.
- The port omits `PrintT`, which is tooling. `PrintT(...)` is TRUE, so the IF becomes its condition and the
  final disjunct is `True`. The assumption is therefore always true, as upstream.
- `Weighs` quantifies `\E coef \in [1..N -> -1..1]`. Talia has no function-set, so coefficient
  vectors are the lists of `list.bounded(-1..1, n)` with length `n`. Sequences are zero-based lists.
- `ASSUME W \in Nat /\ N \in 1..W` is `assume w_and_n`.
