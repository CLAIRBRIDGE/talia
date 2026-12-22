# Prisoners port notes

- Prisoners.tla lines 36-47 (`ASSUME Counter \in Prisoner`, `Cardinality(Prisoner) > 1`) are the
  `assume counter_assumption`.
- The model values p1..p4 become the enum `Person` (P1..P4). `Prisoner` is the param `prisoner`.
- Init `switchAUp \in BOOLEAN` and `switchBUp \in BOOLEAN` are `choose` in `init` (4 initial states).
- `CountInvariant`'s recursive `sum` over subsets is `functions.sum_on(times_switched, other_prisoner)`,
  the same sum of `timesSwitched[p]` over `OtherPrisoner`.
- `TypeOK` is an explicit invariant (`type_ok`). `timesSwitched` and `count` are `Int`, so `type_ok` checks the bounds
  and no range type enforces them. The Boolean membership conjuncts hold by the `Bool` type.
- `Fairness` is `fair counter_step` and `fair non_counter_step` (each instance).
- `talia check model.tal --max-millis 25000` gives 214 states and 536 transitions for `four_prisoners`; `type_ok`, `count_invariant`, `safety` and `liveness` hold.
