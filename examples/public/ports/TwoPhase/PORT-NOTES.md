# TwoPhase port notes

- `XInit` and `XAct` are CONSTANT operators in TwoPhase.tla (lines 29-39), defined in MCTwoPhase.tla as
  `XInit(v) == v = 0` and `XAct(i, xInit, xNext) == xNext = xInit`. The port writes them as `fn x_init` and
  `fn x_act` for reference, but the init and the actions inline their effect (`x = 0`, `x' = x`),
  because a predicate over the primed variable cannot assign state. The meaning is unchanged.
- The `A == INSTANCE Alternate WITH v <- vBar` refinement and `THEOREM Implementation` (TwoPhase.tla
  lines 70-95) are proof-only and MCTwoPhase.cfg does not check them, so they are not ported.
