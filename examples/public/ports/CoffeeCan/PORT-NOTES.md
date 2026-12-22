# CoffeeCan port notes

- APCoffeeCan.tla only adds Apalache type annotations (INSTANCE CoffeeCan), so it shares the one model. Its cfg (APCoffeeCan.cfg, MaxBeanCount = 5) checks only TypeInvariant with Spec, so `spec ap` has `check type_invariant`. `spec main` checks the properties of the three CoffeeCan*Beans.cfg.
- `WF_can(Next)` (CoffeeCan.tla line 111) is `fair next_action`, a group over the four actions. Fairness counts only steps that change the fairness frame (the state, unless `on (...)` says otherwise), so `termination` (a `next {}` step) is never fairness-enabled, as in TLA+ (`docs/reference/language.md`, on `enabled`).
- MonotonicDecrease and LoopInvariant (`[][...]_can`) are step invariants. A step invariant skips unchanged transitions, and this matches the `_can` frame.
- TerminationHypothesis (IF ... THEN <>... ELSE <>...) is written as two implications on the initial state. The meaning is the same.
- Can fields are Int. `type_invariant` checks their range as a checked property, as the TLA+ TypeInvariant does.
