# ewd687a port notes

- EWD687a_anim.cfg `INVARIANT InterestingBehavior` (EWD687a_anim.tla, the definition
  `TLCGet("level") > 20 => ~neutral(Leader)`) is not ported. It reads TLC's trace depth,
  which is not state, and a step counter would change the state space. The manifest's
  "safety failure" for this model comes only from this invariant, so the ported
  `ewd687a_anim` scenario has no failing invariant. Its state space is unbounded: counters are
  not constrained there, so a check of it does not end. `talia check model.tal --max-millis 20000` stops
  this scenario by the time limit, gives no full count and reports no counterexample before the stop. `ALIAS Alias` and simulate mode (traceCount 100) are tooling only.
- EWD687a_anim.cfg has no CONSTRAINT and MCEWD687a.cfg has `CONSTRAINT StateConstraint`
  (MCEWD687a.tla line 12). The constraint is `derived state_constraint`, named by `constraint` in `spec mc`.
  As in TLC, the checker checks a state that fails the constraint but does not expand it. The anim scenario binds an
  unused `max_counter = 0`.
- Each spec's `check` names the properties of its cfg (anim: TypeOK DT1Inv DT2; MC adds
  CountersConsistent TreeWithRoot).
- `Spec`'s `WF_vars(Next)` is `fair next_step`, a group over `\E p \in Procs`.
  `NotAnEdge` (`<< >>`) is `None`. `Transpose` in TreeWithRoot is `graphs.transpose`.
- CHECK_DEADLOCK FALSE is `allow Deadlock`. MCEdges' duplicate `<<P1, P2>>` is one set element.
