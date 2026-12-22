# SpecifyingSystems-RealTime port notes

- `ASSUME (Rho \in Real) /\ (Rho > 0)` (MCRealTimeHourClock.tla, with
  `Real == 0 .. MaxReal`) is the `assume rho_assumption`.
- The cfg does not check the unused definitions (`TNext`/`IsTimer`/`MaxTime`/`MinTime`/`HCTime`,
  `Fairness`, `NonZeno`, `ImpliedTemporal`, `RT`).
  `Fairness` is only in a `(* TEMPORAL *)` comment, and the cfg's PROPERTY list
  has only `ErrorTemporal` (`NonZeno ImpliedTemporal` are commented out).
  The port splits `BigNext` into its three satisfiable cases (time advance, hour
  tick, stutter). The fourth case (time advance with HCnxt) contradicts
  `UNCHANGED hr` in NowNext.
- The spec expects a Counterexample for `error_temporal`, and the native run finds it (216 states). `allow Stuttering` marks the counterexample, which stutters at now = 4, as intended (`docs/reference/language.md`, "allow Stuttering").
