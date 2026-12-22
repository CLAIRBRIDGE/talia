# bcastFolklore port notes

- APbcastFolklore.tla only adds Apalache type annotations and `INSTANCE bcastFolklore`,
  so both models share one set of declarations in `model.tal`. Each cfg has its own
  scenario and spec.
- Not ported: `InitNoBcast`, `SpecNoBcast` and `Unforg` (bcastFolklore.tla lines 60-66,
  118-121, 141-142). Neither cfg checks them.
- `Init`'s `pc \in [Proc -> {"V0","V1"}]` is written as a choice of the subset of processes
  starting in V1. This choice is a bijection, so the initial states are the same.
- `Step(self)` is split into `progress` (Receive with UponV1, UponAccept or UNCHANGED) and
  `crash` so that `fair progress` matches the upstream `WF_vars(\E self \in Corr: ...)`,
  which excludes UponCrash. `progress` has no parameter and chooses `self` inside, so the
  fairness is on the whole existential, not per process.
- Strings "V0"/"ECHO" etc. are enum constructors (`Pc`, `Msg`).

`APbcastFolklore.cfg` lists only `INVARIANT TypeOK`, so the comparison for `cfg_ap_bcast_folklore` checks only `type_ok`
(`properties` in `port.json`). The model still declares the temporal properties, and `talia check` without `--property` runs them.
