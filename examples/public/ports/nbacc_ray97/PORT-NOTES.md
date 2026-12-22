# nbacc_ray97 port notes

- Fairness is not ported. `Spec` (nbacc_ray97.tla lines 108-111) adds
  `WF_vars(\E self \in Proc : Receive(self) /\ (UponYes(self) \/ UponNo(self) \/ UponSent(self)))`.
  That action has no failure-detector update, so it is not a sub-action of the ported
  `step_process`, and per-instance `fair` would be stronger than the existential
  fairness. The cfg checks only `INVARIANT TypeOK`, so the state space is unchanged.
- `Validity` and the commented-out `NonTriv` are not in the cfg and are not ported.
- `Init` and `InitAllYes`: the cfg uses `Spec` (Init). `InitAllYes` is unused and not ported.
- `pc \in [Proc -> ...]` and `fd \in [Proc -> BOOLEAN]` in `Init` are modelled by choosing a
  subset of processes, which is a bijection with the functions.
- The Talia state types guarantee `TypeOK`'s `pc` and `fd` conjuncts.
