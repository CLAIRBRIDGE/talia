# Bakery-Boulangerie port notes

The port has two entry files, because a Talia project has at most one `init` and one `step`.
`model.tal` is MCBakery.cfg (scenario `mc_bakery`) and `mcboulanger.tal` is
MCBoulanger.cfg (scenario `mc_boulanger`). Each is self-contained.

## Deliberate differences

- `max` is renamed `max_seen` (state and record field), because `max` is a Talia
  builtin and cannot be redeclared. Upstream: Bakery.tla line 43 (`max`), Boulanger.tla.
- `Nat <- 0 .. MaxNat` becomes the range type `0..max_nat`. `num` and `max_seen`
  are ranges, so TypeOK's `Nat` membership also holds by construction. `type_ok`
  is still written out.
- PlusCal `pc` labels become the enum `Pc` (`Ncs`, `E1`, ..., `Exit`). The nine
  label actions are parameterized actions, and `step` chooses among them.
- MCBakery.cfg uses `SPECIFICATION ISpec` (Bakery.tla line 502, `ISpec == Inv /\ [][Next]_vars`),
  so the initial states are all states that satisfy `Inv`, not the states of `Init`. Talia `init`
  has no filter, so `init` chooses a state from the constant
  `{s in candidates(procs) | iinv(s)}`, where `candidates` builds every
  assignment of per-process `Local` states. `locals(i)` pre-filters each
  process's slice by the conjuncts of TypeOK /\ IInv that mention only process
  `i`. This pre-filter only shrinks the enumeration, because the full `iinv` still filters the
  product. `CHECK_DEADLOCK FALSE` is `allow Deadlock`.
- MCBoulanger.cfg `CONSTRAINT StateConstraint` (`\A process \in Procs : num[process] < MaxNat`,
  MCBoulanger.tla line 6) is `derived state_constraint`, and the spec names it with `constraint`.
  As in TLC, the checker checks a state that fails the constraint but does not expand that state.
- Boulanger `Spec` fairness `WF_vars((pc[self] # "ncs") /\ p(self))` is
  `fair active`, where `active(self)` groups every action except `ncs`. No
  checked property is temporal, so the fairness does not affect the safety jobs.
- `PROPERTIES DeadlockFree StarvationFree` are commented out in MCBakery.cfg
  (tlaplus/Examples issue 109, MCBakery.cfg lines 5-6) and not listed in
  MCBoulanger.cfg, so they are not ported.
- `talia check model.tal --max-millis 25000` gives 655,200 states and 2,701,728 transitions for `mc_bakery`, the manifest count for MCBakery; `mutual_exclusion`, `type_ok` and `inv` hold.
