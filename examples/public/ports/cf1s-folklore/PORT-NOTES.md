# Port notes: cf1s-folklore

- `Faulty(i)` upstream (cf1s_folklore.tla lines 52-53) writes `nSnt0F'` in the
  `pc[i] = "V1"` branch (`nSnt0F' = nSnt1F + 1`) and never assigns `nSnt1F'`
  there. The port keeps the enabling condition (`nSnt0F = nSnt1F + 1` when
  `pc[i] = "V1"`) and frames `nSnt1F`. That branch is unreachable for the cfg
  (N=4, T=1, F=1), since `nSnt0F` only grows through a V0 fault and F=1.
- The cfg does not use `Init0`, `Init1`, `APcf1s_folklore.tla` (Apalache annotations),
  and they are not ported.
- Constants `N`, `T`, `F` are lower-case params `n`, `t`, `f`. `Proc` is `proc`
  and the status strings are enum constructors (`"BYZ"` is `Byz`).
- `Init` chooses `pc \in [Proc -> {"V0","V1"}]` as a choice over the subset of
  processes proposing 1, which gives the same 2^N initial states.
- `Spec`'s `WF_vars(\E self : Receive \/ Propose \/ Decide)` is `fair progress`,
  where `progress` is the group over all processes. `Faulty` and stuttering are
  not fair.
