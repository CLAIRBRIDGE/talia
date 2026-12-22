# SpecifyingSystems-Liveness port notes

A Talia project has at most one `init` and one `step`, and the hour clock needs
fairness only in one of its configs, so there are four entry files:
`model.tal` (APHourClock.cfg, APLiveHourClock.cfg; no fairness, scenarios
`ap_hour_clock`, `ap_live_hour_clock`), `live_hour_clock.tal` (LiveHourClock.cfg,
scenario `live_hour_clock`), `mc_live_internal_memory.tal` (scenario
`mc_live_internal_memory`) and `mc_live_write_through_cache.tal` (scenario
`mc_live_write_through_cache`). `hour_clock.tal` is HourClock.tla, `memory_interface.tal`
is MemoryInterface.tla and `internal_memory.tal` is InternalMemory.tla.
APLiveHourClock.cfg (INIT HCini, NEXT HCnxt, no fairness) is the same check as APHourClock.cfg.

## Steps in temporal properties

- `AlwaysTick == []<><<HCnxt>>_hr` (LiveHourClock.tla lines 22-25) is
  `temporal always_tick { always { eventually { hc_nxt } } }`.
- `PROPERTY Liveness` in MCLiveInternalMemory.cfg (LiveInternalMemory.tla line 20,
  `\A p \in Proc : WF_vars(Do(p)) /\ WF_vars(Rsp(p))`) is `temporal liveness`, written out
  with `WF_vars(A) == []<>~ENABLED <<A>>_vars \/ []<><<A>>_vars`.
- Each spec's `check` names the properties of its cfg.

## Refinement

- MCLiveWriteThroughCache.cfg `PROPERTY LM_Inner_LISpec` (MCLiveWriteThroughCache.tla lines
  63-117) is `refines lm_inner` in `mc_live_write_through_cache.tal`. `lm_inner` is the mapped instance of
  `internal_memory.tal`, whose `spec li_spec` is LISpec with `fair do_or_rsp` (Liveness2).
  It checks the initial state, every step, and Liveness2 on the mapped behavior. The step
  invariant `lm_inner_i_next` stays. It is `[][LM_Inner_INext]_<<...>>` written out.
- `PROPERTY LM_Inner_Liveness` is the temporal property `lm_inner_liveness`, with
  `LM_Inner_EnabledDo(p)` and `LM_Inner_EnabledRsp(p)` written as in the original
  (`octl[p] = "busy"`, `octl[p] = "done"`) and the steps as `lm_inner.do(p)`, `lm_inner.rsp(p)`.

## Not covered

- `LM_Inner_LivenessProperty` is defined upstream but not checked by the cfg.

## Deliberate differences

- `TypeInvariant` and `Coherence` of WriteThroughCacheInstanced.tla are not checked by
  MCLiveWriteThroughCache.cfg and are not ported. The weak and strong fairness of
  `Liveness` is written on named groups: `rsp_or_do_rd(p)` is `Rsp(p) \/ DoRd(p)`,
  `rd_miss_or_do_wr(p)` is `RdMiss(p) \/ DoWr(p)` (strong), and `mem_q_fair` is
  `(QCond /\ MemQWr) \/ MemQRd`. The step is the same relation as `Next`. `MemQWr`
  is split into `mem_q_wr_when_q_cond` and `mem_q_wr_unless_q_cond` so that the fair
  group is part of the step.
- `Do(p) \/ Rsp(p)` is the action group `do_or_rsp(p)` in `internal_memory.tal`
  (InternalMemory.tla line 36 `INext`), with the same transitions as `INext`. `fair
  memory.do_or_rsp` is `Liveness2`. ISpec has no fairness of its own.
- `Send`, `Reply`, `InitMemInt`, `NoVal`, `Proc`, `Adr`, `Val`, `memQ`, `vmem` and the
  `[Adr -> Val]` initial memories are encoded as in the CachingMemory port.
