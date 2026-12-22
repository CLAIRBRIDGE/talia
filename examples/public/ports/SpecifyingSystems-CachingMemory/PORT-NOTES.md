# SpecifyingSystems-CachingMemory port notes

The port has two entry files, because a Talia project has at most one `init` and one `step`.
`model.tal` is MCInternalMemory.cfg (scenario `mc_internal_memory`) and
`mc_write_through_cache.tal` is MCWriteThroughCache.cfg (scenario
`mc_write_through_cache`). `memory_interface.tal` holds the shared types and
`internal_memory.tal` is InternalMemory.tla, loaded by `model.tal` with `inst`.

## Refinement

- `PROPERTY LM_Inner_ISpec` (MCWriteThroughCache.cfg; MCWriteThroughCache.tla lines
  41-78, `LM_Inner_ISpec == LM_Inner_IInit /\ [][LM_Inner_INext]_<<memInt, omem, octl, obuf>>`)
  is `refines lm_inner` in `mc_write_through_cache.tal`, with
  `inst lm_inner = internal_memory(...) maps { mem = vmem, ctl = octl, buf = buf, ... }`.
  It checks the initial state and every step. The step invariant `lm_inner_i_next` was written
  before the mapped instance compiled, and it stays. It is `[][LM_Inner_INext]_<<...>>` written out.
  `LM_Inner_TypeInvariant` is the invariant `lm_inner_type_invariant`.

## Not covered

- `Memory.tla` (`\EE mem, ctl, buf`) and `WriteThroughCache.tla` (uses `INSTANCE`, which
  TLC version 1 cannot load, hence `WriteThroughCacheInstanced.tla`) are not checked by
  either .cfg. `InternalMemory_proof.tla` is a proof module.

## Deliberate differences

- `Send`, `Reply` and `InitMemInt` are the MC substitutions (`MCSend`, `MCReply`,
  `MCInitMemInt`, MCInternalMemory.tla lines 33-34 and 42), written inline:
  `mem_int' = (p, d)` and `mem_int = (pick procs, NoVal)`. `CHOOSE p \in Proc : TRUE` is
  `pick procs`.
- `NoVal` (`CHOOSE v : v \notin Val`, MemoryInterface.tla line 23) is the constructor
  `NoVal`, as MCInternalMemory.cfg makes it an uninterpreted constant. `Datum` is the
  union `MReq \cup Val \cup {NoVal}` as one message type (`Rd`, `Wr`, `Value`, `NoVal`).
  `mreq` and `data_values` are the sets `MReq` and `MReq \cup Val \cup {NoVal}`. The
  cache holds `Value(v)` or `NoVal` for `Val \cup {NoVal}`.
- `Proc`, `Adr` and `Val` are the enums `Proc` (`P1 P2`), `Adr` (`A1 A2 A3`) and `Val`
  (`V1 V2`). The second model uses `adrs = {A1}`. There is no SYMMETRY in either .cfg.
- `[Adr -> Val]` as the set of initial memories is `memories`, a fold over the addresses.
  It is repeated in `internal_memory.tal` and `mc_write_through_cache.tal`, as written in the
  port. A `fn` that returns a type of a used file checks in a small file.
- `ctl` values are strings, as upstream.
- `memQ` is a list of `(Proc, Datum)` pairs. `Head`, `Tail` and `Append` are `mem_q[0]`,
  `mem_q[1:]` and `list.append`. `vmem` is a `fold_list` of the queued writes over `wmem`.
- `cache[p][a]` writes are `cache'[p] = map.insert(cache[p], a, ...)`, because Talia has no
  two-level indexed write. `Evict`'s guard is `ctl[p] != "waiting" || buf[p] reads a`.
