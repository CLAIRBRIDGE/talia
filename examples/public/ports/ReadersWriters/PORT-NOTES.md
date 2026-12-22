# ReadersWriters port notes

- Both models share one `model.tal`. `ReadersWriters.tla` is the only module with behavior. Scenario `mc` runs `spec main` (the `Spec` formula with per-actor WF fairness on TryRead, TryWrite, ReadOrWrite and Stop, plus TypeOK, Safety and Liveness). Scenario `ap_readers_writers` runs `spec ap` (APReadersWriters.cfg: `INIT Init`, `NEXT Next`, no fairness).
- The strings "read"/"write" are the enum `Access { Read, Write }`. Pairs are tuples `(Access, Int)`. `SelectSeq`/`ToSet` become a set image over `list.to_set(waiting)` filtered by the tag.
- APReadersWriters.cfg checks only `Safety` (its header comment says TypeOK is not enumerable by Apalache), so `spec ap` has `check safety`.
- `TypeOK` upstream line `waiting \in Seq({"read", "write"} \X Actors)` is encoded by the state type plus `all p in list.to_set(waiting) { p.1 in actors }`.
- `Stop`/`StopActivity` uses `if` inside `next` rather than `when ... else` inside `choose`. The second form validates, and `talia fmt --check` accepts a `when ... else` inside `choose` in a small file and accepts `model.tal`. The port keeps `if`.
- Apalache type annotations in APReadersWriters.tla have no counterpart.
- `talia check model.tal --max-millis 25000` gives 21,527 states and 59,673 transitions for `mc` and for `ap_readers_writers`; `type_ok`, `safety` and `liveness` hold. 21,527 is the distinct-state count of MC.cfg.
