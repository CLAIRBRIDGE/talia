# TALIA worker pool model

Revision: the reviewed code (each function in "Modeled Rust functions" records the hash of its reviewed
body). Source: `src/explore/worker_pool.rs`, the value collection
in `worker_levels.rs`, `value_gc.rs`, `value_arena/collect.rs`, and the epoch
check in `value_arena/front.rs`. Every action names its source line.

`parallel_search/search.tal` treats the end of a level as one atomic step. This
model opens that step: the mutex, the condvars, the lazy spawn, `Finish`, `Drop`,
and the collection between two `run` calls. It does not model what a worker
expands; `parallel_search` does.

## Caught and unwinding failures

`worker_catch` models the guard in `worker_search.rs`. It saves the first
failure and sets the stop flag. The worker releases its level and returns
through `Finish` normally. After all workers finish, `run_into_inner` checks
the saved failure and sends the caller to `DropLock` before a merge or
collection. An uncaught panic instead unwinds through `Finish`, sets
`panicked` and takes the earlier exit at `run_assert_panic`. Both paths must
join every thread. The model omits the error text and lock poison. The CLI
test in `tests/it/native/worker_panic.rs` checks the error, graph and collection
log for pooled, fresh and inline execution.

After a normal parallel return, `Top` includes the disk boundary just
before the stop check. At this point a stopped chunk can still mark and
sweep. The model allows this choice when the last run used more than
one worker. It also allows a direct exit. It does not track disk files.
A caught failure must reach neither `Top` nor `EarlyMove`. The negative
control disables just the caught-failure check. It must then reach
collection through this normal return path. Scenario `panic_two` also
admits an external stop before the first caught panic.

## Disk pressure

[The companion model](chunk_pressure.tal) isolates the admission check in
`worker_levels.rs`. A worker can defer a RAM join during renumbering. Once
the level is on disk, pending bytes above the budget stop new admissions.
Workers that already passed the check can still add bytes. Two workers
share seven sources. Each completion adds one unit against a threshold of
two. The model checks the sampled decision, position counts and resumption.
It omits other stop causes and the conversion from a memory limit to bytes.

The pressure safety checks have no fairness assumption. Only the completion
property assumes weak fairness of a continuously enabled progress step.
There is no bound on finite stuttering. Without fairness, the scheduler can
remain at the initial state forever. The native model tests also reverse
each repair and require a counterexample at the first violation.

## Steps

The lock is a state variable with a real release step. A notify and a wait are
separate steps. Notifying a thread that is not parked has no effect, and a woken
thread must take the lock and recheck. Three reductions keep the state space
small. An acquire is folded with the writes that follow it under the lock,
because nothing else can read them before the release. A check is folded with
the wait, because the code holds the lock across both and the wait releases it
atomically. The return of a wait is the same step as the first lock.

`view[w]` models the Relaxed load of the epoch. The load can read any epoch from
the thread's view to the newest. Views grow only at a spawn and at a lock
acquire, and only the caller's release carries the epoch. A worker's release
carries nothing, which is weaker than the code, so it can only add failures. A
sweep frees every entry of an older epoch, which is the worst case for the front
table.

## Bounds

2 or 3 workers, 1 to 3 levels. Plans of level sizes: `[2, 2]`, `[3, 2, 3]` (a
worker skips a generation), `[2, 3]` (a late spawn), `[2, 1, 2]` (a one-state
level runs on the caller, with no generation). Each level may or may not
collect. One front slot per worker and one expand per generation. The pool requests at least two workers per generation. A failed spawn
can leave fewer than two workers, including none.

## Failed worker spawn

In `spawn_fail_three` the requested counts are two and then three. A spawn may
fail on the first worker, after another worker has claimed or finished the
level, or as the pool grows for the next level.

`trace/interrupt.rs` requests a stop when `spawn_native` returns `None`.
`WorkerPool::run` then subtracts the number of unstarted workers from
`running` under the pool lock and limits `wanted` and the notification loop
to the workers that started. Setting `running` to the handle count would
count an already finished worker twice. The caller still waits for zero
and recovers the level before the stop ends the loop.

`run_spawn_fails` folds the stop request and this locked update into one
step. Only the caller observes the request in this model. Scheduling a
worker before the update covers a worker finishing while the caller waits
for the lock. When the first spawn fails the caller runs the expansion
inline. The pool model abstracts that call as it does for `inline_level`.
It checks the worker barrier, leaving the contents of expansion to the
search model.

`failed_spawn_tracks_live_workers` compares the running count with the
unfinished workers that started. `closing_only_between_levels` now requires
zero even after a failed spawn. The witnesses in `witnesses_spawn` cover
the first refusal, a live claim, a possible refusal after a worker has
finished, and a refusal in a later generation followed by all joins.

## Fairness

Each worker and the caller are weakly fair: a runnable thread eventually runs.
The mutex needs no fairness, because the number of lock acquires is finite.
Spurious wake-ups are possible and bounded, for the same reason; with unbounded
wake-ups, liveness would need a fair mutex. Panics, stop requests, spawn failures
and spurious wake-ups are not fair: they may never happen. Spec `unfair_threads`
shows that liveness does depend on the thread fairness.

## Left out

Rust weak memory beyond the epoch load; a sequentially consistent view of the
pool state is justified by the mutex, since all of it is read and written under
the lock. The contents of `expand_level`, including `search.shared`. Reasoned, not
modelled: the caller holds no `search.shared` guard while it is in `run` or in
`Drop`, so a worker that needs that lock to finish its level cannot deadlock with
it. A panic on the caller inside a one-state level reaches `Drop` in the same
state as an early stop, with every worker parked or on its way to park. Other
thread-locals: `ENVIRONMENTS` keeps only cleared buffers (`environment.rs:61-69`),
`WORKER_ANALYSIS` keeps no arena value, and the rest are counters and flags. The
caller's own front table, whose epoch read is always current. Thread-stack
behaviour in glibc: see `../thread_exit/`.

## Mutations

A scripted copy outside the repository seeds each defect, and each one gives a
counterexample. The job report holds the table. To repeat one, change one rule by
hand, for example drop `lock_view' = epoch` from `run_release`.

| Actions | Rust source |
|---|---|
| worker_lock_and_check, worker_claim_release | worker_pool.rs:93-106 |
| worker_expand_* | value_arena/front.rs:37-67 |
| worker_panic, worker_drop_level | worker_pool.rs:107-111 |
| finish_* | worker_pool.rs:119-125 |
| run_* | worker_pool.rs:155-183 |
| drop_*, scope_end | worker_pool.rs:189-196; worker_search.rs:178-181 |
| level_loop_top, pick_path, inline_level | worker_levels.rs:15,63-72 |
| collect_* | worker_levels.rs:35; value_gc.rs:71-108; value_arena/collect.rs:5-13 |

## Drift check (2026-11-10)

`scripts/ci/check_spec_markers.ts` compared the 10 functions below with their
reviewed revisions: no drift. The diff of the two revisions on `worker_pool.rs`,
`worker_levels.rs`, `value_gc.rs`, `value_arena/collect.rs` and `value_arena/front.rs`
shows step markers, the guard named under the feature in `WorkerPool::drop`,
`export_states` no longer a root in `value_gc.rs` (the report graph keeps no arena
value now), and `FunctionValue::Named` with a second field. None of them changes a
step of `pool.tal`. The model is not changed.

## Modeled Rust functions

`scripts/ci/check_spec_markers.ts` compares each function below with the SHA-256 of its normalized body at
its review (`sha256:`). After a review, `bun scripts/ci/check_spec_markers.ts --print-hash PATH NAME`
prints the hash of the present body; the reason goes after "reviewed:".

- `src/explore/worker_pool.rs` `PoolShared::worker` sha256:7a2cb467cc2d45d54b337a25e31c2eef8e3a8c078a121ff1535c508c1fb34a87
- `src/explore/worker_pool.rs` `PoolShared::lock` sha256:3640eadf6e8481a7e0a355f53c7a5e20d3273f70afb899ac39575feee7189d29
- `src/explore/worker_pool.rs` `Finish::drop` sha256:0ff0a9ac94336d86f6b3811c43c59c8927efb2c3c4340409f6cbf188aa11e9ad
- `src/explore/worker_pool.rs` `WorkerPool::run` sha256:67db191f2c62641116b4233fa5d24f40bacc618f8ffda49bedc5d130ffc3d809
- `src/explore/worker_pool.rs` `WorkerPool::drop` sha256:c423885170040425c0c4dcd39f8e316434a9bfdf927578714fb8cc00725c3cf5
- `src/explore/worker_pool.rs` `spawn_worker` sha256:fb515ddca2f6e0b83f57074ad5525c74eb5ac1e2091af8e5ef3620382b0d27c3
- `src/explore/worker_levels.rs` `Search::expand_levels` sha256:f37f866ac3653e8c8eae234db1d563f0af62da33a5f7f7e7587b06490f6674f7
- `src/explore/value_gc.rs` `Explorer::collect_value_garbage_with_roots` sha256:a3276010373a34de49b49a81e2273b220854616c5c3ba0b2185d7b07ef0391d7
- `src/explore/value_arena/collect.rs` `ArenaStorage::next_epoch` sha256:dc230fc34f6d6ef721b662b1f056122b6ef8c667369b3abbdb310f55cb7b84c6
- `src/explore/value_arena/front.rs` `ArenaStorage::values_from_slice` sha256:2084e812fbfde9c866fc697a034ef9d84832af6017760be83b70db6e223091be reviewed: two later changes added slot tags and changed the entry layout. The epoch check still clears every slot before a read, so the model stays correct. The line numbers in the pool.tal comments for front.rs are older.

## Trace validation

This ties the model to the Rust code, from inside the code, with the method of
Cirstea, Kuppe, Loillier and Merz (arXiv 2404.16075). A self-model proves the
model; a log of a real run shows that one run of the code is a behavior of the model.

Build with `cargo build --release --features spec-trace`. Without the feature each
marker macro expands to nothing. Run with `TALIA_SPEC_TRACE_LOG=<path>`. Each worker
search writes `<path>.<run>.jsonl`. Then:

    python3 scripts/conformance/validate_spec_trace.py --map tests/self/worker_pool/trace/pool_map.json \
      --log <path>.0.jsonl --talia target/release/talia
    bun scripts/ci/check_spec_markers.ts

`trace/pool_map.json` maps each marked action to the log fields that it must agree
with, and lists each unmarked action with a reason. `trace/real_runs.sh` and
`trace/stress_runs.sh` are the real runs. `trace/seeded.py` shows that the check can
fail. `trace/repro_late_break.sh` is the regression for the model error below.
`trace/path_report.sh` says which search path each run takes.

The validator generates one `.tal` file: this model, the log as a constant, and a
position `log_pos`. A marked action also requires that the next entry names it and
that the fields agree. An unmarked action stays free, and a field that the log does
not record stays free. `talia check` then looks for a state where the whole log is
used. A binary search on the goal finds the first entry that no behavior can follow.

### Where each marker sits

A marker under a lock is ordered by that lock. A marker before a lock release is
safe: the next holder takes its number after the release.

| Action | Place | Why there |
|---|---|---|
| worker_lock_and_check | `worker`, head of the inner loop | Under the lock. Records the values that the check reads. One entry for each return of the wait. |
| worker_exit_release | `worker`, before `return` | The guard is still held. It drops on return. |
| worker_claim_release | `worker`, before `drop(state)` | Under the lock. |
| worker_expand_read_epoch | `values_from_slice`, after the Relaxed load | First call since the claim, workers only. The model has one pass for each claim. Optional: a worker may never call it. |
| worker_expand_front | `values_from_slice`, before the epoch check | As above. `stale` is -1 when this call creates the `Front`. |
| worker_drop_level | `Finish::drop`, first line | `work` was declared later, so it has dropped. This is the first code after that drop. |
| finish_lock_and_update | `Finish::drop`, after the writes | Under the lock. The lock, decrement and panic flag are one model step. |
| finish_notify | `Finish::drop`, before `notify_one` | Under the lock. |
| finish_release | `Finish::drop`, last line | The guard drops at the end of the function. |
| level_loop_top | `expand_levels`: exit = 0 after the state limit check; exit = 1 after the loop | The model folds the break at line 24 with the loop condition, so exit = 0 sits after it. Every other way out reaches exit = 1. |
| collect_choice | `collect_value_garbage_with_roots`: each early return, and after `next_epoch` | The two model branches are two places in the code. |
| collect_mark | same, after the marks, before `sweep` | |
| collect_sweep | same, after `sweep` | |
| pick_path | `expand_levels`, after `count` | |
| inline_level | `expand_levels`, after `expand_level` returns | Caller only. |
| run_lock_and_publish, run_release | `run`, end of the block, in that order | Both under the lock. The guard drops at the end of the block. |
| run_spawn | `run`, before each spawn, and after the loop | A child cannot log before its spawn. The model's second branch is the end of the loop. |
| run_notify | `run`, before each `notify_one`, and after the loop | Before, so the woken worker logs later. No lock covers the marker and the call. A worker that finishes fast can park between them, and this notify then wakes it. The log shows that as a wake with no notify, so the validator explains it with a free spurious wake (`--spurious`, default 2). |
| run_wait_lock_and_check | `run`, in the loop before the wait, and after the loop | Under the lock, for both model branches. |
| run_return_release | `run`, before `drop(state)` | Under the lock. |
| run_assert_panic | `run`, before the assert | |
| run_into_inner | `run`, before `Arc::into_inner` | Records the strong count. |
| drop_lock_and_close, drop_release | `WorkerPool::drop`, under the lock | With the feature, a named guard replaces the temporary guard. Without it, the original line compiles. |
| drop_notify, drop_join | `WorkerPool::drop`, each pass, and after the loop | Notify before the call, join after it. |
| scope_end | `worker_search::run`, after `thread::scope` returns | |

### What the check cannot see

- A log shows one run. It says nothing about a run that did not happen, and it
  cannot show that the code can do all that the model allows. Trace replay (the third part of
  the trace validation work) is for that.
- The shared counter is a sequentially consistent write that normal builds do not
  have. It changes the thread timing and adds ordering, so it may hide a race.
- A notify has no observable effect in the log. Only the recheck that follows is
  seen. A spurious wake and a real notify can explain the same log, so a lost notify
  that a spurious wake hides is not found.
- The recorded runs include no panics or failed spawns. The trace map sets
  `spawn_can_fail` to False because there is no dedicated failure marker.
  `spawn_fail_three` checks the failure path independently of these logs.
- The plan comes from the log, so the check does not compare a level size with the
  frontier. The Arc count is seen only at the publication and at `into_inner`.
- The front table has 4096 slots in Rust and one in the model. Only the first pass
  of each claim is logged. The store in the slot (`worker_expand_write`) is free.
- Only `worker_search.rs` has markers. A run with a temporal property, or with
  `--deterministic`, `--tlc-parity` or `--graph`, takes `ordered_search.rs` or
  `parallel_publication.rs` and writes no step log. With 1 worker there is no pool,
  so that log covers only the level loop and the collection.
- With the search markers a log has about 12 entries for each transition. Use the
  feature on small models only: the entries stay in memory until the end of the run.

### Results (2026-11-05)

Real runs on a 16-core Linux machine, at 1, 2, 3, 4 and 8 workers, before the model
fix: 154 logs legal, 1 log not decided (`grow_values` at 8 workers with `--disable-opt
intern-front`: the validator reached its 120 s limit, because each free expand step
multiplies the states). The logs include 38 collections and 62 stale front tables.
No real log contains a panic or a failed spawn. 5 log seeds and 4 model seeds were
all caught. After the fix, the log that failed is legal, and 6 new logs are legal.

Scenarios after the fix, native at 1 and 8 workers and TLC at 4 workers. All counts
agree, and each property has the expected result, except the last point below.

| Scenario | States | Before the fix |
|---|---|---|
| levels_two | 3,952 | same |
| inline_two | 5,206 | same |
| panic_two | 13,878 | same |
| spurious_two | 7,396 | same |
| skip_three | 70,948 | same |
| grow_three | 28,145 | same |
| panic_three | 242,508 | same |
| spawn_fail_three | 32,045 | same |
| stop_three | 144,454 | 143,175 |
| everything_three | 950,070 | 947,437 |

`everything_three` on TLC found the same count, and its 13 safety properties hold.
Its 4 temporal properties have a native result only: TLC reached the 10 minute limit.

All 19 mutations in the scripted copy are still caught, with the same properties.

Model error, found by a real log and now fixed: `level_loop_top` said that the
breaks at `worker_levels.rs:57` and `:60` (the revision of this file) are part of the loop
condition, but they come after the collection. When a timeout passes during a merge,
the log has `collect_choice`, then `level_loop_top` with exit = 1, and the old model
had no such path. Now a stop can also end the loop at `PickPath`. A stop must be set
first, so scenarios with `early_stop = False` keep their state counts. The witness
`stop_after_collection` shows that this path is reachable. A collection before a
stop is safe, so this was not a code bug. `trace/repro_late_break.sh` is the
regression; the validator allows `stop_request` only for a log that needs it.

## Repair 2b, worker side (2026-11-19; the model first)

Parameter `early_joins` (0 in every older scenario, which do not change) is the number of times
the whole run may see a worker stop inside its level because the ledger refused a permit
(`parallel_search/search.tal` models the stop, the saved position and the resumption). Here the
stop is `worker_expand_yield` (an `env action`, not fair: it may never happen): the worker drops
the level and does `Finish` like a worker that ran to the end, and holds no lock. `run` returns
with `partial` set, level not advanced. The caller then does `early_move` with a check
(`move_when_no_worker_is_in_the_level`): `running == 0`, `arc_refs == 0`, the pool lock free and no
worker in the level or in `Finish`. The loop goes on with the same level; it may collect (the
value arena) and `run` starts a new generation, which resumes the level.
Properties: `unfinished_level_is_resumed`, `no_run_ends_with_a_level_unfinished`,
`early_return_after_all_finished`, `move_when_no_worker_is_in_the_level`, and the older ones still
hold with a stop in the level (scenarios `early_two`, `early_three`, `early_stop_two`). Witnesses:
`worker_stops_while_peer_expands`, `move_between_two_runs`, `resumed_level_runs_to_the_end`,
`move_then_collection`. Mutants (`early_mutations.py`): q01 `run` returns before every worker
stopped, q02 an unfinished level counted as done, q03 the resumption is not a new generation (a
hang), q04 the refused worker parks inside the run (a hang). Not modelled: a permit refusal at
other points than the start of `expand` (the model has one expand per generation).
