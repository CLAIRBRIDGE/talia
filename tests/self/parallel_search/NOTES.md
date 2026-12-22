# TALIA parallel BFS model

Revision: the reviewed code (each function in "Modeled Rust functions" records the hash of its reviewed
body), plus `frontier-order` from a later revision: direct mode sorts the
next frontier by assigned ID at 2 or more workers (now `next_level` in worker_store.rs), and
`frontier_in_id_order` checks it. `serial_level_order` still reads the merge
order before that sort. The model predates the worker pool: the level barrier
below is one atomic step. `tests/self/worker_pool/pool.tal` checks the pool's
barrier on its own; the models are not a combined proof. Bounds: W = 2 or 3; 1-worker smoke case. Initial states
are [0,1]. Narrow graph: reachable states 0..3. Wide graph: 0..4. Both include
shared successors and self loops. States 2 and 3 collide with state 0;
state 4 uses an initially empty fingerprint bucket. Exact comparison is used.
Both get/insert and Entry lookup paths scan primary/collision slots under a lock.
Rust spawns min(W, frontier length) workers; inactive model workers are joined.

[The claim and join model](claim_join.tal) covers two separate cases. One
nonempty part can hold two states in reverse ID order. Near the ID ceiling,
three workers can compete for the last available ID. The model uses four IDs,
checks early and late allocation, and requires each rejection to return a
ticket and release the shard before reporting failure. Run `just test-unit native`
for these checks and the worker pool and disk pressure regressions.

`ref0`, `ref1`, `ref2` compute serial BFS levels from constant `graph`.
`serial_id(s)` counts earlier-depth states and smaller keys at the same depth.
These graphs close within that bound. `serial_level_order` checks cumulative
ID order and next-frontier order at each joined level. It is deliberately
unconditional, so direct-mode cases expose the requested contract gap.

Direct mode models worker_search.rs. Ordered mode uses deterministic destination
order. Independent edge preparation is scaled below its real 8192-edge threshold.
Combining that preparation with deterministic publication is a conservative
composition: current dispatch does not select that combination. Edge payloads
and their evaluation are abstracted, so this checks state publication order.

State bytes are integers. Local evaluations return successfully. A collision
slot read is one step; private bookkeeping under one mutex is folded into its
slot insert. `rows` means a pending local row or a graph row. Assigned IDs can
be seen before merge; other workers do not read those rows. The level barrier
is scoped-thread join. Initial checks finish before expansion; direct-path
successor checks finish before enqueue. `checked_before_expand` applies to the
direct path. Shared merge has explicit acquire/release; uncontended final
publication after join omits the coordinator's lock.

Weak fairness applies to each worker and publisher action. Finite critical
sections need no strong fairness or fair-lock assumption. Returned calls
stutter explicitly; other deadlocks remain errors. Budgets, cancellation,
constraints, views, symmetry, fingerprint-only mode (but for the flat table of
the worker path: see "The flat seen table"), disk row merging, GC,
panics and Rust weak-memory effects are outside this model. Cancellation is
checked separately; the models are not a combined claim/cancel proof.

Every operation has a source comment. Main groups:

| Actions | Rust source |
|---|---|
| worker_initial_check* | worker_initial.rs:3,53 |
| worker_search_run_fetch, expand, expand_next | worker_search.rs:175,345,354 |
| claim_fingerprint_until*, claim_entry_until | visited.rs:185-287 |
| seen_entry_reserve, seen_entry_assign | visited.rs:20,31 |
| worker_store_store_fetch_add, store_pending | worker_store.rs:22,64 (the ID at the claim: with `claim_id` the ID is read from the entry) |
| worker_checks_successor, expand_enqueue | worker_checks.rs:58; worker_search.rs:388,394 |
| worker_store_merge_worker*, merge_states | worker_search.rs:195-219; worker_store.rs:129 |
| search_level_candidates | search_level.rs:112 |
| parallel_publication_edge, prepare | parallel_publication.rs:82,108 |
| ordered_search_run_* | ordered_search.rs:156-422 |
| search_lifecycle_next_frontier, run_return | search_lifecycle.rs:163; worker_search.rs:254 |

The counts and traces of these runs are not kept in this repository.

## Batches and stops (2026-11-10)

These parts copy the code of 2026-11-10. The rest of the model copies the revisions above.

- Batches (`expansion.rs:368-487`). An ordered level of n states is split into
  batches of `min(W, n) * 256` states. Each batch has its own counter, its own count
  of workers (the chunk rule on the batch), and its own join. Parameter
  `batch_states` is the 256, scaled down as `block` is. `batch_end` is the end of
  the current batch: a fetch and a block stop there. `expand_level_with_pool_batch`
  is the join of one batch and the start of the next. Direct mode has no batches
  (`worker_levels.rs`), so there `batch_end` is the level size. The old scenarios
  set `batch_states = 256`, so each of their levels is one batch, as before.
- The stop between batches (`expansion.rs:483-489`). The only check between two
  batches is the memory check: transient bytes over the limit end the level, and
  `search_level::candidates` makes it an error, so the level is not published.
  `expansion_memory_stop` (parameter `may_stop`) goes to phase 7, a stopped run.
  The deadline has no check between batches: `expand_state` reads the clock for
  each state, and `spill/ordered.tal` models that.
- The `--tlc-parity` stop (`search_lifecycle.rs:135-146`, `ordered_search.rs:108`).
  `search_level_candidates` keeps the first state with no successor, in ID order,
  as `graph.deadlock` does, and stops when that state comes before the first ID of
  the level that was just checked. Parameter `parity`; graph `deadlock_graph`
  (parameter `with_deadlock`).
- Ghost state for the new properties: `visits` (how often each frontier position
  of the level was visited), `expanded` (the states whose checks ran: in ordered
  mode a state is checked when it is expanded), `parent` (the publisher's first
  source), `stop_reason`.
- New properties. `each_position_once`: no position is visited twice, and after
  the level barrier every position was visited once. `parity_stop_after_earlier_states`:
  at a parity stop, every initial state and every state whose parent comes before
  the deadlock state was checked: these are the states that TLC generates before it
  expands the deadlock state. `every_worker_ends` now also accepts phase 7; phase 7
  is unreachable unless `may_stop` or `parity` is set, so the old scenarios check
  the same statement as before.
- Three invariants have a new form with the same meaning, so that the large models
  of the validator stay linear: `unique_ids` compares two set sizes in place of all
  pairs, `dense_ids` takes a set difference in place of a search for each ID, and
  `frontier_in_id_order` and the level order in `search_lifecycle_next_frontier`
  compare neighbours in place of all pairs (the order is transitive).

`error_rank` is not in this model. It is `graph_read::check_rank` (parent ID plus
one) or the expanding state's ID plus one, a pure function of the parent record and
of the state that fails. It has no interleaving and no level. `result_logic/` takes
the rank as an input of the result chain, so the rank logic belongs there. What
this model adds is the parent record: `parent` is the first source in publication
order, and `parity_stop_after_earlier_states` uses it.

## The flat seen table (2026-11-14)

`--fingerprint` mode on the worker path keeps its seen states in a flat table per shard
(`src/explore/visited/flat.rs`; its module comment states the algorithm). Parameter `flat` selects it; the old scenarios
set it to False and keep their counts. The claim is the insert under the shard lock: the
worker whose insert adds the state wins it and stores it, with no claim block and no
reserve step.

- Data. A shard is a bucket. The fingerprint of state s is `(fingerprint[s], s)`: states
  0, 2 and 3 share shard 0 and their first word. `cells[b]` maps each slot to its two
  words; `empty_cell` is an empty slot, `(hi, -1)` a slot with only `hi` written. A shard
  starts with 2 slots. The capacity rule is the dense layout of the code (dense seen
  table, 2026-11-19; `flat.rs` `load_limit` and `next_cap`; `denseLayout` in
  `proofs/Talia/Search/FlatTable.lean`) with the bucket scaled from 4 slots to
  `bucket_slots` = 1: `limit(cap)` = 7/8 of the slots, and a growth adds `bucket_slots`
  slots for each started eighth of its buckets. So shard 0 grows from 2 to 3 slots at its
  second state and from 3 to 4 at its third (two growths, the old and the new table
  alive together in `cells` and `grown`); `home` puts states 2 and 3 on one slot at 3 and
  at 4 slots, so a probe passes a full slot. The bucket-wise probe of the code is the same
  walk over consecutive slots from a start that is a multiple of the bucket, and the proof
  holds for every home function. In the code every table starts with one bucket, climbs to the seed of its shard (16 neighbours,
  16 seeds; times four, then the seed) and then follows this rule; the model gives every shard 2 slots
  and starts in the dense phase.
- Steps. `claim_fingerprint_until_lock` (the shard lock, as before); `flat_probe` (the
  linear probe, whole, under the lock); when the shard already holds `limit(cap)` states,
  `flat_grow_start` and one `flat_grow_move` for each old slot, after which the new
  table replaces the old one and the insert probes again; `flat_write_hi`,
  `flat_write_lo` (two steps: only the lock keeps a reader from the slot between them;
  the second step is the win); `claim_fingerprint_until_unlock`; the winner takes its id
  (`worker_store_store_fetch_add` records it in `claim`, which is a ghost here: the table
  holds no id, and there is no assign step).
- `flat_probe_unlocked` is NOT code: a read without the shard lock, off
  (`unlocked_read = False`). Mutant m19 turns it on.
- Properties. `inserted_is_member`: a state that was inserted stays a complete member
  (growth loses none). `load_rule`: no shard holds more than `limit(cap)` states.
  `found_is_member` (ghost `found_ok`): a state that a worker takes as found is a complete
  member. The old properties keep their meaning: `no_double_claim` (one winner),
  `complete_reachable`, `unique_ids`, `dense_ids`, `frontier_in_id_order`.
- Witnesses (spec `flat_witnesses`): `two_workers_meet_on_one_slot` (one worker has
  written the `hi` word of a slot, another waits for the lock of that shard for the same
  state) and `a_worker_waits_on_a_growth`. In the other scenarios each is the initial
  state, because `fair_search` checks every property.
- Results (native, 2 workers, 2026-11-19, with the dense capacity rule): flat_two 6,238
  states, 10,757 transitions; flat_three 344,108 states, 840,005 transitions. Every property
  holds, except `serial_level_order`, which fails in the direct scenarios by design. Both
  witnesses are reachable in both scenarios. The same binary on the model before the dense
  rule (doubling, 3/4): flat_two 5,986 / 10,289, flat_three 343,472 / 838,781 (the 2026-11-14
  counts of 5,596 and 311,708 were of an older model). Scenarios without the flat table keep
  their counts (direct_two 4,732, smoke 81); disk_flat_three 11,656 to 12,292 states,
  midlevel_flat_three 12,232 to 12,868. In midlevel_flat_three the witness
  `midlevel_move_in_progress` is Unreachable before and after the change.
- Mutants (`trace/mutations.py`, scenario flat_two): m17_growth_loses_a_slot (growth does
  not move old slot 0) is caught by `inserted_is_member`; m18_two_winners (the shard lock
  does not exclude) is caught by `inserted_is_member`, and the run then stops at a map
  error of the model, because two workers grow one shard at once; m19_half_written_match
  (the read without the lock, with a match test that takes `(hi, -1)` as the state) is
  caught by `found_is_member`.
  m25_growth_one_state_late (the shard grows when it holds `limit(cap) + 1` states, not
  `limit(cap)`, 2026-11-19) is caught by `load_rule`; its run then stops at a model error
  (`set.min` of an empty set: a probe in a full table). All four were run on the dense
  rule and are caught as named.
- Not in this model: the fingerprint (0, 0) (a flag of its shard in the code, tested by
  `visited::flat::tests`) and the shard count. The trace maps set `flat` to False
  and hide the flat actions: a log of a `--fingerprint` run is not validated.
- The functions `FlatSeen::insert` and `FlatSeen::grow` (`src/explore/visited/flat.rs`) and
  the changed `prepare` (`worker_successor.rs`), `Search::expand` and `Search::store` are
  not in the list below yet: each needs a `reviewed <rev>` line with the commit of this
  change, which the job did not make.

## The level on disk (2026-11-14)

After the spill decision, the level of the worker path is a level file in ID order, and it is read
and expanded in chunks (`src/explore/level_file.rs`). Parameter `disk` selects this; the old scenarios
set it to False and keep their counts.

- Chunks. In direct mode on disk, `level_batch` gives chunks of `batch_states` positions. A chunk has
  the cursor and the fetch of a level in RAM. Its end is the batch join `expand_level_with_pool_batch`,
  which the ordered mode had already. At the join every worker has given its part (the three merge steps).
- The join publishes the rows of the IDs that the chunk reserved (`published`), and appends the chunk's
  new waiting states to the level file in ID order (`segment`, `in_id_order`). The level end
  (`worker_store_merge_states`) does the same for the last chunk. The next level is the file.
- `level_chunk_stop` (with `may_stop`): a stop at a chunk join publishes the chunk first, then the run
  ends with work left (phase 7).
- New invariants. `level_file_in_id_order`: the file is in ID order. `level_file_is_the_level`: at the
  level end the file is the level that the RAM search makes (`by_assigned_id` of the parts).
  `rows_before_next_chunk`: every ID reserved before the current chunk has its row. `stopped_chunk_published`:
  after a stop every reserved ID has its row.
- Scenarios: `disk_two` (chunks of 1, 2 workers), `disk_three` (chunks of 2, 3 workers: level 0 is one
  chunk with two workers), `disk_one`, `disk_flat_three` (the flat table), `disk_two_stop`, and
  `disk_four`: parameter `four_initial` gives four initial states, each with one new successor (states 4
  to 7), so with chunks of 2 positions and 2 workers the first chunk of level 0 is not its last. Its join
  publishes and writes the states that two workers made, in the middle of the level, and the next chunk
  of the same level then fetches. `four_initial` also makes `nodes` 0..7 and gives states 5, 6 and 7 the
  fingerprints 2, 1 and 0; the initial `slots`, `next_id` and the bound of `init_cursor` come from `ref0`,
  so the other scenarios start in the same state as before.
- Results (native): disk_two 91 states, disk_three 8,011, disk_one 112, disk_flat_three 10,820,
  disk_two_stop 117, disk_four 14,016. Every property holds, except `serial_level_order` in
  disk_three, disk_flat_three and disk_four, by design as in the other direct scenarios. The old
  scenarios keep their counts.
- Mutants on disk_four (a copy of the model, not in the tree); each is caught at the join in the middle
  of level 0 (`expand_level_with_pool_batch`, step 43 of its trace):
  - the chunk records in state order in place of ID order (both appends): `level_file_in_id_order`,
    `level_file_is_the_level`, `frontier_in_id_order`;
  - a join that does not publish the rows of its chunk: `rows_before_next_chunk`;
  - the chunk records in the order of the workers' parts (both appends; 17,558 states):
    `level_file_in_id_order`, `level_file_is_the_level`, `frontier_in_id_order`.

## Modeled Rust functions

`scripts/ci/check_spec_markers.ts` compares each function below with the SHA-256 of its normalized body at
its review (`sha256:`). After a review, `bun scripts/ci/check_spec_markers.ts --print-hash PATH NAME`
prints the hash of the present body; the reason goes after "reviewed:".

- `src/explore/visited.rs` `SeenEntry::reserve` sha256:7cff9649f4033a4aec575a6d8a6eec803c59e12ada4bc068bc431dd7e48e3d54 reviewed: A preassigned ID starts with UNRESERVED set. One successful compare_exchange clears that bit and preserves the ID. The pending sentinel still has one winner. Both paths model seen_entry_reserve.
- `src/explore/visited.rs` `SeenEntry::assign` sha256:b5a010013cf381d94a511d6f861b1429d0a839a4032efdebc619ced616ff8567
- `src/explore/visited/claims.rs` `Visited::claim_with_fingerprint_until` sha256:315a59e07c2cbf8863c6efaa95a9156682ec3405293725fb56ba1e0a95c954c7
- `src/explore/visited/claims.rs` `Visited::claim_fingerprint_until` sha256:dd7f9656ab11f313045c3b6e8481746512ebd097ea768612fd90db06a0df4745
- `src/explore/visited/claims.rs` `Visited::claim_entry_until` sha256:63ea07ae3220dcfe2993a1c44fc7dcfe834bd1a8b904d72476852da943f9af5b
- `src/explore/worker_store.rs` `Search::store` sha256:3016a66fda4c910d5f7163095e8759ac0624f51f1cfc0ea8266e68101c105f21 reviewed: only the label memo changed. The ID and assign steps are the same.
- `src/explore/worker_store.rs` `Search::merge_worker` sha256:4fc52e3d8ba86c4113c7e6bd67c93ebbefd3734612d68bdc71616df4fee13808
- `src/explore/worker_store.rs` `Search::merge_states` sha256:c757f5338edb9438ad922fd48e8cb4df14708cc7e251daea29289675934b7d76 reviewed: the worker takes its entry at the fetch and the merge builds the next level from per-worker parts; the fetch, claim, store and enqueue order and the next-level order are the same.
- `src/explore/worker_expand.rs` `Search::expand` sha256:f4e90227c5a892b74b2e3c46dd8ff9b5a496a953c7a0ed9777e422d5609c03c7 reviewed: kept frontier values and a recorded stop after a cancelled comparison. The model has neither; the claim, reserve, store and enqueue order is the same.
- `src/explore/worker_successor.rs` `prepare` sha256:5488492e8ed47ce58e178f55038d1179cca0174ea2f99d6c457272fb90ab16ad reviewed: fast paths when no constraint applies, and a test-only cancel. The claim step is the same.
- `src/explore/worker_levels.rs` `Search::expand_level` sha256:683f234e29c5c71d229344016bffaabf49fc49be24ee20ff73c1312e10e8664f reviewed: the worker takes its entry at the fetch and the merge builds the next level from per-worker parts; the fetch, claim, store and enqueue order and the next-level order are the same.
- `src/explore/worker_levels.rs` `Search::expand_levels` sha256:cb48644088071429a7ec1437526edf30bc104d0172d11e6cbfdbd1499953e27f reviewed: the worker takes its entry at the fetch and the merge builds the next level from per-worker parts; the fetch, claim, store and enqueue order and the next-level order are the same.
- `src/explore/ordered_search.rs` `run` sha256:48abc061af832b16fa407d8bee6eb1b56a53252b211c6758029807ac15463e0b reviewed: since the earlier review, the step markers, the report graph capture (`capture_state`, `capture.edge`) in place of `export_edges`, the label rule for a capture, `edge_heap_bytes`, and `arrival_order` without `diag_no_order`. None of them changes a claim, an ID or the publication order. The `--tlc-parity` stop is modeled (`search_level_candidates`); `error_rank` is not (see "Stops").
- `src/explore/expansion.rs` `with_worker_pool` sha256:5a59df3a07b0eff327486be1d79405fd00184a67e385894ae05837e11c55c7c7 reviewed: dynamic blocks of 16 replaced fixed chunks. `search.tal` now models the blocks (`block`).
- `src/explore/expansion.rs` `expand_level_with_pool` sha256:a7440653a61b784c2f6ee372bbe330d9b08d39cef5d9b9c87cd5e91eab1d15ff reviewed: the dynamic path. The chunk rule stays, and `search.tal` now models it (`active_workers`). The batches of this function are modeled since 2026-11-10 (`batch_states`, `expand_level_with_pool_batch`, `expansion_memory_stop`).
- `src/explore/expansion.rs` `expand_state` sha256:8a40e2cea0baa5fa2b432b8afc2eb518561327244bee624550f9c08024c4e096
- `src/explore/successor.rs` `prepare_until` sha256:55d15f421717faf70c2b83efd0e12281e09c3e822cb578ac65a140ab2b03e0df
- `src/explore/search_level.rs` `candidates` sha256:c8e9a2c2670b2ca85bbf6c255554f705c6d6307d50e358d736a164895f8232fd reviewed: only `error_rank` was added.
- `CandidateOrder::order` is removed. The ordered search publishes the candidates in discovery order (sources by ID, transitions in order), also under `--deterministic`.
- `src/explore/parallel_publication.rs` `prepare` sha256:b956fb0c64b3ed1716a453ad8fa90537563a5ad8e9d6bf31a3c31f7218fb829a
- `src/explore/parallel_publication.rs` `enabled` sha256:ebdcb92a785c69b1d4be67e30f9f87d8efe1a3a67cbe2aead63bf29304aca9b9
- `src/explore/search_lifecycle.rs` `parity_decided` sha256:a4d482047918da0cf03db2624382285617820f0e7f045480568ddd27663e712f reviewed: a new stop for `--tlc-parity`, after the first review. Modeled since 2026-11-10 in `search_level_candidates`.
- `src/explore/worker_initial.rs` `check` sha256:64d718c626be776fd1e10fa37fd4ee22d06e0a639a79d3523bb787063a9c72b6
- `src/explore/worker_initial.rs` `check_range` sha256:208d1665540831111c651184bfe4d9670c7bdd27212ac36fdb282a89bfd35782
- `src/explore/search_lifecycle.rs` `next_frontier` sha256:70760d5160adbf6ba9d1d2f23d5cb8c1aea1a8c6ecad4b0bac3918e50f846d0f reviewed: only the signature changed.

## Trace validation

See `../worker_pool/NOTES.md` for the method and the log. This section adds what is
special to this model. `trace/search_map.json` covers direct mode (`worker_search.rs`).
`trace/ordered_map.json` covers ordered mode.

The generated model takes three constants from the log, because the real model
decides them: the graph, the initial states, and the node names. A node is a state's
assigned ID. A state's identity in the log is the first half of the fingerprint of
its encoded bytes, and the validator maps it to a node. The generated file also has
wider integer ranges and a bucket for each node. `search.tal` stays the same.
Use `--exact` for recorded-model runs. The marker's byte hash identifies a log entry;
it is not an incremental seen fingerprint or a spilled replay check.

### Where each marker sits

| Action | Place | Why there |
|---|---|---|
| worker_search_run_fetch | `expand_level`, after `fetch_add` | In an atomic section. Records the index and the state. |
| worker_search_expand | `prepare`, before the claim; `expand`, after the loop (exit) | The state bytes exist here. The exit is the model's second branch. |
| claim_fingerprint_until_lock | `claim_fingerprint_until`, `claim_entry_until`, after the shard lock | Under the lock. A shard lock is wider than the model's lock for one fingerprint, so each real order is legal. |
| claim_fingerprint_until, claim_entry_until | the result of the primary lookup | `found` is 0 for absent, 1 for equal, 2 for another key. |
| claim_fingerprint_until_collision | each collision slot, and after the scan | No real run reaches this: it needs two states with one fingerprint. |
| claim_fingerprint_until_insert | after the insert, under the lock | The model folds the private bookkeeping into this step. |
| claim_fingerprint_until_unlock | before each `return` that keeps a claim | The guard drops on return. |
| seen_entry_reserve | `expand`, after `reserve` | In an atomic section. |
| worker_store_store_fetch_add | `store`, after the ID | In an atomic section, only when the store takes the ID. With `claim_id` (the ID at the claim) the ID was taken at the claim: the step reads `entry_id` and takes no atomic section. |
| worker_store_store_pending | `store`, after the push | Private to the worker. |
| seen_entry_assign | `store`, after `assign_pending` | In an atomic section. |
| worker_checks_successor | `expand`, after `record_checks` | Only a new state is checked. |
| worker_search_expand_enqueue | `expand`, after `next.push` | Private to the worker. |
| worker_search_expand_next | `expand`, end of the loop body | |
| worker_store_merge_worker_lock, worker_store_merge_worker, worker_store_merge_worker_unlock | `expand_level`, under the `shared` lock | The unlock marker is the last line before the guard drops. |
| worker_store_merge_states | `expand_levels`, after the workers return | The level barrier ends here. The barrier stays one model step. |
| search_lifecycle_next_frontier | `expand_levels`, after `frontier = next` | Records the size. The next fetch records the order. |
| worker_search_run_return | `worker_search::run`, after the levels | Records `stopped`. A run that stopped is outside this model, and the validator gives no verdict. |

An atomic section is one global lock around the atomic write and its marker. It
exists only with the feature. A marker cannot be atomic with an atomic write, so
without it the log could show two fetches in the wrong order. This lock orders those
writes, which normal builds do not do, so a log says nothing about their weak memory.

### Ordered mode

`trace/ordered_map.json` covers `ordered_search.rs` and `parallel_publication.rs`.
Every path through them writes a log: a temporal job with no fairness, any temporal job
at 1 worker, `--deterministic`, `--tlc-parity`, `--graph`, and a temporal job with a
fairness clause at 2 or more workers. `#run` has `ordered = 1`. The other map gives no
verdict on such a log, and this map gives none on a log of the worker search.

The model's publisher walks the nodes upward, so a node's number must be the order
of publication. The validator computes that number without the assigned IDs, so the
logged IDs and `serial_level_order` check the real order. Current runs use serial
discovery order, including `--deterministic`. The adapter starts with the initial fetch
positions and walks the logged successor lists in order. Older logs with
`arrival_order = 0` use the destination bytes from `#state`.

| Action | Place | Why there |
|---|---|---|
| worker_search_run_fetch | `with_worker_pool`, before each visit, and when the fetch finds no work; `expand_level_with_pool` for one worker | An atomic section holds the fetch and the marker of the first position of its block. The model folds them. |
| worker_search_expand, worker_search_expand_next | `prepare_until`; `expand_state`, before the last return (exit) | The claim is in between, with the markers in `visited.rs`. |
| worker_store_merge_states | `run`, after `ordered_level::expand` returns | Workers have joined for the whole level or for one publication batch. |
| search_level_candidates | `run`, after `search_level::candidates` returns a value | |
| parallel_publication_edge | `prepare`, in each publication thread | Only for levels of 8192 candidates or more. The model has one step for a destination, so the validator keeps the first candidate of each. Otherwise this step is free, in one order: edges are independent. |
| parallel_publication_prepare | `run`, after `prepare`, on both specializations | |
| ordered_search_run_id, push, assign, enqueue | `run`, at `states.len()`, after the push, after `seen.assign`, after `next_frontier.push` | One thread publishes, so each marker is in order. |
| ordered_search_run_published | `run`, after the publish loop | |
| search_lifecycle_next_frontier | `run`, after `frontier = next` | |
| worker_search_run_return | `run`, after the loop | With `stopped` set, the ordered validator checks only the prefix before this return. |

`TALIA_SPEC_TRACE_EDGE_THRESHOLD`, with the feature only, lowers the 8192, so a small
model reaches the publication threads.

Free in this mode: the three merge steps (an ordered worker sends on a channel, and
`local_next` is empty), the direct-mode reserve and store steps, the initial checks,
and the publisher's walk (`ordered_search_run_next`): it only moves forward, so a real
order that differs cannot be followed.

Model edits from real logs (2026-11-05). Each log was NOT LEGAL before the edit and is
legal after it.

- Block fetch. `expansion.rs` claims 16 positions with one `fetch_add`, and the worker
  visits them in order. The model took one position for each fetch. Evidence:
  `shape_wide.tal --workers 2`: entry 71, `worker_search_run_fetch` index 16, source
  -1, while the model's cursor is at 4. New: parameter `block`, state `block_left`. It
  is 1 in the direct scenarios and in `ordered_two` and `ordered_three`, so their counts
  stay; the new scenario `ordered_three_block` has 2. The validator uses 16.
- Workers of a level. `expansion.rs` sends one chunk of `ceil(n / min(W, n))` states to
  each worker, so a level of 6 at 4 workers uses 3. The model used `min(W, n)`.
  Evidence: `tiny_counter.tal --workers 4 --deterministic`: entry 224,
  `worker_store_merge_states`, while model worker 3 has no fetch. New: `active_workers`.

Neither edit is a code bug. The second shows a small waste: one worker stays idle on
that level, though the dynamic path could use it.

### What the check cannot see

- The graph comes from the log, so the check does not test the successor function.
  It tests what the search does with the successors.
- The recorded exact runs exercise no collisions. The
  bucket for each node is a fact of these runs, not a test of the bucket code.
- `shared` lock steps other than the merge, the checks, and the kept values are not
  modeled. Initial checks are free. The direct validator declines stopped runs.
  An ordered prefix check does not verify the stop or the work left over.
- A run with constraints, a view or symmetry is not covered. The state's identity
  uses the encoded bytes, not the key.
- With dynamic expansion, a full batch has 256 sources per active worker. A fetch
  after a merge in the same level distinguishes per-batch publication from one
  publication at level end. Each publication requires all workers to have joined.
  The next batch resets candidate and edge preparation state and keeps the
  partially built next frontier. Single-batch levels look identical on both routes.
  A stopped trace checks only the recorded prefix. Dynamic expansion disabled,
  inconsistent publication modes and observed deviations from the normal batch
  width or worker count give no verdict. Logs lack explicit worker reduction and
  test-hook width settings. Use normal pools and the default width.
- Ordered mode does not log the checks and the edge data inside the publish loop.

### Results (2026-11-05)

Real runs at 1, 2 and 4 workers on `trace/shape_graph.tal`, `trace/shape_wide.tal` and
`../worker_pool/trace/tiny_counter.tal` (and `stop_early.tal` once), each log
validated: 75 legal with the default options, `--disable-opt visited-entry` (the other claim path) and `--disable-opt
frontier-values`. With `--max-states 5` the run stops, and the validator gives no
verdict, as it should. With `--disable-opt frontier-order`, 7 logs are legal and 2 are
not (`tiny_counter` at 2 and 4 workers): the first fetch that does not follow the
assigned ID order. The model has no such switch and always sorts, so this is correct
and it shows that the check sees the frontier order. 6 log seeds and 4 model seeds
were all caught (`trace/seeded.py`). This work found no error in the model, and
`search.tal` is not changed.

### Ordered results (2026-11-05)

Real runs at 1, 2 and 4 workers, 3 repeats, 252 logs, all legal, `serial_level_order`
included:

| Set | Path | Logs |
|---|---|---|
| the 10 models of `result_logic/repros` that had no log | `ordered_search` | 90 |
| `shape_graph`, `shape_wide`, `tiny_counter`, `assert_expect_deadlock`, `invariant_deeper` with `--deterministic`, `--tlc-parity`, `--graph` | `ordered_search` | 135 |
| `fair_counter`, `fair_small` | `ordered_search` at 1 worker, `parallel_search` at 2 and 4 | 18 |
| `fair_counter` with `TALIA_SPEC_TRACE_EDGE_THRESHOLD=1` | publication threads at 2 and 4 | 9 |

18 of these runs stopped: `type_failure_other_job` (9, a tool error) and
`invariant_deeper --tlc-parity` (9, the stop one level after the deadlock). Each is
legal as a prefix: the log ends before the model would. So the model needs no stop
path for this check, and `search.tal` has none. The check does not test the decision
to stop, or `error_rank`.

Scenarios after the edits, native at 1 and 8 workers and TLC at 4 workers. All counts
agree. `direct_two`, `ordered_two` and `ordered_three` also match a run of the model
before the edits; the others were not compared. `serial_level_order` fails in the direct
scenarios by design, as before. ordered_two 2,038, ordered_three 26,199, direct_two and
entry_two 4,142, direct_three and entry_three 90,926, smoke 81, ordered_three_block
13,985 (new).

Seeds (`trace/seeded_ordered.py`): 5 log seeds, one of which breaks the publication
order, and 4 model seeds. All were caught at the entry that the seed changes.

Mutations (`trace/mutations.py`), new with this work: m01 to m07 are caught by the
model's properties, including `serial_level_order` for the publication order. m08, m09
and m10 change only how a worker takes its work. No property of the model catches
them. The validator catches them on a real log (the model seeds above).

Mutations after the batch work (2026-11-10, native at 4 workers; each run
gives the failure named here):

| Mutation | Scenario | Caught by |
|---|---|---|
| m01 to m07 | as before | as before (m02 a deadlock, m04, m05 and m07 a counterexample before a range error) |
| m08_block_position_repeated | ordered_three_block | each_position_once, parent_is_first_source |
| m09_block_ignored_by_cursor | ordered_three_block | each_position_once |
| m10_chunk_rule_ignored | ordered_three | none: equivalent for the model (below) |
| m11_last_batch_dropped | ordered_two_batch | each_position_once |
| m12_stop_publishes_partial_level | ordered_two_batch_stop | each_position_once |
| m13_block_crosses_batch | ordered_two_batch_block | each_position_once |
| m14_parity_stop_in_deadlock_level | ordered_two_parity | parity_stop_after_earlier_states |
| m15_parity_stop_before_checks | ordered_two_parity | parity_stop_after_earlier_states |
| m16_parent_is_last_source | ordered_three | parent_is_first_source |

m08 and m09 (listed in the trace validation work as "caught only by the validator") are now caught by a model
property, `each_position_once`: m08 visits one position twice and skips the next; m09
gives two workers the same position. m10 cannot be caught by any property of this
model. With the chunk rule ignored, a batch starts `min(W, n)` workers in place of the
chunk count. Every started worker takes positions from the one shared counter, so the
extra worker either takes positions that another worker would have taken or finds the
counter at its end. The set of visits, each claim, each ID and the publication order
stay the same; only which thread visits a position changes. Every property of the
model is a statement about those, so each one has the same value. The validator sees
the difference, because a real log names the thread of each fetch (model seed
"chunk rule ignored", `trace/seeded_ordered.py`).

m14 first went uncaught: the first form of `parity_stop_after_earlier_states` looked at
published states only, and a stop in the level of the deadlock leaves the next states
unpublished. The property now names every successor of a state before the deadlock
state, published or not, which is what TLC generates.

### Batch results (2026-11-10)

Models: `trace/wide_level.tal` (two levels of 520 states: three batches at 1 worker,
two at 2 workers, one at 4) and `trace/wide_level_one.tal` (two levels of 260 states:
two batches at 1 worker). The validator runs the generated model with
`batch_states = 256`, the code's value, and no longer refuses a level with batches.
`TALIA_SPEC_TRACE_EDGE_THRESHOLD` is not used: the batches are in the expansion, and
the threshold is for the publication threads.

Three changes to the validator and the map made these logs checkable. Each one was
named by reading the generated model after a first run of the 2-worker log ran out
of memory (101,506 states, then 112,076, against 15,159 now):

- `hidden_require` of `parallel_publication_edge` now starts with the action's own
  guard, so its quadratic part runs in phase 3 only.
- `validate_spec_trace.py` applies a `hidden_require` to a hidden action too.
  `worker_store_merge_worker_lock` waits until every worker of the batch is done: in
  ordered mode the merge steps write only the worker's `pc` and `shared`, which no
  logged step reads, so every behavior that follows the log can be reordered so.
- `ordered_search_run_next` (the publisher's walk) stops when no candidate is
  pending: it writes only `pub_cursor`, which is read only in phase 4 and reset at the
  next merge. Before, each walk length past the last candidate made one copy of the
  whole next level.

The first change has the same meaning. The other two are reductions: they remove only behaviors that differ from a kept one by the
order of steps that do not read each other's writes. `each_position_once` is now in
the check list of both maps.

Real logs with `--deterministic` (ordered mode), each one validated:

| Model | Workers | Logs | Verdict | Entries | Model states |
|---|---|---|---|---|---|
| `wide_level_one.tal` | 1 | 1 | legal | 6,263 | 7,583 |
| `wide_level.tal` | 1 | 3 | legal | 12,505 | 15,133 |
| `wide_level.tal` | 2 | 3 | legal | 12,507 | 15,159 |
| `wide_level.tal` | 4 | 3 | legal | 12,507 | 15,271 |

At 1 worker each 520-state level has three batches (256, 256, 8), at 2 workers two
(512, 8). At 4 workers a batch holds 1,024 states, so each level is one batch: the
4-worker logs check the batch path with one batch only. A real 4-worker log with
several batches needs a level of more than 1,024 states, and its validation was not
tried. The model scenarios `ordered_two_batch*` cover several batches with 2 workers.

With `--tlc-parity`: `wide_level.tal` at 2 workers is legal (12,507 entries, 15,159
states) and `wide_level_one.tal` at 1 worker is legal (6,263 entries, 7,583 states).

After the map and validator changes, the earlier ordered logs still pass:
`shape_graph`, `shape_wide` and `tiny_counter` with `--deterministic` at 1, 2 and 4
workers, 9 of 9 legal. `trace/seeded_ordered.py` catches all 4 log seeds and all 4
model seeds. The direct-path set (`search_map.json`) and the `--tlc-parity` regression
set were not run again.


## Arrival batch publication

`batch_publication.tal` is the edge-stream refinement of the ordered join in
`search.tal`. The older model uses a set of destinations and deterministic
publication, so it cannot distinguish parallel edges with different fair labels.
The companion carries source, target, label, flags and step words in order. Its
reference IDs, parents and edge stream are independent constants for the bounded
graph. Worker completion order is abstracted at the existing sorted batch join.
The scenarios cover source batches of one and two, with cross-batch duplicates,
empty successors, two independent first witnesses and a later BFS level.

`p1_concatenation` compares every joined prefix and completed publication with the
whole-level stream for the authored worker counts. Both sides share the edge
filter, so it does not check that filter independently. `p2_publication` checks
published ID, parent and edge prefixes against constants, including emitted label
IDs. It does not compare the label table directly or demand final completeness.
The graph's labels are unique consecutive integers and its state values equal
their reference IDs, which limits the interning and ID errors it can expose.

`p3_barrier` detects an early level advance. The phases enforce publication before
the next batch expands; the mutation does not independently test that sequencing.
`p4_stop` detects publication completion at a stop. Later publication is excluded
by the stopped guard and terminal phase, not challenged by its completion mutation.
The full shared finalizer and job results are outside this model; the disk
extension below models completion permission at a stop. `p5_witnesses`
checks batch accumulation against a scan of the processed prefix of each level,
using shared witness and deadlock functions. Both results reset at each level.
This does not establish global first-witness/deadlock equivalence, and the mutation
suppresses witnesses only, not deadlocks.

There is no p6 root claim or root mutation. Production collects only at the
complete level boundary. `finish_batch` is a phase transition with no collector.
Root preservation for a future inter-batch collector remains unverified.

The four-worker mutation scenario uses one source per batch. Source 0 publishes
target 3, then source 1 reaches it in a later batch. Mutations 6 and 7 respectively
drop that later edge and overwrite its first parent; p2 checks both and requires
the complete successful authored edge count when publication completes. The companion mutation
list is `trace/batch_mutations.py`. No execution or mutation result is claimed.

The model abstracts source checks independently of successor publication. The
disk extension below adds a terminal checkpoint and an expand-only tail scan;
it abstracts the source error itself. Production keeps
whole-level publication for stop-at-first, step-property checks and graph capture.
State bounds use streaming and the terminal scan; the Rust differential tests,
not this companion, check their complete report equivalence.

### Ordered waiting levels on disk: obligations before implementation

Limits: this is a bounded file/publication abstraction, not an engine disk
frontier implementation or an acceptance proof. No run of these additions is
claimed here. Production source names below identify the places where the
future adapter must preserve the contract. The existing five invariants and
seven mutants remain. Nineteen total safety invariants run in `one`, `four`,
`eight` and `cross`; nine disk reach checks run in `cross`, and the nonempty
tail rollback reach runs in `eight`. Integration assertions require Holds for
safety and structural jobs, Witness for each selected reach job, and
Counterexample for each named mutation. Parse/type/run errors are failures.

The file stores `(ID, encoding identity, flags)` records. The shared
`read_records` reconstructs IDs from a block's first ID and physical positions,
including records not queued, before `decode_records` filters waiting states.
`read_chunk` appends to an actual readback sequence. Expansion reads from that
sequence, not the RAM oracle. `next_file` is a separate sequence from both
the publication oracle and the RAM `next_frontier`. A fresh publication updates
each independently. At a complete level the next file becomes the current file.
The whole-level source and original edge/ID/parent constants remain the oracles.

`cross` has a three-source batch and two-record chunks: the first chunk ends
inside the batch. `eight` has two-source batches and one-record chunks, with
a third source available to the tail scan. `four` has one-source batches and
two-record chunks, so a chunk suffix survives into another batch. These are
scaled source counts; the production formula remains effective workers × 256.
The bounded reader's position list has four slots; all authored blocks fit it.
Chunk sizes are record counts here, not a claim about real encoded byte lengths.

`stop_inside_batch` preserves only the states actually published before its
cursor. Boundary stops cover reads, joins, completed batches and the final
pre-level barrier. `stop_file` snapshots that prefix; later writes, sealing or
Holds are separate mutation targets. The modeled `holds` is permission to use
a completed graph, not a liveness evaluation or a modeled report structure.

Terminal rollback restores the level's ID/parent/label/row snapshots, drops the
unfinished next file and keeps the current file readable. Tail rollback first
reads all remaining sources in the original source batches in phase 3 and publishes nothing. A later source
error is abstracted at rollback; evaluation of that error, transition-site
counts, deadline/error precedence and the report finalizer still need the
existing real-run differential checks. A resource stop is not a rollback.

The metadata fixture has physical IDs 7, 8, 9, 10; ID 8 is not queued, so its
readback waiting IDs are exactly 7, 9, 10. Flags exercise QUEUED (1),
CONSTRAINT_STOPPED (2) and ACTION_STOPPED (4), separately and together. Both
halves pass through the same block reader used by source expansion. The graph's
initial stopped source has no outgoing edges. This checks persistence; it does
not establish every constraint or action-stop evaluation rule.

| Property | Mutants | Prediction and real bug place |
|---|---|---|
| a_disk_source_sequence | 8 a_disk_drop; 9 a_disk_duplicate; 10 a_disk_reverse | Each Counterexample. Lost/repeated/reversed block contents in level_file::LevelReader::next_block or ordered batch assembly change the exact source sequence. The base Holds, including after complete readback. |
| b_disk_ram_batches | 11 b_disk_chunk_batch | Counterexample after the first two-record read in cross. Using chunk length for the batch end in ordered_search::run / expansion_batch::batch_size moves the three-source RAM boundary. The base Holds. |
| c_disk_publication | 12 c_disk_missing_append; 13 c_disk_duplicate_append; 14 c_disk_reverse_append; 15 c_disk_preappend | Each Counterexample. The first three corrupt the next file at fresh publication; 15 writes speculative records during expansion. The future ordered_publish::publish enqueue branches must append once in publication order. The base Holds. |
| d_disk_stop_prefix | 16 d_disk_sealed_stop; 17 d_disk_holds_stop; 18 d_disk_late_append; 36 d_disk_interrupt_holds | Each Counterexample. ordered_search's stopped-level exit / the future writer finalization must preserve the exact prefix without completing it; search_setup::finish / result_order must never infer Holds from this partial graph. The base Holds. |
| e_disk_rollback | 19 e_disk_kept_unfinished; 20 e_disk_lost_current; 25 e_disk_tail_kept_unfinished; 26 e_disk_tail_lost_current | Each Counterexample, 19/20 in cross and 25/26 in eight. Checkpoint::restore and ordered_tail::finish must discard unfinished next work while retaining the current file. The tail variants require an actual nonempty expand-only scan. The base Holds. |
| f_disk_flags_gaps | 21 f_disk_renumbered; 22 f_disk_lost_flags | Each Counterexample in the sparse metadata round trip. LevelReader::next_block must derive IDs from physical positions, not queued ordinal; LevelWriter::push / worker_disk::record_flags must preserve stop bits. The base Holds. |
| g_disk_error_is_runtime | 23 g_disk_read_eof; 24 g_disk_write_ignored | Each Counterexample. LevelReader::next_block and LevelWriter::flush/finish must propagate errors through the ordered coordinator as run errors. The base Holds, with read and write failures reachable independently. |

Repair-round additions are predictions only. The literal graph now includes a
self-loop and a failed assertion with a fresh target. The failed attempt gets an
ID, an absent parent and a next record, with no successful edge. The successful
rows and full edge-fact oracle are independent literals. The edge facts compare
both against the row stream and against the literal oracle; this represents the
RAM/disk equality obligation, rather than executing two real storage paths.
Both true and false `changes_state`, parallel edges and old targets are covered.

Property d names timeout, time budget, state budget, memory, disk and interrupt
routes (`stop_kind` 1–6). Interrupt is also an explicit flag. Selector 36 allows
Holds after that flag, reflecting the separate result gate: search_setup::finish
omits an interrupt condition, while result_order::Stop::of checks it. A finalized
storage object or a finish invocation is not permission to report Holds.

| Added property | Mutant and showing scenario | Prediction / represented defect |
|---|---|---|
| h_disk_encoded_not_key | 27 h_disk_key_instead_of_encoded, cross | Counterexample: append the view key (identity + 100) instead of the encoded identity. |
| i_disk_assertion_append | 28 i_disk_assertion_missing, cross | Counterexample: omit only the failed-assertion append while recording its published target. |
| j_disk_all_source_rows | 29 j_disk_chunk_only_rollback, four | Counterexample: restore rows for only the active batch, leaving earlier source rows of this level. |
| k_disk_tail_batches | 30 k_disk_tail_skipped, eight; 31 k_disk_tail_chunk_size, four | Both Counterexample: skip a source, or use file chunk size instead of the original source batch size. |
| l_disk_logical_seal | 32 l_disk_chunk_seal, four | Counterexample: record a seal with an end before the full logical source count. |
| m_disk_edge_facts | 33 m_disk_wrong_source, cross | Counterexample: compare to the target as if it were the read source, yielding false changes_state on changing edges. |
| n_disk_file_lifetime | 34 n_disk_early_promotion, four; 35 n_disk_borrowed_retirement, cross | Both Counterexample: promote the actual next file before all sources, or delete current data while a tail/rollback consumer can need it. |
| d_disk_stop_prefix | 36 d_disk_interrupt_holds, cross | Counterexample: the interrupt route incorrectly permits Holds. |

Each unmutated property h–n is predicted Holds in every base scenario. The new
assertion-storage and interrupt reach goals are predicted Witness in cross;
the prior seven cross reach goals and the eight tail witness remain. The base
job counts are 20 in one/four, 22 in eight and 30 in cross, including structural
jobs. These counts describe selected jobs, not explored state counts.

The model stores identities, not arbitrary bytes, and checks supplied row/fact
streams. It does not prove the real encoder, view projection, I/O implementation,
report precedence or acceptance algorithm. Rollback uses per-source row counts
as adjacency witnesses. Seal and promotion records contain actual source end
and level length; retirement changes the actual current-file sequence. The
current-file lifetime check conservatively retains it through terminal return.

The mutation emitter is `trace/batch_mutations.py`; it names the showing scenario
for all 36 mutants. The integration test `batch_publication_model.rs` asserts
all twenty-nine disk mutations separately under the `ordered_frontier_split`
filter, and keeps the seven original mutations under the original filter.
The base integration check is also discoverable through `ordered_frontier_split`.
No safety result is inferred from a reach job, and no reach result is inferred
from a safety invariant. The executable's one worker in these checks is distinct
from the modeled `worker_count` parameter.

Proposed commands, not run here (each execution has a 120-second model limit):

```sh
cargo test --features native --test it ordered_frontier_split -- --nocapture
cargo test --features native --test it arrival_batch_self_model -- --nocapture
"$ENGINE" check tests/self/parallel_search/batch_publication.tal --scenario cross --engine native --workers 1 --timeout 120 --json
"$ENGINE" check tests/self/parallel_search/batch_publication.tal --scenario eight --property disk_tail_rollback --engine native --workers 1 --timeout 120 --json
```

## Move from RAM at a join inside a level

`midlevel` starts a disk-capable direct search in RAM. The scaled batch boundary
represents the memory watch yielding workers, or the forced join in a test.
`ram_level_to_disk` may run at an interior joined batch. It publishes all reserved
rows and writes the accumulated next level in ID order. It also writes the exact
unvisited suffix into `current_file`. `expected_suffix` snapshots the required
contents independently. The next action reads the file back into the unvisited
frontier positions, so subsequent expansion uses the actual write. A completed
RAM level follows the ordinary level-end path.
`disk_ready` makes subsequent joins use the existing disk publication actions.
The ordered path is unchanged.

`kept`, `alive` and `encoded` model the handoff ownership rule. RAM successors
keep decoded handles. The move drops those handles after encoding; its first
rootless disk collection invalidates the old values. `no_dangling_kept_value`
catches a handle kept across that collection. `waiting_states_have_bytes`
catches dropping bytes still needed for an unvisited or next-level state.
This models frontier ownership at the move, not the rest of arena collection.

`midlevel_safety` selects the direct search properties and the new ownership
properties. It excludes `serial_level_order`, whose stronger deterministic ID
contract intentionally fails for direct parallel search. `no_state_expanded_twice`
counts source expansions across level changes. `counts_and_verdict_equal_ram`
compares each source's expansion and edge counts with the constant serial graph,
and the verdict of a failing invariant at the largest node. Together with
`complete_reachable` this states that nothing is lost. `counterexample_trace_replays`
requires every parent to be an actual edge one depth earlier, terminating at an
initial state. The stop scenario checks publication and ownership for prefixes;
complete-run counts apply only at normal return.

| Mutation | Scenario | Predicted property (ESTIMATED by reading) |
|---|---|---|
| m20_move_keeps_decoded_values | midlevel_four | no_dangling_kept_value after ram_move_collect |
| m21_move_drops_needed_bytes | midlevel_four | waiting_states_have_bytes at the move |
| m22_move_suffix_starts_late | midlevel_four | current_file_is_the_suffix at the write |
| m23_move_suffix_not_written | midlevel_four | current_file_is_the_suffix at the write |
| m24_move_prefix_written_twice | midlevel_four | current_file_is_the_suffix at the write |

The native integration tests run the selected safety properties and both ownership
mutations. These scenarios and ownership mutants were run successfully before
the suffix write was added. The suffix mutants below await their first run.

`midlevel_move_in_progress` is a reach witness with both a current suffix and a
written next prefix. Its integration test prevents vacuous coverage of the move.
The handoff unit test also forces an actual collection with small heap values,
then reconstructs every stored state through the parent columns in both modes.

## Worker liveness edge facts (step 1, the code of 2026-11-16; third version)

`edge_facts.tal` specifies the proposed worker producer beside `search.tal` and
`batch_publication.tal`. Claims, locks, collisions, dense row merge and file bytes
remain in the earlier models. This companion is not their composition or a proof
of the engine. After four syntax corrections (one choice per line
and comprehensions kept on the same line before `for`), all base and mutant outcomes
were measured on 2026-11-16 with the binary built on that day.
An earlier audit checked the model's constructs.
The measured outcomes supersede the predictions made before the syntax corrections.

Bounds: six nodes, initial states [0,1], two expanded source levels, one or two
workers, ten successful authored occurrences 0..9 and failed attempt 10. Source 0
has three edges to node 2 with distinct labels/flags. Sources 0 and 1 race to
reserve 2; node 3 allows IDs to vary across schedules. Authored unchanged
self-loops are successful edges. Synthetic stutters are separate records created
only by `finish_graph`, one per nonstopped row, with zero taken flags; workers
must never emit them.

Node 5 is stopped by a state/action constraint. Its successful incoming edge 9
is retained for ENABLED of the unique condition with flag 16, and excluded from
product successors. Node 5 has a row and parent but is never queued or expanded.
The two constraint causes share this classification; their actual evaluation
requires code regressions.

Attempt 10 is the ONLY way to reach node 4. `fail_assertion` allocates its row
without setting a parent, adding a root, taking an edge or queuing an edge fact.
The ordered code enqueues a new failing target and records a witness, then skips
count/parent/edge publication (`src/explore/ordered_publish.rs:128-159,207-265`).
The companion collapses node 4's later empty expansion and assertion-label/report
handling; it does not specify assertion continuation. Property f explicitly
checks the pending/published edge's absence, the absent parent and Init membership.

`pending` stores ordinal/worker references. `facts` stores ordinal, source ID,
target ID, global label index, taken flags and step bits. `take` queues facts for
losing claims before IDs exist. Publication resolves IDs at quiescence and remaps
every label, including facts-only joins. The shared sequence abstracts one
possible interleaving of private buffers; each source has one owner and retains
its local order. Actual private-buffer joins require the code tests in the build
note. Ordinals retain occurrence multiplicity even for equal payloads.

The oracles are independent literal constants. `reference_rows` has exact numeric
IDs and label indices for serial BFS; `reference_parents` checks first parents.
It uses no producer filter. At every source seal, `i_schedule_edge_set` decodes
IDs through the assigned map and compares full semantic tuples with
`reference_facts`, including occurrence counts. This checks each behavior against
one constant oracle; it compares neither two behaviors nor racing numeric IDs.
`i_source_order` compares each source's published prefix with its literal ordinal
list at BOTH worker counts. Property d likewise uses the constant graph, rather
than two counts of the stream supplied to a log.

`seal` represents complete source ranges; assignment abstracts actual row merge,
which remains in `search.tal`. `complete` represents the final source seal.
`finish_graph` synthesizes stutters and sets a `holds` ghost only after completion;
the ghost is permission to report Holds, not execution of acceptance. One abstract
stop action carries five cause labels and cuts unfinished phases. Actual limit,
cancellation, I/O and acceptance-stop implementations need separate regressions.

Property g shows only that the supplied root list suffices. Handles are opaque:
fact/label values, a fairness-only value 50 and a waiting-state value 60. It does
not prove the engine extracts the right list. The required new CODE regression
is `worker_liveness_parametrized_fair_action_forced_collection`: force a collection
with heap arguments of a parametrized fair action, check them against decoded
edge labels and ENABLED/taken flags, and compare with a no-sweep run. Include
fairness-only, pending-label-only and waiting-only roots; repeat after moving.

`move_to_disk` transfers a current suffix and next prefix to explicit disk lists
at an interior quiescent boundary. Later fetch/seal steps consume those lists.
They store encoded identities, not bytes; byte validity, interrupted I/O, actual
root extraction and disk budgets remain code obligations. Property h checks fact
preservation at the abstract move, with published facts preserved by the frame.

### Measured results (2026-11-16)

All 13 safety invariants Hold in `one` (1,282 states) and `two` (47,158 states).
All 12 reach goals yield Witness in `two`. All 27 mutants yield Counterexample
on their named property in their named scenario; the largest mutant run has
85,983 states. These outcomes were measured, not predicted.

`tests/it/native/edge_facts_model.rs` registers `edge_facts_self_model` and
`edge_facts_self_model_mutations`, following the batch publication tests. The
base test asserts both measured state counts and every invariant/reach outcome.
The mutation test holds the canonical table of names, selectors, scenarios and
properties; `trace/edge_mutations.py` mirrors that table for standalone runs.
Both apply a scenario-local selector replacement and select only the named
safety property in that scenario. The integration tests are intended to finish
in seconds at these bounds; they have not been executed in this round.
The filter `native::edge_facts_model::` selects both tests.

| Property | Mutants (each measured Counterexample) | Detector meaning |
|---|---|---|
| a_every_taken_edge | a_seen, a_reserved, a_self, a_twice | Seen/reserved/self-target fact disappears, or an occurrence is duplicated. |
| a_stutters_only_at_finish | a_worker_stutter, a_taken_stutter | A worker emits a synthetic record, or finish gives a stutter taken flags. |
| b_parallel_edges | b_endpoints | A parallel 0->2 occurrence is absent at the seal. |
| c_transition_metadata | c_target_facts, c_local_label, c_steps | Target-winner metadata, wrong decoded label, or step word 99 differs from its transition. |
| d_seal_complete | d_early_seal, d_unresolved | Constant graph coverage is incomplete, or a sealed target ID is -1. |
| d_stopped_targets | d_drop_stopped, d_enabled_stopped, d_product_stopped | Edge 9 is absent, its unique ENABLED contribution is missing, or it enters product successors. |
| e_stop_never_holds | e_complete, e_holds | A stop marks the graph complete, or permits finalization/Holds without completion. |
| f_only_initial_roots | f_assert_root, f_assert_edge | Failed-only node 4 becomes Init, or failed attempt 10 is queued as an edge. |
| g_live_values | g_fact, g_fairness, g_waiting | A sweep loses a supplied required fact, fairness or waiting value. |
| h_move_preserves_facts | h_move | Interior move clears pending facts. |
| i_serial_order | i_reverse, i_parent | Literal serial row prefix or first parent differs. |
| i_schedule_edge_set | i_schedule_loss | Decoded facts/count differ from the constant graph at seal. |
| i_source_order | i_source_reverse | At two workers a source publishes an ordinal other than its next literal ordinal. |

`c_steps` already existed in the first version: selector 19 writes 99 into fact field 5;
c checks that field against authored step field 4. This is genuine step-bit
coverage, though step evaluation, widths and physical column alignment still
need code tests. The target-winner and local-label mutations abstract their
respective producer mistakes; no evaluator or interner proof is claimed.
Existing liveness acceptance models remain guards on the graph supplied to them.

### Lead commands (not executed here)

Set `CHECK_BIN` to an existing executable and use the normal exclusive
run lock. Run this block in a shell with arrays from the repository root. Safety
and witnesses are selected explicitly so the two-worker reservation witness is
not required in the one-worker scenario. The modeled worker count is the scenario
parameter; the checker's `--workers 1` is independent of that count.

```sh
out=/absolute/scratch/edge-checks-round2
mkdir -p "$out"
python3 tests/self/parallel_search/trace/edge_mutations.py "$out/mutants"
safety=(a_every_taken_edge a_stutters_only_at_finish b_parallel_edges
  c_transition_metadata d_seal_complete d_stopped_targets e_stop_never_holds
  f_only_initial_roots g_live_values h_move_preserves_facts i_serial_order
  i_schedule_edge_set i_source_order)
safety_args=()
for property in "${safety[@]}"; do safety_args+=(--property "$property"); done
for scenario in one two; do
  timeout 600 "$CHECK_BIN" check tests/self/parallel_search/edge_facts.tal \
    --scenario "$scenario" "${safety_args[@]}" --engine native --workers 1 \
    --timeout 570 --json > "$out/safety-$scenario.json" 2> "$out/safety-$scenario.err"
done
witnesses=(reserved_target_edge moved_inside_level swept_pending_edges
  assertion_row_not_root stopped_edge_enabled final_stutters finished timeout_stop
  budget_stop memory_stop disk_stop interrupt_stop)
witness_args=()
for property in "${witnesses[@]}"; do witness_args+=(--property "$property"); done
timeout 600 "$CHECK_BIN" check tests/self/parallel_search/edge_facts.tal \
  --scenario two "${witness_args[@]}" --engine native --workers 1 --timeout 570 \
  --json > "$out/witnesses-two.json" 2> "$out/witnesses-two.err"
while IFS="$(printf '\t')" read -r name scenario property location; do
  timeout 600 "$CHECK_BIN" check "$out/mutants/$name.tal" \
    --scenario "$scenario" --property "$property" --engine native \
    --workers 1 --timeout 570 --json > "$out/$name.json" 2> "$out/$name.err"
done < "$out/mutants/manifest.tsv"
```

Require Holds for each safety property, Witness for each reach goal, and the
named Counterexample for each manifest row. A nonzero exit alone does not detect
a mutant. Parse/runtime errors, unsupported outcomes, deadlock and timeouts are
failures of the experiment. Inspect each reported trace against its detector.

After producer checks, retain the acceptance checks on the normal run host with
the same per-check 600-second outer and 570-second inner limits:

```sh
(cd tests/self/liveness && bash run_checks.sh native "$out/acceptance" "$CHECK_BIN")
(cd tests/self/liveness && bash run_checks.sh mut "$out/acceptance-mut" "$CHECK_BIN")
```

Existing claim/disk models are unchanged; continue `midlevel_safety` scenarios
`midlevel_one`, `midlevel_four`, `midlevel_flat_three`, `midlevel_stop` using their
existing property selection. Some direct-mode serial-order properties in that
general model deliberately fail. The edge-fact outcomes above are measured;
the newly added integration tests have not been executed in this round.

## Repair 2b, worker side (2026-11-19; the model first, the code after it)

Basis: the design decision on admission to a level on disk (admission and join protocol 3 to 5,
and its eight failure cases). The part is off in every older scenario (`permit_reserve = 0`);
their state counts do not change. It models the direct path with the level on disk.

**What is modelled.** A shared ledger grants one permit for one successor transition (`worker_permit`,
pc 25). `reserve_left` counts the grants that remain before the next move; it is below 0 never.
`held` counts the permits out. A grant is one atomic step and covers the whole transition (the
claim, a growth of the shard under its lock, the ticket, the pending row): no refusal comes after
the claim. When no permit can be granted, the worker has not started the transition. It asks for
the early join (`join_request`), gives its part of the next level under the shared mutex (as at a
normal exit), and parks (`parked[w]`, `resume_pc[w]` = 25, or 0 for a stop at the fetch). It keeps
its parent (`work`), its successor position (`edge`) and its fetched positions (`block_left`). The
other workers finish the transition that they have, then stop at their next boundary.
`early_join` runs when every worker is parked or done: it publishes the reserved rows, writes the
new waiting states to the next level file in ID order (as a chunk join does), gives the reserve
back (the move) and clears the request. `worker_resume` puts each parked worker back at its
saved position. The chunk join, the stop and the level end wait until nobody is parked.

**Properties** (all hold in `permit_two`, `permit_three`, `permit_flat_two`, `permit_stop`,
`permit_block`; the older direct-mode safety set is checked with them):
`reserve_never_overspent`, `permits_match_in_flight` (a permit is out exactly while its worker is
in a transition: none is taken without a release), `no_lock_when_parked`, `join_is_quiescent`,
`join_only_when_quiescent` (ghost `dirty_join`), `no_transition_repeated`,
`parked_position_is_saved`, `no_parked_at_level_end`. No transition is lost or repeated and the
result equals an unstopped run: `counts_and_verdict_equal_ram`, `each_position_once`,
`no_state_expanded_twice`, `complete_reachable`, `rows_before_next_chunk`,
`level_file_in_id_order`, `level_file_is_the_level`. `every_worker_ends` holds under fairness of the
workers and of `early_join` (spec `permit_progress`). Witnesses: `worker_stops_inside_a_parent`,
`worker_keeps_fetched_positions`, `resumed_run_completes`, `two_joins_in_one_level`.

**Mutants** (`trace/permit_mutations.py`, run by `trace/permit_checks.sh` with `MODE=mutants`; also
`tests/it/native/permit_worker_model.rs`): p01 resume skips a transition, p02 repeats one, p03
replays the parent, p04 resumes at the fetch, p05 resumes at the next parent; p06, p07, p08 a permit
taken or kept without release; p09 a grant that ignores the reserve, p10 a grant in two steps;
p11 a refusal after the ticket; p12 a park with the shard lock held; p13 a fetched block dropped;
p14 a join that does not publish; p15 a move that does not return the reserve; p16 a join before
every worker has stopped. All 16 give a counterexample on their property.

**Left out.** The RAM level (before the level goes to disk) is not modelled: an interior stop in a
RAM level needs the hand-off of the partial parents to the level file (`ram_level_to_disk` takes
only whole batches). Ordered mode. A growth that fails. The choice that the parked worker gives
its part of the next level at the park (not at the join) is a provisional choice of this model;
the cost to change it is one action. Reserve units are transitions; the Rust unit is bytes.
Run commands: `tests/self/parallel_search/trace/permit_checks.sh OUT [BIN [CPUS]]` with
`MODE=safety|mutants|pool|pool-mutants`.

## Tier 1 of L1: discovery numbering (2026-11-19, `worker_discovery.rs`)

Param `discovery` (False in every older scenario; their state counts do not change). The worker
loop for `--deterministic` and `--tlc-parity` does not number a state at its claim: the claim
winner is the first worker in time. `discovery_enter` models `start_discovery` (`enter_candidate_mode`
before level 0, the seen set moves with only the initial states in it: `entered_with`). A worker
records each transition that reaches a state with no number yet, with its key
`work * 10 + edge` (parent position, transition index); `cand_key` keeps the smallest, `cand_parent`
the ID of its parent. At each chunk join, and at the end of the level, `pend()` is numbered in
`cand_key` order (`seen_late.rs`, `LateOrder::Discovery`): `claim`, `next_id`, `rows`, `checked`,
`parent` and the level file (`segment`) change in one step, as the confirm pass does. The next level
is the level file. The reference `disc_id` is a function of the graph only: level by level, the
states in the order of their first key. Every scenario compares with it, so the number does not
depend on the worker count (1, 2 and 3 workers; chunks of 1 to 3 positions).

Properties: `discovery_numbers_are_serial` (new), `discovery_key_is_a_real_transition` (new),
`candidate_mode_before_level_zero` (new), and the older `parent_is_first_source` (the parent is the
first source in ID order: it now holds because the parent is the key's parent). Already covered by
older properties, no new one: "every state numbered once" is `no_double_claim` (at most one
reservation and one insertion), `complete_reachable` (at the end exactly the reachable states have
one), `unique_ids` and `dense_ids`; the exact counts and one expansion for each state are
`counts_and_verdict_equal_ram` and `no_state_expanded_twice`; one visit for each position across the
chunks is `each_position_once`.

Mutants (`trace/discovery_mutations.py`, `MODE=discovery-mutants`): d01 numbered by arrival order
(`rank_key` is the time of the first record), d02 a late state not numbered (the state whose
first record came last), d03 no entry before level 0, d04 the largest key kept, d05 a key without the
parent position, d06 a state numbered again at a later join. Scenarios `discovery_concurrent` (two
workers in one chunk: the arrival order is not the key order) and `discovery_narrow` (state 2 has
two parents) are the ones that distinguish them. Not modelled: `--tlc-parity`'s stop before the
confirm pass of a level after a deadlock (`parity_stop`; `ordered_two_parity` models the ordered
side), the flat table, a stop, a move later than level 0, and the combination with permits.

## The ID at the claim for safety runs (2026-11-21)

Const `claim_id` (derived: `entry_lookup && !ordered && !flat && !discovery && !disk && !midlevel && permit_reserve == 0`).
With it, `claim_fingerprint_until_insert` gives the new entry its ID (`entry_id`, `next_id + 1`) and
`worker_store_store_fetch_add` only reads it (`allocated[w] = entry_id[target[w]]`): the worker that wins the reserve is not
always the worker that created the entry. Scenarios `entry_two` and `entry_three` take it; the scenarios on disk, with a move in
the middle of a level, or with permits keep the ID at the store, because they model the run after the move (`disk_claim` gives
no entry). Code: `Search::claim_ids` (`worker_discovery.rs`), `visited/claims.rs` (`claim_entry_until`: ID and trace row in one
atomic section), `worker_store.rs`. Map: the insert checks `entry_id` against `E.id`, the fetch_add step reads `entry_id`.
Not run: the trace validator (`scripts/conformance/validate_spec_trace.py`) is undecided on every log because its map pattern
`const nodes = 0..4` no longer matches the model (it matched 0 lines before this change too).
