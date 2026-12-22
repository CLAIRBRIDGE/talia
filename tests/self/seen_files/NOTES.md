# The seen set on disk: the table of recent states, the filter, the candidates and the confirm pass

`confirm.tal` models the protocol of the seen set of the worker path after it moves to disk (the design of the seen
files on disk, steps 2 to 4). It is a design model: it was written before the code.

## What it takes as given from `tests/self/parallel_search/search.tal`
- One lookup is ONE step. In the code a lookup is the probe of the flat table under the shard lock
  (`visited/flat.rs`); `search.tal` checks that insert step by step (the probe, the growth, the two words of a
  slot, the lock) with the mutants m17 to m19. Here the probe, the test of F and the insert are one atomic step,
  because they run under one shard lock.
- The fetch of positions by the atomic cursor and the join of a chunk (every worker parked) are the steps of the
  disk scenarios of `search.tal` (`disk_*`, invariants `rows_before_next_chunk`, `level_file_in_id_order`). Here a
  join is one step that publishes the chunk.
- The worker parts of the next level and their merge are not modeled: the chunk join takes the new states of the
  chunk from one set (`pend`).

## What it models
- R (`recent`) with the flags "pinned" (stored, in no run yet) and "waits" (one candidate of this level was written
  for the state). The runs (`runs`). F answers "maybe" for a fingerprint of a run, and for at most one other
  fingerprint at a time (`fmaybe`, a false "maybe"); F gains a false "maybe" only at a join and loses one only
  before a level (a rebuild), so inside a level it only gains.
- At a join: `sweep` (pinned states go to the runs), `evict(s)` (any state of R that is not pinned, a "waits"
  entry included: form 3 of the design drops a "waits" entry like a cached one, so a state can get a second
  candidate in its level), `filter_bit`, `filter_rebuild` (only with no candidate waiting: the rule of the design).
  The model chooses each, so every policy of the cache is covered.
- The level end: the confirm pass. Candidates in a run are seen; the others are late states, stored with the last
  IDs of the level; the parent of a late state is its candidate with the smallest discovery key (key = parent
  POSITION x 8 + transition index, the entry of the design carries the position); the next level is in
  discovery-key order.
- `collide`: exact mode with two states on one fingerprint (R, the runs and the compare use the state; F the
  fingerprint): states 3 and 4 (one level) and 1 and 5 (two levels).
- `chunk`: 2 (a level of 2 states is one chunk) or 1 (a join inside each level of 2 states: sweeps, evictions and
  false "maybe"s between two lookups of one level).
- `exact_ids` (an earlier design of the join): exact mode before the move of the seen set. An entry of R holds the key
  until the join of its chunk, then only the ID of its row (`visited.rs`); a later lookup compares the key with the
  row of that ID. `store` gives IDs in arrival order (`prov`); the join gives the chunk its final IDs in
  discovery-key order (the remap), writes each row at its final ID (`row`) and gives the entry that ID (`sid`). With
  this parameter state 2 finds 4 before 3 (two workers can store 4 before 3 in one chunk) and state 5 also reaches 4
  (a lookup of 4 after its join).

## Properties
`no_double_store`, `stored_in_r_or_runs` (I1), `waits_in_r`, `pinned_in_r`, `level_is_bfs_level`,
`complete_reachable`, `expansion_in_discovery_order`, `first_finder` (1 worker: the parent is the first finder, as
in RAM), `late_parent_smallest_candidate` (any worker count: the parent of a late state is its candidate with the
smallest key), `parent_is_a_finder` (any worker count), `unique_ids`, `dense_ids`, `late_after_main`, `ids_match_rows` (the ID of each released entry is the ID of its own row); witnesses
`a_late_state`, `a_candidate_found_in_a_run`, `two_candidates_of_one_state`, `main_and_late_in_one_level`;
`every_search_ends` (spec `ends`).

## Results (native, 2026-11-14)
Every safety property (13) holds in the 8 scenarios: one 343,228 states; one_collide 177,550; one_c1 546,034;
one_c1_collide 461,750; two 3,556,877; two_collide 1,831,493; two_c1 1,413,143; two_c1_collide 1,181,475. The
witnesses are reachable (two_candidates_of_one_state only with chunks of 1, as expected).

## Results with exact_ids (native, 2026-11-16)
The 14 safety properties hold in one (343,228 states, as before), one_ids 424,498, two_ids 4,871,576 and two_ids_c1
1,590,383. Mutant 10 (spec `remap_hole`, the remap leaves the entry on the ID of arrival order): at 2 workers
(two_ids_m10, 5,258,656 states) `ids_match_rows` fails in 20 steps, `no_double_store` and `level_is_bfs_level` fail in
35 steps (the lookup of 4 from 5 compares with the row of 3, passes the entry over and stores 4 again at depth 4);
`complete_reachable` holds: the hole stores a state twice, it loses none. At 1 worker (one_ids_m10) all hold: arrival
order is key order, so the remap is the identity.

## Mutants (`param mutant`, each in each of the 8 scenarios, --stop-at-first)
1 the confirm pass drops the candidates; 2 it takes every candidate as new; 3 R drops a pinned state; 4 F answers
"no" for a fingerprint of a run; 5 the late states go after the main part; 6 a candidate's state answers "seen"
and no candidate is written: each caught in all 8 scenarios. 7 F loses a false "maybe" while candidates wait:
caught in the 4 chunk-1 scenarios (with chunks of 2 no join happens inside a level). 8 the parent of a late state
by the smallest parent ID: caught in the 4 chunk-1 scenarios (`first_finder` at 1 worker,
`late_parent_smallest_candidate` at 2 workers). 9 the candidates folded by fingerprint before the pass (one per
fingerprint): caught (`complete_reachable`) in the 4 collide scenarios: in exact mode the second key loses its
candidate and is never stored.

## Limits (what is not modeled)

Direct fingerprint admission is a separate contract in `confirm.tal`. A No takes its reservation ID; an
earlier false Maybe enters the same next level after confirmation. The level barrier, breadth-first depth,
real generating edge, unique dense IDs and one store per state still hold. Expansion in discovery order
is not required. `direct_one_refresh` also shows why one worker need not keep the first finder: evicting
its wait and dropping its false Maybe can give the later finder a direct reservation. Confirmation must
then detect the pinned state as well as states in runs. The old contract still applies in its scenarios.

The direct fixtures start with state 0 in a run, permit a sweep at the start of level 1, and exercise
two possible finders for state 3. They model neither a byte budget nor storage failures. Results:
`direct_contract` holds in 254 (`direct_one`), 2,916 (`direct_two`), 1,378 (`direct_one_refresh`)
and 3,862 (`direct_refresh`) states. The cap variants check a parked trigger at cap minus headroom,
an entry count or a symbolic byte charge, refusal before output, and interruption after listing a
prefix. They reached both stop witnesses and held the contract in 327 (entry cap) and 171 (byte cap)
states. A bounded piece is one fingerprint here. The live writer reserve is abstracted as admit or
refuse; this is not a proof of a hard byte bound, allocation order, or Rust failure cleanup. See the
separate move and commit models for a storage audit. In `direct_false_no`, the trace stores state 0 a second time.
These are bounded model results, not a proof of the Rust implementation.
- 6 states, 1 or 2 workers, at most one false "maybe" at a time, levels of at most 2 states. The state space at 8
  states with free choices of R and F at every join was over 3,000,000 states at 1 worker.
- Mutant 10 runs in two scenarios only (spec `remap_hole`); mutants 1-9 were not run again with exact_ids.
- Not modeled: the move of the seen set; partitions, merges of runs, page tables and targeted reads; the slot count
  of F and its re-split; every stop and error, and the count checks; the regeneration and its guard; the checks of a
  new or late state and the rule of the smallest key for a violation; the remap of IDs in the holders other than the
  seen set (the pending row, the next level, the recorded violations, the stopped flags); the transition count (exact-mode token); `idx.col`, `chk.col` and the trace replay; the order of
  `successors_into`.

## What the code of step 2 builds of this model (2026-11-17)
- Built: the runs (`seen_runs.rs`), the candidates by partition and their joins (`seen_candidates.rs`), the
  confirm pass with the parent of a late state = its candidate with the smallest key (`seen_confirm.rs`,
  `seen_late.rs`), late states stored after the main part in key order, the sweep of pinned states (`seen_recent.rs`,
  `seen_exact.rs`), exact mode with two keys on one fingerprint (`collide`: the runs, R and the pass compare the key).
- Not built in step 2: the flag "waits", cached slots, evictions and the filter F (`fmaybe`, `filter_bit`,
  `filter_rebuild`). Without F every miss of R is a candidate: the model's behaviour with F answering "maybe" for
  every fingerprint. So `two_candidates_of_one_state` happens in every level of the code (one candidate per
  transition); the pass folds them.
- `exact_ids` (exact mode before the move): the code keeps the old table with IDs until the move; at the move every
  key is read from its row, so the remap of the model is not on the path after the move.
- The properties and the tests that check the same claim in the code: `no_double_store` and
  `stored_in_r_or_runs` -> count 5 (runs + R = stored) and the equal-report tests; `late_parent_smallest_candidate`
  and `first_finder` -> the traces of the 1-worker equal-report tests and `a_decided_stop_gives_the_verdicts_and_
  traces_of_ram`; `late_after_main` and `dense_ids` -> phase B's IDs (`--max-states` in phase B stores the limit).
- No new run of the model was made for step 2.

## `run_ids.tal`: the IDs of states in R and in the runs
A small model apart from `confirm.tal` (which models no merge of runs, and has no fixed moment at which a pinned state
has its final ID). It states one property: after the move of the table, every run entry holds the ID that its state
was given when it was stored (`ids_survive`), through the move, the sweeps of R and the merges of runs; every stored
state has that ID in R or in a run (`lookup_gives_the_id`); no two states have one ID (`ids_unique`). The design
holds in 1,202 states and the witness `a_merged_run` is reached. Mutant 1 (a merge numbers the entries of the merged
run by their place, the order of the fingerprint, and not by the IDs that they hold) and mutant 2 (the move numbers the
initial states by their place in the table sorted by fingerprint) each give a counterexample to `ids_survive`
(1,766 and 1,202 states). Run: `talia check tests/self/seen_files/run_ids.tal`. Not modeled: partitions, pages, the
tiers of eight, exact keys, the levels and the confirm pass, failures. Code: `src/explore/seen_runs.rs` (kinds 2 and
4), `seen_flat_sweep.rs`, `seen_exact.rs`, `seen_ids.rs`; the test that checks the same claim in the code:
`tests/it/native/seen_disk/ids.rs` (`TALIA_TEST_SEEN_IDS=check`).

## `edge_target.tal`: the ID that an edge gets for its target (2026-11-21)
Gaps G1, G2 and G3 of the liveness coverage report. Before this model, every model of
the edge path took the lookup of the target ID as given (`edge_spool.tal`, header; `capture.tal`; `probe.tal`), and no
model had rows pushed in memory and resolved after the seen set left memory.

**What it models.** One level of a search that keeps edges, from run_ids.tal (R, runs, sweep, merge, the move) and the
twin pairs of confirm.tal (`collide`: states 1 and 5, states 3 and 4 share a fingerprint). States 1 and 3 were stored in
earlier levels (IDs 0 and 1). The level stores 2, 4 and 5 in any order and pushes five rows (targets 4, 3, 5, 1, 2).
While the level is in memory a stored state has its ID at once (the memory map, place 0). `leave_memory` can happen at
any point: the memory map is written as the first run. After it the level's new states are candidates; `phase_b`
numbers them in the order of the discovery key (the state number) and puts them in R; sweeps and merges of runs can
follow; then the resolve reads the places one probe at a time (`probe`), and `decide_hit` or `decide_miss` answers one
row. A row that no place answers is LOST (the engine says "a state that has no ID", `seen_edges.rs`).

**Invariants** (all hold, 2,136 states, `talia check tests/self/seen_files/edge_target.tal`):
`answer_is_true` (each answered row gets the ID of its true target), `decided_after_all_probes`, `each_row_once`,
`no_row_lost` (also: at the end every row is answered once), `ids_survive` (a run entry holds the ID of its state: the
hand-over keeps the ID that the memory map held), `lookup_gives_the_id` (every stored state has its entry in R or a run
after the move), `resolve_after_phase_b` (no candidate is left when the resolve begins), `late_ids_in_key_order`,
`ids_unique`. Witnesses (reached): a level resolved after the move with targets stored in memory; a late target;
twins in two runs; twins after a merge; a level that ends in memory; a level that ends on disk with late states.

**Mutants** (`param mutant`; each spec of the file expects a counterexample to the invariant named; the cargo test
`edge_target_self_model_mutants_fail_their_invariant` in `tests/it/native/edge_target_model.rs` checks each one):

| # | Mutant | Breaks |
|---|---|---|
| 1 | the lookup stops at the first hit and takes a hit by fingerprint | `answer_is_true` (225,788 states), `decided_after_all_probes` |
| 2 | the lookup probes R only | `no_row_lost`, `decided_after_all_probes` |
| 3 | a merge folds the entries by fingerprint: a twin is lost (confirm.tal mutant 9, run side) | `lookup_gives_the_id` |
| 4 | the hand-over drops the states of the current level | `lookup_gives_the_id`, `no_row_lost` |
| 5 | the hand-over numbers by place in the table (run_ids.tal mutant 2) | `ids_survive` |
| 6 | the resolve begins before phase B has numbered the candidates | `resolve_after_phase_b` |
| 7 | phase B numbers in the order of arrival and not of the discovery key | `late_ids_in_key_order` |
| 8 | a row is answered twice | `each_row_once` |

**What the model abstracts, and where it differs from the code (verified against the code).**
- The code compares the FULL STATE in exact mode (`IdQuery.key`), so a hit is an entry of the same state, and the lookup
  may stop at the first hit because a state is stored once (`seen_ids.rs`). The model reads every place before it decides
  (the design statement of G1 for rows that carry no key). Mutant 1 is the lookup that stops at a hit that it matched by
  fingerprint only. In fingerprint mode twins are the accepted collision risk and are not modeled.
- The hand-over at the move is `EntryIds::Rows` in exact mode (the IDs come from the rows of the level) and
  `EntryIds::Fingerprints(&take_ram_ids())` in fingerprint mode (`worker_discovery.rs:82-90`). The model has one
  hand-over, of (state, ID) pairs. Mutants 4 and 5 are faults of either form.
- Not modeled: partitions, batches and the order of the queries of one pass (the code asks in ascending (fingerprint,
  key) order), pages, the stop, failures, symmetry, the three readers, `--deterministic`. One level only.
- The model is tied to the code by hand, and by the trace check below.

**The trace check** (`tests/it/native/seen_disk/live_cov_trace.rs`). It is a trace check of INVARIANTS, not of the whole
model: it does not replay the steps (probes, sweeps, merges). The test setting `TALIA_TEST_EDGE_TRACE=FILE`
(`seen_edges.rs`, read once, empty = unset, no effect on a result) makes `resolve_edges_ram` and `resolve_edges_with`
write JSON lines: on the memory path one line for each edge (`source`, `t`, `target`, `fp`, `key` as hex, `place`
"memory"); on the disk path one line for each answer of the lookup (`fp`, `key`, `id`) and one line for each delivered
edge (`source`, `t`, `target`), because the lookup does not know the edge and the delivery does not know the key (the
resolve pass, `seen_edges_pass.rs`, is outside this unit; one line there at `seen_edges_pass.rs:292` would give both in
one row). The store's own rows come from `TALIA_TEST_PUBLICATION_ORDER=1` (ID and fingerprint; the initial states are
not published). The test checks on the rows: the same full state always has one ID, no two full states have one ID
(twins), the ID is one that the store published for the fingerprint of the row, each (source, t) once, the rows equal
the transitions of the report, the answers of the lookup equal the delivered targets as a multiset, and at 1 worker the
map from full state to ID of a run with the move equals the map of the run in memory. Runs: `live_edges.tal`
(`fair_steps`, `a_returns`) in memory, with the move at 20 states, and with the move and a chunk of 3 states; and the
1,500 targets of `collide.tal` with a temporal property and `TALIA_TEST_SEEN_FP_BITS=16` (twins), in memory and with the
move inside the wide level; each at 1 and 4 workers.

## `edge_at_once.tal`: the double ID, an edge gets the ID of its target at once (2026-11-21)
A model of the procedure before the engine build (the main variant). Built from `edge_target.tal` (twins, rows, hand-over, phase B), `run_ids.tal`
and `confirm.tal` (`collide`). Run: `talia check tests/self/seen_files/edge_at_once.tal`.

**What it models.** One level, exact mode, two workers, one source each; six edges. Both workers reach the new state 2 (the claim
race); the new state 4 is a twin of the old state 3, the new state 5 a twin of the old state 1. A worker looks the target up in the seen
table in memory (one slot for each full state). Published slot: it reads the ID. Slot not published: it LOST a race; by design it reads only
a published ID, so it waits (`read`). No slot: it WINS: it takes the next ID of the one shared counter (no gap) and writes the slot
(`lookup_win`), publishes the claim later (`publish`). The edge is written once with the target ID (`write_at_once`). `move` (both
workers parked at a join): the table is dropped; the stored states go to the run with their IDs. The edges after the move go through
today's protocol: `spool_push`, `phase_b` (new candidates numbered in key order), `resolve_hit` / `resolve_miss` (exact state in the run).
`stop` at any time; `report_complete` is the verdict "complete graph".

**Invariants** (all hold, 1,904 states): `answer_is_true` (each written edge has the ID of its true target), `each_edge_once`,
`no_edge_lost` (and every edge exactly once at the end of an unstopped level), `ids_dense_unique` (the IDs held are exactly 0..next_id-1,
no gap, no duplicate), `one_id_per_state`, `ids_survive_the_move`, `edge_after_publish` (an at-once edge is written only after the claim
of its target is published), `after_the_move_by_the_spool`, `stopped_not_complete`, `complete_means_complete`. Witnesses reached (8): a
loser waits; both workers write an edge to the new state; a new twin beside an old twin; edges written before and after the move; a late
state after the move; a stop in the level; complete in memory; complete after the move.

**Mutants** (`param mutant`; each spec expects a counterexample to the invariant named; the cargo test
`edge_at_once_self_model_mutants_fail_their_invariant` checks each):

| # | Mutant | Breaks |
|---|---|---|
| 1 | the loser keeps its own ID (a second number from the counter) | `answer_is_true`, `ids_dense_unique` (a gap) |
| 2 | the loser reads before the winner publishes (reads the unset field) | `answer_is_true` |
| 3 | a twin is taken as the same state (fingerprint compare) | `answer_is_true` |
| 4 | the hand-over drops the IDs of the current level | `ids_survive_the_move`, `no_edge_lost` |
| 5 | an edge is written before the claim is published | `edge_after_publish` |
| 6 | an edge written after the move takes the at-once path | `after_the_move_by_the_spool`, `one_id_per_state` (26,600 states) |
| 7 | an edge is written twice | `each_edge_once` |
| 8 | a stopped run reports a complete graph | `stopped_not_complete` |

**Not modeled / differences to expect.** The probes and runs of the disk lookup (`edge_target.tal`); more than one level; partitions,
batches, pages; `--deterministic`; the ID field of the flat fingerprint table (F3); memory cost; the order of the readers. The loser's
wait is a step that needs the winner's publish; the real engine may give the ID in the claim step (the design decides); the invariants hold for
both. The model is tied to the code by hand until the trace test (after the engine build).

**Update (2026-11-21).** The design decided that the ID is taken from the shared counter INSIDE the claim, under the shard lock: the
slot holds the ID when it exists, so a loser reads the ID in the same step that shows it lost, with no window between claim and publish.
`param claim`: 1 = (b2), the main design (scenario `design`, 1,132 states, 11 invariants hold, 8 witnesses; the new one,
`an_edge_to_an_unpublished_claim`, is a loser that writes its edge while the winner has not published the row); 0 = the variant with the
waiting loser (scenario `design_wait`, 1,904 states, same invariants). New invariant `rows_published_when_parked`: when the workers are
parked at a join, every claimed state has its row (the readers need rows only from the join on). `edge_after_publish` is relaxed for (b2) to
"the slot holds the ID". Mutants 1, 2 and 5 are mutants of the variant (a loser that waits); mutants 3, 4, 6, 7, 8 run on (b2). New mutant 9
(b2 only): the ID is taken OUTSIDE the lock, so a second worker can take a second ID for one state and the first inserter wins: the dropped ID
is a gap and the state was given two IDs; it breaks `ids_dense_unique` and `one_id_per_state` (2,216 states).

## `edge_by_fingerprint.tal`: piece iv, an edge names its target by fingerprint (2026-11-21)
A model of the procedure before the engine build: after the move to disk an edge is written as (source, t, fingerprint) with no key; at the
level end, after phase B, the rows are cut into buckets of fingerprint ranges, and one sequential pass over the disk table answers them
Built on `edge_target.tal` and `edge_at_once.tal`. Run:
`talia check tests/self/seen_files/edge_by_fingerprint.tal`.

**The rule that makes it exact.** For a row, the pass reads every entry of the fingerprint (R, the runs, and the states that phase B just
numbered). One stored state: its ID (the fingerprint names one state, proved by the count). No state: the row is lost (engine error).
Two or more (twins): the fingerprint does not name one state; the row is RECOMPUTED (expand the source again, take successor t, look up
(fingerprint, key) among the entries). A twin is never resolved by the fingerprint alone.

**Model.** Six states, twins 1/5 (fingerprint 1) and 3/4 (fingerprint 3); states 0, 1, 3 stored before the level; the level finds 2, 4, 5
(a new twin of each old twin) and pushes seven rows. Two buckets, the cut at fingerprint 3, so the twin pair 3/4 is on the boundary. 138
states. Invariants (hold): `answer_is_true`, `each_edge_once`, `no_edge_lost`, `twin_not_by_fingerprint`. Witnesses (reached): twins resolved
by recompute; a unique fingerprint resolved by the fingerprint; a twin in R with the other in the runs; a row on the bucket boundary; the
pass ended.

| # | Mutant | Breaks |
|---|---|---|
| 1 | a twin is resolved by the fingerprint alone | `answer_is_true`, `twin_not_by_fingerprint` |
| 2 | a bucket boundary drops the rows on it | `no_edge_lost` |
| 3 | a bucket boundary doubles the rows on it | `each_edge_once` |
| 4 | a fingerprint in R but not yet in the runs (the pass reads the runs only) | `answer_is_true` (a twin in R is missed), `no_edge_lost` |
| 5 | the row keeps the key only if the fingerprint was known to be shared when it was written (the alternative sizing rule) | `answer_is_true` |
| 6 | a page boundary drops the entries on the boundary | `no_edge_lost` |

Mutant 5 is a finding about the design: the alternative "keep the full state only when the fingerprint is already known to be shared" is not
safe, because phase B can make the twin after the row was written (here: the old state 3, a new twin 4). The proof of "one state" must be made
at the level end, over all entries, with the recompute as the fallback.

**Not modeled.** The probes and runs of the lookup, the move and the at-once path, a stop, symmetry, pages, bucket sizes, the memory budget of
a pass, the order of rows in a bucket, more than two buckets or one level, and the cost of the recompute. The disk table is one sorted set;
the model does not tell runs apart.

**Extension: R in the pass, and a stop in the middle.** `edge_by_fingerprint.tal` now has a `stop` action (before a bucket
or between two: stage 4) and lets a `sweep` run between two buckets (R moves into the runs while the pass is running). 151 states (was 138).
New invariants: `complete_means_answered` (a level reported complete has every row answered once) and `a_stop_is_not_complete`. New witnesses:
a stop after one bucket, a stop before any bucket, a sweep between two buckets. All of the old mutants still fail, and two new ones fail:

| # | Mutant | Breaks |
|---|---|---|
| 7 | a stop in the middle of the pass reports the level complete | `complete_means_answered` |
| 8 | a sweep between two buckets: the pass of the next bucket reads the runs it had at the start of the pass (and R as it is now) | `answer_is_true`, `no_edge_lost` |

Run on the engine build: the design holds, witnesses reached, the ten mutant specs report their counterexamples.

**The engine's choice for twins.** The model lets a twin be resolved by a recompute of the source
(expand it again with the same t). The engine does not recompute: in exact mode each target row carries the target KEY (the full state, written once
in the bucket file), and the pass decides over all entries (R and every run) by (fingerprint, key). That keeps findings 1 and 3 of the model (the
decision at the pass, never at the write; the same bucket rule for rows and entries) and drops the expansion at the level end, which would need
symmetry, view and constraints. Fingerprint mode has no key and no twins. A run with edges is exact in the engine today, so the key is always there.
The pass is a sweep: the entries of a bucket are read into an arena, sorted by (fingerprint, edge number) and, where the keys of one fingerprint differ,
by key; one question to the lookup for each distinct (fingerprint, key). The stop in the pass is checked once for each bucket (model: `stop`).

## `renumber.tal`: renumbering at the end of each level, for `--deterministic` and `--tlc-parity` on the ID-at-once route (2026-11-21)
A model of the renumbering before the engine build.
Run: `talia check tests/self/seen_files/renumber.tal`. The first version of this model (one pass after the search) held too; DT's per-level design
replaced it.

**The procedure.** Workers claim IDs at once (arrival order). Each new state keeps a KEY, the smallest (source ID, t) among all transitions that reach
it (a loser lowers it with fetch_min and pushes a candidate; the winner's parent is replaced by the smallest-key candidate). At the join of the level
the states are sorted by key and get `lstart + rank`; every holder of an arrival ID is remapped: the entry of the seen table (later levels read it for
edge targets), the frontier (the sources of the next level), the delivered edge targets, the parent column; then everything is published in final order.

**Model.** Seven states, two initial states, three levels, two workers. State 2 is reached from two parents in one level; the later (source, t) can
win the claim; an edge goes to an older level (6 -> 0). The oracle (discovery numbers, state table, edges, parent column) is written literally.
Four scenarios, each with all 9 invariants holding: `design` (4,685 states), `design_move` (14,984), `design_stop` (9,969), `design_parity` (2,519).
Witnesses (reached): a later key wins the claim; arrival differs from discovery; level 1 arrives swapped; a state with two parents in a level; the move
at a boundary; a partial level published after a stop; the deciding level dropped under parity.

**Decisions the model shows for the engine.**
1. The move to disk is done at a LEVEL BOUNDARY after the join (the hand-over then carries final IDs). A move inside a level hands over the arrival IDs
   of a partial level whose ranks are not final (a state claimed before the move can still get a smaller key after it), so the runs would hold IDs that
   change at the join (mutant 7). A move requested inside a level waits for the boundary (the memory watch must leave room for one more level).
2. After the move the new states of a level are candidates numbered at the join by the same sort of keys, so the post-move levels agree with the discovery
   order because the earlier levels are already final.
3. A stop inside a level still joins the partial level: ranked by key among the claimed states, published, edges between published states only. The
   set of stored states depends on the arrival order (DT's route rule for a state limit applies: the sorted protocol).
4. Under parity the deciding level is dropped BEFORE publishing (states, edges into them, `next_id` rolled back); dropping after publishing (mutant 4) shows
   states and edges that should not exist.

| # | Mutant | Breaks |
|---|---|---|
| 1 | the join keeps the arrival IDs | `published_are_discovery`, `output_equals_discovery` |
| 2 | a loser does not lower the key | `parent_is_first`, `published_are_discovery` |
| 3 | an edge target is not remapped | `edges_have_final_numbers` |
| 4 | under parity the deciding level is dropped after publishing | `parity_drops_the_level` |
| 5 | the entries of the seen table are not reassigned | `entries_hold_final_ids` |
| 6 | the frontier is not remapped (sources keyed by arrival ID) | `published_are_discovery` |
| 7 | the move inside a level hands over arrival IDs | `ids_survive_the_move` |
| 8 | a loser lowers the key but the parent is not replaced | `parent_is_first` |
| 9 | a stop skips the join | `stopped_run_is_ranked` |

**Not modeled.** The state tables and traces as files, symmetry, the liveness edge log format, the deferred records of checks (`apply_records`), a state
limit, more than two workers or three levels, fingerprint mode (the route is exact mode), the cost.

## `renumber_cut.tal`: the cut of a level at a stop or a state limit (2026-11-22)
Run: `talia check tests/self/seen_files/renumber_cut.tal`. The model of the cut that the join makes when a level holds the first failing record
(`--stop-at-first`) or the (N+1)-th state (`--max-states`, the library limit) of the ID-at-once route with level renumbering. The ORACLE is the sorted
protocol at one worker on the graph of `renumber.tal`: a state check of key (3,1) fails: 7 states,
7 transitions, 7 sites; a step check of key (3,0): 6, 6, 7; a check of key (0,1): 4, 2, 2; a limit of N states: N states and 0, 1, 2, 4, 6
transitions for N = 2..6 (the refused claim is not counted).
The rule (one line): keep the states of the keys up to the cut (a stop keeps its own key, a limit stops before the key of the first state that does not
fit), count the TRANSITIONS (distinct destinations) of the sources before the cut source and of the cut source up to its transition (a stop: through
it, a limit: before it), count the SITES of the whole cut source and of the sources before it, keep the first stopping record only, and set the
budget counter to the states kept. The workers run ahead (they count every source of the level), so the join REPLAYS the counts up to the cut.
Six scenarios hold (stop at a state check, at a step check, in level 0 and in level 1; limits 3, 5, 6); the witnesses show that the workers' own
counts differ from the oracle's. Seven mutants fail: 1 the workers' counts, 2 the cut source to its end, 3 a stop that drops its own state, 4 the
first N claimed (not by key), 5 the records after the first stopping one, 6 the budget counter not reset, 7 the refused claim counted.
Not modeled: the interleavings of the claims (`renumber.tal`), the edges after the cut (the same key test as the states), `--max-millis`.
