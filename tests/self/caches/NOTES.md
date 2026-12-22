# TALIA caches and value arena models

Component 7 of `keys.tal` (action relations) and the drift review
of the code.

## Drift check (2026-11-10)

The change between the model revision and the code reviewed, on the files of the function table below. Only these
changed, and none of them changes a modeled step:

- `value_arena/identity.rs`, `value_arena.rs`, `value_arena/collect.rs`:
  `FunctionValue::Named` has a second field, the expression that names the function
  (for the error location of a call through it). The identity digest now holds that
  field, so two names of one function at two places are two values. An evaluation
  key that holds such a value is finer, never coarser: a hit still needs equal
  inputs. The models do not have function values.
- `value_gc.rs`: `export_states` is no longer a root, because the report graph
  (`graph_capture.rs`) holds `trace::Value` copies and no arena value. The root list
  under "Left out" is updated.
- `compiled_eval/calls.rs`, `value_types.rs`, `checking.rs`: the hidden switches
  `diag_no_ranges` and `diag_no_contracts` are gone, and `diag_no_memo` is the `memo`
  switch (`no_memo`). The evaluation key is the same.
- `value_arena/front.rs`, `worker_pool.rs`, `value_gc.rs`: step markers only.

`worker_pool/pool.tal` checks the pool, the barrier and the epoch load. These
models do not repeat that. They take two of its results as given: workers are
idle during a collection (`no_expand_during_collection`), and an expansion reads
the newest epoch (`expand_sees_newest_epoch`).

There are two models.

- `arena.tal` has threads that race. It models the interner, the front tables,
  the box pool of `WorkerCaches`, the collection, and two caches keyed by value
  identity. An address is an identity, and a sweep can free it for reuse.
- `keys.tal` has one thread per query. It asks one question for each cache: does a
  cached answer equal the computed answer? A scenario runs one cache.

`mutants.py` seeds the mutations. Run it from this directory on a Linux machine.

## Caches

| Cache | Switch | Model | What it checks |
|---|---|---|---|
| Value interner | none | arena | One entry per value, also in a race |
| Front table | `intern-front` | arena | Epoch, arena and content checks |
| `WorkerCaches` pool | none | arena | A box has one holder; clear needs all boxes back |
| Guard cache (B2) | `guard-cache` | arena | Stale keys after a sweep; site and binding in the key |
| Invariant memo | `invariant-memo` | arena, keys | Stale keys after a sweep; search context; only a pass stays. The table is bounded by `cache_bounds.rs` (1/32 of the memory limit over the worker tables) and replaced when full |
| Write cache (B3) | `write-cache` | keys | The old map, the key and the value are in the key |
| Classification | `classification-cache` | keys | Context (scenario, spec, group id); `action_stopped` not in the key; canonical key on a later hit; two workers between lookup and insert |
| Evaluation cache lease | `guard-lease` | keys | Captures in the key; the drop clears the table |
| Label memo | none | keys | `same_label` rejects a colliding or a stale hash |
| `structural_after` | `check-skip` | keys | No failure is lost, and no failure is invented |
| Derived table | `derived-pair` | keys | A replaced slot loses its values |

Not modeled: `action_relations`, `state_validation`, `instance_lists`, type memos,
`constructor-cache`, `visited-entry`, `frontier-values` as a switch (its values
are roots in `arena.tal`), `action-buffers`, `read-owned`, `tableau-memo`.

The order follows where a wrong answer is most plausible. The caches keyed by
identity come first, because an address can come back with another value. The
caches with a key that omits an input come next: classification and the lease.

## Reductions

Each reduction joins steps that no other thread can observe.

- Front table steps are one step with the code next to them. A front table is
  thread-local, so no other thread can read it. The shard lock stays a separate
  step, because other threads contend for it. A miss holds the lock across two
  steps, so a race on one value shows.
- Guard and memo steps do not share a step with the interner, but each one is
  atomic. Each table belongs to one leased box, and `lease_held_once` checks that.
- One pool stands for all pools of `with_worker_caches` (`eval_cache.rs:196`). The
  code has one pool per cache, so a thread can pair boxes differently. Each table
  is read alone, so each table sees the same behaviors.
- Mark and sweep are atomic. Workers are idle, so nothing observes the steps
  between them. Marks recurse one level, because content 2 holds content 0.
- The barrier is one step. `pool.tal` checks the barrier.
- The tag at `value_arena/front.rs:56` is left out. It can only reject, so the
  content check is the only guard in the model. This is the worst case.
- The allocator may choose any free address. This is the worst case for identity.
- In `keys.tal` one query is one step, except for classification. Each other cache is
  private to a leased box or is held under one mutex. Classification (since the symmetry lock change of
  2026-11-14) holds its shard lock for the lookup and again for the insert,
  and computes the clauses and the canonical key with no lock (`successor.rs:248-281`,
  `:293-311`). So component 0 has two workers, a lookup step and an insert step
  (`classify_successor_remember`), and the other worker can act between them.
  `table_entries_equal_computed` checks each entry against its context; the insert
  must set the context again (k20, k21).
- The classification tag (`successor.rs:75-79`) happens after the cache, so it is
  left out.
- That model covers the byte-keyed classification table. In flat fingerprint mode, incremental
  encoding can use a worker-local cache of state-constraint results keyed by the raw state
  fingerprint. It does not cache action constraints, views or symmetry. `fingerprint_classification.tal`
  checks the lookup and separate risk count, assuming no collision in the ordinary scenario.

## Bounds

`arena.tal`: 2 workers and the caller, 2 or 3 levels, 3 to 5 addresses, 2 front
slots, 1 guard entry per box. Plan 0 has a race on one value and a parent that
holds a child. Plan 1 has few addresses, so a sweep gives an address to another
value. Plan 2 has a second arena on the caller, which is dropped after level 0. That
arena has its own `Explorer`, so the guard and memo tables do not serve it.
Collection may or may not run before each level. The bound on the guard table is
a limit: a real table keeps an entry longer than one slot does.

`keys.tal`: 3 encodings and 5 contexts; 2 states, arguments and binders; 3 labels
with one hash collision; 2 variables with 3 values; 2 searches; 3 derived states;
4 to 6 queries.

## Caches not modeled (2026-11-10)

Ordered by the risk of a wrong cached answer. "Reasoned" means read, not checked.

| Cache | Code | Why not modeled |
|---|---|---|
| Action relations (no switch) | `compiled_eval/calls/action_calls.rs:35-110`, `expression_calls.rs:5-18` | Now modeled: `keys.tal` component 7, with k16-k19. It had the highest risk: its key is a hand-picked capture set (locals, and the successor slots only when a function value is present), so a missing input gives a wrong boolean for an action used as a predicate (step properties, refinement). Resolve replaces primed reads in an action by the assigned values (`resolve/next_reads.rs`), so an action body cannot read another action's successor slots, except through a function value; that is why the slots join the key only then. |
| Fairness successors | `fairness_cache.rs`, `liveness/fairness.rs:157-203` | Reasoned. Key (predecessor ID, fairness condition); a new table for each level (and for each publication worker); only a successful generation is kept; the frame and direct-instance checks come first. Every input of the answer is in the key. Owned by the liveness jobs' area (`src/explore/liveness/`). |
| State validation | `refinements.rs:336-349, 375-470` | Reasoned. Types by (symbol, value), ranges by (symbol, value, parameters), domains by (expression, parameters); a domain cannot read state. Every input is in the key; types and ranges are replaced together at the entry bound of `cache_bounds.rs` (8192 without a memory limit), and domains are replaced at their own bound (none before that bound existed). |
| Classification shard tag, `cached_canonical` | `successor.rs` | Covered by component 0 except the tag, which comes after the cache. |
| Tableau memo, liveness product, liveness acceptance | `src/explore/liveness/` | Owned by other work in progress at the time; not touched here. |
| Instance lists, constructor cache, label ids | `action_reuse.rs:85`, `constant_eval.rs`, `transitions.rs` | Interners: a lookup returns an equal value, so there is no answer to get wrong. The label memo in front of the label ids is component 2. |
| `action-buffers`, `read-owned`, `frontier-values` | | Buffer reuse and evaluation shape, not cached answers. Kept frontier values are roots in `arena.tal`, and the trace runs of `parallel_search/` ran with `frontier-values` off. |
| Type memos, `visited-entry` | | `visited-entry` is a lookup path, modeled in `parallel_search/search.tal` (`entry_lookup`). |

## Left out

Weak memory: `pool.tal` covers the epoch load. Digest collisions in a bucket; the
bucket check compares content, and the shard lock covers it. `adopt` and `owns`.
Strings and symbols as kinds. Spill. The read analysis (`action_cache/analysis.rs`):
the models take the read set as given. Reasoned, not modeled:

- A guard or write read set rejects calls, function values, records and messages,
  and it walks into derived bodies. A parameter is a binding, so it is in the key.
- `validations` in an evaluation cache has the key (symbol, value) and omits the
  other parameters. This is safe, because a range cannot read a parameter: the
  checker rejects `fn f(n: Int) -> n..9` with "unknown name n". A range can read
  state, and a lease has one state.
- `cache_identity` of a lambda omits its captures. This is safe for the caches
  here, because function values cannot go into state, a tuple or a set: the
  checker rejects a lambda in a tuple. A lambda argument adds all bindings to the
  evaluation key (`compiled_eval/calls.rs:258`).
- Every value in `Explorer` and `Graph` is a root or is cleared. `value_gc.rs`
  lists them: strings, literals, constants, scenario bindings, retained roots,
  step witnesses, labels, fairness instances, kept frontier values. (Export states
  were a root; the report graph keeps no arena value.)
  `WorkerStore` is per level (`worker_levels.rs:126`), and `merge_worker` moves its
  labels to the graph. `CandidateOrder` holds encoded states only.

## Results

All counts come from native and TLC on a Linux machine. "Agree" means that
`--engine both` reported the same states, transitions and results. No property
failed in a row of this table. Spec `main` holds the safety properties.

| Model, scenario | States | Transitions | TLC | Native, 1 worker |
|---|---|---|---|---|
| arena race_all_on | 228,733 | 325,344 | agree | same (2026-11-10) |
| arena race_front_off | 207,877 | 307,000 | agree | same (2026-11-10) |
| arena race_guard_off | 125,869 | 191,160 | agree | same (2026-11-10) |
| arena race_memo_off | 170,629 | 248,424 | agree | same (2026-11-10) |
| arena race_all_off | 59,377 | 96,308 | agree (see below) | same (2026-11-10) |
| arena reuse_all_on | 41,673 | 65,664 | agree (see below) | same (see below) |
| arena reuse_all_off | 9,950 | 16,768 | agree (see below) | same (see below) |
| arena scratch_all_on | 2,667 | 2,880 | agree | same |
| arena scratch_all_off | 2,061 | 2,230 | agree | same |
| keys classification_on | 788 | 12,245 | agree | same |
| keys classification_off | 136 | 1,102 | agree | same |
| keys lease_on | 914 | 4,096 | agree | same |
| keys lease_off | 28 | 54 | agree | same |
| keys label_memo_only | 185 | 556 | agree | same |
| keys check_skip_on | 492 | 2,144 | agree | same |
| keys check_skip_off | 303 | 1,119 | agree | same |
| keys memo_on | 68 | 172 | agree | same |
| keys memo_off | 14 | 21 | agree | same |
| keys derived_pair_on | 7,063 | 39,150 | agree | same |
| keys derived_pair_off | 304 | 2,487 | agree | same |
| keys write_on | 78 | 542 | agree | same |
| keys write_off | 6 | 6 | agree | same |
| keys relation_on (new) | 13,227 | 100,484 | not run | 4 workers only |

The witness specs give the same counts, and each witness is reachable. They ran
on race_all_on (arena) and on each `_on` scenario of keys.

Limits of these results:

- The rows "see below" come from the pass before the last edit. That edit gave a
  second arena its own caches, and these plans have one arena. The last pass ran
  out of time before it reached these rows.
- The native runs at 1 worker for the race plan ran on 2026-11-10: all
  five race scenarios hold every property of spec `main`, with the counts above.
- `run_completes` holds on reuse_all_on with native and TLC, and on race_all_on with
  native. TLC timed out on it at 300 seconds on race_all_on. It is now spec
  `liveness`, on reuse_all_on only. Under that name it holds (native, 4 workers,
  41,673 states, 2026-11-10).
- Keys rows other than derived come from the pass before the derived edit. That
  edit changes component 5 only.

Property 5 is checked as follows. Each scenario compares each answer with a pure
function of its inputs, and that function does not depend on a switch. So each
switch setting gives the answers of that function. `answers_are_computed_answers`
and `run_gives_all_answers` hold for `intern-front`, `guard-cache` and
`invariant-memo`, one at a time and all together. The per-query assertions of
`keys.tal` hold for `classification-cache`, `guard-lease`, `check-skip`,
`invariant-memo`, `derived-pair` and `write-cache`. The label memo has no switch.

## Model errors found and fixed

- A plan interned a parent without its child. `parent_holds_its_child` found it.
- The scratch scenario named a thread that did not exist, so nothing ran.
- All arenas shared one cache table. `cached_conjunct_equals_computed` failed on
  scratch_all_on. In the code each arena has its own `Explorer`, and each `Explorer`
  has its own caches (`constant_eval.rs:9`, `trace_values.rs:159`). So this was a
  model error, not a bug.
- The derived component had two states, so a pair of slots never replaced a slot.
  Mutation k14 showed this. The component now has three states.
- Mutations a01 and a12 first gave no failure, because the plan was too short. a01
  now uses the race plan, and plan 1 has a third level.

## Mutations

`mutants.py` seeds each one in a copy, on the final model text, and runs native
only. "Caught" means that the property gave a Counterexample.

| Mutation | Copies this bug | Scenario | Caught by |
|---|---|---|---|
| a01 | No epoch check on a front table | race_all_on | no_stale_front_entry |
| a02 | No arena check on a front table | scratch_all_on | front_hit_is_canonical, no_stale_front_entry |
| a03 | Front hit without a content compare | race_all_on | handles_stay_live |
| a04 | A lease released twice | race_all_on | lease_held_once, pool_has_no_duplicate |
| a05 | The lease drops after Finish | race_all_on | clear_requires_returned_leases, active_counts_leases, no_local_value_at_sweep (2026-11-10) |
| a06 | Collection skips kept frontier values | race_all_on | roots_stay_live |
| a07 | Collection skips graph labels | race_all_on | roots_stay_live |
| a08 | Collection skips literals | reuse_all_on | roots_stay_live |
| a09 | Mark does not reach a child | scratch_all_on | children_stay_live |
| a10 | Collection does not clear guard entries | reuse_all_on | cached_guard_equals_computed, cached_keys_stay_live |
| a11 | Collection does not clear the memo | reuse_all_on | cached_conjunct_equals_computed |
| a12 | Clear skips the fallback | reuse_all_on | cached_keys_stay_live |
| a13 | Clear skips the pool boxes | reuse_all_on | cached_guard_equals_computed |
| a14 | A miss inserts without the shard lock | race_all_on | one_canonical_entry |
| a15 | Guard key omits a binding | race_all_on | cached_guard_equals_computed |
| a16 | Guard key omits the site | reuse_all_on | cached_guard_equals_computed |
| a17 | Memo remembers a failure | reuse_all_on | cached_conjunct_equals_computed |
| a18 | The off path changes an answer | reuse_all_off | answers_are_computed_answers |
| k01 | Context omits the permutations | classification_on | classification_key_equals_computed |
| k02 | Context is left out | classification_on | classification_key_equals_computed, cached_constraints_equal_computed |
| k03 | A hit never adds the canonical key | classification_on | classification_key_equals_computed |
| k04 | The cache ignores `action_stopped` | classification_on | classification_key_equals_computed |
| k05 | `cached_constraints` reads entries with the switch off | classification_off | cached_constraints_equal_computed |
| k06 | The off path computes no canonical key | classification_off | uncached_key_equals_computed |
| k07 | Evaluation key omits captures | lease_on | cached_call_equals_computed |
| k08 | The lease drop does not clear | lease_on | cached_call_equals_computed |
| k09 | No `same_label` check | label_memo_only | memo_id_equals_interned_id |
| k10 | `structural_after` compares one variable | check_skip_on | failure_recorded_iff_out_of_range |
| k11 | `before` was not checked | check_skip_on | failure_recorded_iff_out_of_range |
| k12 | Memo has no search context | memo_on | memo_hit_means_passed |
| k13 | Memo remembers a failure | memo_on | memo_hit_means_passed |
| k14 | A replaced derived slot keeps its values | derived_pair_on | derived_hit_equals_computed |
| k15 | Write key omits the old map | write_on | cached_write_equals_computed |
| k16 | Action relation key omits the locals | relation_on | cached_relation_equals_computed |
| k17 | Action relation key omits the successor slots with a function value | relation_on | cached_relation_equals_computed |
| k18 | Action relation table ignores the before-state | relation_on | cached_relation_equals_computed |
| k19 | Action relation key omits the symbol | relation_on | cached_relation_equals_computed |

a05 (2026-11-10): caught. `clear_requires_returned_leases` gives a
Counterexample at 9,846 states. After it the search stops at a runtime error,
`arena.tal:419` `guard_table[b]`: "map lookup key is absent". So the cause guessed
before is right: a thread enters the next level with its old lease, gets a new box,
and the box number passes `boxes`. The earlier "inconclusive" had two causes: that
runtime error, which ended the old run as ToolError, and `mutants.py`, which did not
parse "got Counterexample, and the search stopped" (the form of a result found
before a stop, in the current code). `mutants.py` now strips the comma. The model bound
of `boxes` is not changed: the counterexample comes first in BFS order.

a14 also gives Deadlock on other properties. Duplicate entries use up the bounded
addresses. That is a bound of the model, not a code behavior.

No mutation targets these properties alone, so they prove less:
`shard_lock_held_by_inserter`, `no_local_value_at_sweep`, `parent_holds_its_child`,
`active_counts_leases`, `label_ids_name_labels`, `labels_are_distinct`,
`cached_fallback_equals_computed`.

## Modeled Rust functions

| File | Function | Action |
|---|---|---|
| value_arena.rs | intern_hashed | intern_hashed_lookup, intern_hashed_insert |
| value_arena/front.rs | values_from_slice | values_from_slice_front |
| value_arena/collect.rs | next_epoch | collect_value_garbage |
| value_arena/collect.rs | sweep | sweep |
| value_arena/collect.rs | mark_values | mark_roots |
| value_gc.rs | collect_value_garbage_with_roots | collect_value_garbage, worker_caches_clear, mark_roots |
| eval_cache.rs | WorkerCaches::with | fallback_guard |
| eval_cache.rs | WorkerCaches::enter | worker_caches_enter |
| eval_cache.rs | WorkerCaches::clear | worker_caches_clear |
| eval_cache.rs | WorkerLease::drop | worker_lease_drop |
| eval_cache.rs | CacheLease::drop | action_into_end |
| worker_levels.rs | expand_levels | level_top, level_start, level_done |
| worker_pool.rs | Finish::drop | worker_finish |
| action_reuse.rs | guard_enabled | guard_enabled |
| action_reuse.rs | action_into | action_into_begin, action_into_end |
| action_cache.rs | Caches::guard | guard_enabled |
| action_cache.rs | Caches::remember_guard | guard_enabled |
| action_cache.rs | Caches::write | write_lookup |
| action_cache.rs | Caches::remember_write | write_lookup |
| worker_checks.rs | check | check_conjunct, check_successor |
| worker_checks.rs | successor | check_successor |
| invariant_memo.rs | invariant_memo_hit | check_conjunct, memo_check |
| invariant_memo.rs | invariant_memo_remember | check_conjunct, memo_check, memo_table_full |
| successor.rs | classify_successor | classify_successor_cached, classify_successor_uncached |
| successor.rs | cached_canonical | classify_successor_uncached |
| successor.rs | cached_constraints | cached_constraints |
| successor.rs | ClassificationTable::remember | classification_table_full |
| compiled_eval/calls.rs | call | eval_call |
| transitions.rs | intern_label_memo | intern_label_memo |
| transitions.rs | same_label | intern_label_memo |
| worker_levels.rs | expand_level | worker_store_default |
| value_types.rs | structural_after | check_successor |
| derived_values.rs | Table::context | derived_get |
| derived_values.rs | Owner::get | derived_get |
| derived_values.rs | Owner::insert | derived_get |
| compiled_eval/calls/action_calls.rs | action | action_relation_call, relation_table_full |
| expression_calls.rs | ActionRelations::context | action_relation_call |
