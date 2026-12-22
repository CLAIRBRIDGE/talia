# TALIA visited store and disk spill model

Code checked for this update: the build of the update.
`spill.tal` is the direct worker path. `ordered.tal`
is the ordered exact path. The dated sections below describe historical code.
The old reproductions under `repro/` are unchanged.

## Current code and bounds

The new cases use five nodes and two workers, with at most one stop and one I/O
error. One source per disk chunk or ordered batch makes the handoff reachable.
IDs stand for valid encoded rows. The models assume correct successful I/O and
do not prove alignment, kernel cache behavior, checksum strength, file deletion,
or persistence after a crash. They do not model the later move of the seen set
to disk. The other cases keep the earlier table-spill bounds and controls with
resident frontiers, as with `level-disk` or `ordered-frontier-disk` disabled.

| Path | What the new cases check | Fault controls |
|---|---|---|
| Direct, current file | After an interior join, workers publish their rows before spill. The current file contains only the unexpanded suffix. The next file does not become current until that suffix is exhausted. | `m_level_suffix_replayed`, `m_level_next_is_current` |
| Direct, next file | The writer starts with the published RAM prefix, including the final nonqueued record. The first disk chunk appends after that record. Only queued records expand. A level-start move and `level-disk` disabled are separate controls. | `m_level_prefix_truncated` |
| Direct, I/O mode | The request selects the direct wrapper. An `EINVAL` refusal can make the writer or reader use buffered I/O independently. The level event's `direct` field records the request. It does not show whether a descriptor used `O_DIRECT`. | `m_level_requested_is_actual`, `m_level_reader_uses_request`; positive controls cover both mixed modes and no request. |
| Direct, stop and failure | A stop at level start prevents a writer from opening. A stop inside a level abandons its next writer. A failed read is not EOF; a failed write or finish cannot publish the file. State and key lengths agree after a key append fails. A parent-column failure can leave its state row, but stops the search. | `m_level_opens_before_stop_check`, `m_level_seal_after_stop`, `m_level_read_error_as_eof`, `m_level_write_error_ignored`, `m_level_finish_error_ignored`, `m_key_append_leaves_row`, `m_parent_append_ignored` |
| Ordered, current and next | After publication, the engine can drop the payloads of the current suffix and the next prefix. Their IDs stay in order. Only the current batch reloads before expansion. A failed reload stops the search. Without `ordered-frontier-disk`, the frontier remains resident after table spill. | `om_disk_batch_not_reloaded`, `om_disk_next_prefix_retained`, `om_disk_read_error_ignored` |
| Both, report | A missing row or unreadable trace now returns `ToolError`, not a panic or a reported counterexample. The historical direct append witness is still reachable, and an ordinary stored witness still produces a trace. | `m_append_trace_panics`, `om_trace_read_panics` |

In the direct model, one logical read stands for a validated block. The model
combines open, reserve, read or write errors at their corresponding file boundary.
The direct wrapper and the actual read and write modes are different facts.
The refusal choices stay fixed across the modeled run; real files and operations
can differ. Exact variable-width rows are written by `table_spill.rs` using
ordinary file I/O. The new direct-mode cases describe the level files.

In the ordered model, cases 4–5 use the batch publisher and read the ordered
frontier from the exact state table when enabled. They have no worker level
files. They start the spill during publication to expose an existing next prefix
and a waiting current suffix at the same time.

`parallel_search/search.tal` treats the store as an atomic set and leaves out
fingerprint mode and disk rows. `cancellation/cancellation.tal` checks only that
spill happens after the workers join. This model opens the steps they treat as
one: the shard lock, one slot compare, the disk compare, the claim, the row
append, the row-by-row table write, the shard-by-shard key release, the report
and the trace read. It does not repeat the barrier (`worker_pool/`) or the
deadline thread and the 8 GiB reserve (`cancellation/`).

## Real bug: a false Holds after a deadline during a disk compare

The bug is in the direct worker path. It needs exact mode, a spilled table and
the `--timeout` clock.

1. `equals_until` (`storage.rs:121`) returns `Ok(None)` when the stop closure
   says stop. The closure reads the clock (`worker_search.rs:217`).
2. `claim_entry_until` passes `None` up. `successor::prepare` returns `None`.
3. `Search::expand` runs `break` (`worker_search.rs:332-334`). The rest of the
   transitions of this source are lost. No flag is set. `self.stopped` stays
   false.
4. `should_stop` reads the clock on one poll in 64 only (`poll_due`), so the next
   polls usually see nothing.
5. `merge_states` returns at once when the level stored no state
   (`worker_store.rs:131`). It does not reach `maybe_spill`, so it does not reach
   `stop_with_shared`.
6. `next_frontier` gets `stopped == false` and an empty list. The loop at
   `worker_levels.rs:15` ends on the empty frontier and does not call
   `should_stop`.
7. `checking.rs:220` reads the budget flag only. `--timeout` is not a budget. The
   report says Holds with exit 0.

The state that the `break` skipped can break a property. Then the report is false.

`repro/deadline_compare.tal` shows this on the real binary. The result does not
depend on a race, because the action takes longer than the timeout:

| Command (`--engine native --workers 1 --memory-limit 16`) | Result |
|---|---|
| `--timeout 1` | `never_two holds`, 4,001 states, 4,000 transitions, exit 0: FALSE |
| `--timeout 60` | `never_two` Counterexample, 4,002 states, 4,003 transitions |

The window in a normal run is small. The deadline must pass in the last level
and within about 64 polls of the level end. The default timeout is 60 s, so a
normal large run can hit it.

Not affected: `--max-millis`, because `checking.rs:220` reads its flag (the repro
confirms this, except in the short gap before the deadline thread sets the flag).
By reading the code, also not affected: fingerprint mode (it reads no disk row); a
run with no spill (no disk compare); the ordered path (`--deterministic`,
`--graph`, liveness), because `expansion.rs:150` reads the clock again and sets
`timed_out`.

The proposed fix: in `Search::expand`, in the `else` branch of `successor::prepare`,
call `self.stop_with_shared(&mut self.shared.lock().unwrap())` before `break`. The
shard lock is already free there. The late-stop rule does not
change: a search that really ended keeps its result. Parameter `fixed` models this
fix, and all properties hold with it. This model does not change `src/`.

## Fault found: a disk append error after a found violation panics

Found by the drift work of the concurrency self-model (2026-11-10), confirmed on the real binary.
Direct worker path, exact mode, a spilled table, and a disk write that fails.

1. A worker stores a new state and checks it at once (`worker_search.rs:374-380`,
   `record_checks`). A broken invariant records the state's ID in
   `graph.properties` before the level merge.
2. `merge_states` appends the rows of the level to the spilled table in ID order
   (`worker_store.rs:178-190`). An append fails (`append_state`, `?` at line 189):
   the rows and the parents of all later IDs of the level are missing.
3. Since the stop-rule change a result found before a stop or an error stays
   (`reporting.rs`, `found_before_stop`). `Facts::new` calls `own_rank`, and
   `check_rank` (`graph_read.rs:34`) indexes `graph.parents[state]` with the
   recorded ID. The vector is shorter: the process panics. Before that change the error
   came first, and the report was ToolError.

`repro/append_error_witness.sh` (with `repro/append_error_witness.tal`) shows it. It
needs no race: a file size limit (`ulimit -f`, with SIGXFSZ ignored, so the write
returns EFBIG) makes the append of the last level fail half way, and the violating
state is the last state of that level. Results on a Linux machine (native,
`--workers 1 --memory-limit 64`):

| Run | Result |
|---|---|
| no file size limit (control) | `never_last` Counterexample, 14,001 states, exit 1 |
| `ulimit -f 37390` (KiB) | exit 101: `panicked at src/explore/graph_read.rs:34:22: index out of bounds: the len is 12998 but the index is 14000`, then `native evaluation thread panicked` at `checking.rs:89:14`. The spill directory is removed. |

The verdict is not wrong: the run never says Holds. But a full disk during a large
run (the case that spill exists for) gives a crash in place of the error report.
The ordered path does not have this fault: it checks a state when it expands it,
after its row exists, and `ordered.tal` checks `report_reads_only_stored_states`.

Proposed fix (not made: this model work did not change the code): in
`merge_states`, when an append fails, drop the facts that name an ID at or past
`graph.states.len()` (`properties`, `structural_failure`) before the error returns,
so that the report gives the error. Or keep the fact and let `check_rank` and the
trace read use `parents.get`, and report the violation with no trace. The choice is
a rule decision: the first loses a real violation, the second reports one that has no
trace.

Before the fix, `report_job` gave `Panic` for a witness with no row. The current code
reads the parent with `get`, returns an error from `read_graph_trace`, and reports
`ToolError` in `with_trace`. `bug_append_witness` keeps the counterexample to
`report_reads_only_stored_states`; `append_trace_error` checks the new report.
`stored_witness` keeps the control for scenarios without a disk failure.

## Drift check (2026-11-10)

The change between the model revision and the code reviewed, on the files of the table "Actions and Rust source":

- `worker_search.rs` `expand`: the fix of the bug above. A cancelled
  comparison now calls `stop_with_shared`, and sets `incomplete` when no reason is
  due. This is parameter `fixed`. The scenarios that model the code today now set
  `fixed = True` (22 scenarios changed: all but `bug_clock_one`, `bug_clock_two` and
  `bug_wide_two`, which keep the code before the fix). The comments name the new
  lines.
- `search_lifecycle.rs` `maybe_spill`: a spill also starts when resident memory is
  near the limit (`memory::near_limit`), and the estimate now counts edge heap bytes
  (`memory::edge_heap_bytes`). The model chooses a spill at each spill point, so it
  already has every spill that these add.
- `checking.rs` and `reporting.rs`: an interrupt or a memory
  stop gives `trace::native_stop_error`, and `report_job` builds facts in
  `result_order.rs`. A violation found before a stop or an error now stays
  Violated, with `matched` false and a note (`mark_stopped_search`), so the exit code
  is still not 0. The model's `report_job` reported ToolError when an error came
  after a found violation. It now reports the violation, as the code does. So
  `io_failure_is_not_a_result` changed from "not Holds and not Violated" to "not
  Holds": with the code today, Violated after an I/O error is the intended result,
  and `trace_is_the_parent_chain` checks that the violation is real. This follows a
  change of the contract; it is not a change to make a check pass.
- `visited.rs`, `worker_levels.rs`, `expansion.rs`, `successor.rs`,
  `worker_successor.rs`, `graph_read.rs`: step markers, the `#[cfg(test)]` cancel
  hook, and `check_rank` (result_logic). No step of the model changes, but
  `check_rank` is where the fault above panics; `report_job` now models it (`Panic`).

Run after these edits (native, 4 workers): 301 jobs, every one gives its
expected result, `spill.tal` exit 0. TLC did not run on this text. These counts
changed (old, new): stop_budget_two 1,865 to 1,765; stop_budget_wide 118,212 to
106,744; fail_two 7,570 to 8,830; keys_stop_fail 32,059 to 34,579; liveness_two
3,006 to 3,230; m4 3,280 to 3,442; m5 1,950 to 2,076; m8 1,300 to 1,552. The others
are the same as in "Results". m4 and m5 are still caught by
`io_failure_is_not_a_result` in its new form (a failure with no error flag).

## Ordered path (`ordered.tal`, 2026-11-10)

`ordered.tal` models the spill on the ordered path (`ordered_search.rs`,
`expansion.rs`, `search_level.rs`, `successor.rs:36-100`, `visited.rs`,
`storage.rs`, `memory.rs:88-160`, `search_lifecycle.rs:182-214`). Exact mode only.
The graphs, fingerprints and shards are cases 0 to 3 of `spill.tal`.

What differs from the direct path, and what the model has:

- Workers only claim (`expansion.rs:177-310`). A new slot keeps its key and has no ID
  (`SeenEntry` is never reserved on this path). The coordinator publishes after the
  level: it assigns the ID, appends the row, then `seen.assign` releases the key when
  a disk table exists (`visited.rs:343-349`).
- Three spill points: the level top (line 59), the candidates (line 122) and each new
  state during publication (line 209). The caller goes on after a spill, also after
  a spill that a stop cut short: `maybe_spill` returns `Ok(true)`. The flags that the
  cut spill set end the run at the next `check_stop` or at `next_frontier`.
- A cancelled compare: `equals_until` returns `None`, `claim_entry_until` returns
  `Ok(None)`, and `expansion.rs:139` drops the transition with no flag. A transition
  also drops when the clock passed before its claim (`expansion.rs:119-125`). What
  makes such a loss visible: `expand_state` reads the clock again at its end
  (`expansion.rs:152`), a state that the deadline skips has no Expansion
  (`expansion.rs:31`, counted at `:488-491`), and `search_level::candidates` turns
  either into `graph.timed_out` and returns `None`. This is the place where the
  direct path had its false Holds; the ordered path closes it, and the model checks
  that (`holds_covers_reachable`, `cut_run_is_not_complete`, `exact_counts` hold in
  every stop scenario).
- The stop of a claim reads the interrupt and the clock only; the spill's stop also
  reads the budget (`memory.rs:113-120`); `check_stop` reads all of them.
- A fetch takes one position (the code: 16). With 16, a level of 16 states or fewer
  goes to one worker, and the claims would not race.

Properties: `no_double_claim`, `one_slot_per_state`, `holds_covers_reachable`,
`holds_means_no_bad`, `cut_run_is_not_complete`, `released_key_has_row`,
`pending_claim_keeps_key`, `rows_unique_in_id_order`, `exact_counts`,
`io_failure_is_not_a_result`, `cleanup_always_runs`, `no_lock_held_at_report`,
`trace_is_the_parent_chain`, `report_reads_only_stored_states`; `the_run_ends` under
weak fairness. 15 `reach` witnesses show that the cases occur: a compare that hits
and one that misses a row on disk, a spill that passes an empty shard, a spill during
publication, a pending key kept at a spill, a collision list on disk, a cancelled
compare that ends as Timeout, a dropped transition that ends as Timeout, a late stop
that keeps a complete Holds, an abandoned spill that is removed, a read and a write
failure that give ToolError, a trace after a spill, and a trace read that panics.

Results (native, 4 workers and 1 worker, the same counts; 234 jobs, every job gave
its expected result):

| Scenario | Case, workers, stop, failure | States | Transitions |
|---|---|---:|---:|
| o_spill_two | 0, 2, none, none | 11,186 | 17,902 |
| o_full_shard_two | 1 (one shard, one fingerprint), 2 | 5,302 | 8,210 |
| o_keys_two | 0, 2, key table | 11,186 | 17,902 |
| o_trace_two | 2, 2, failures | 7,157 | 8,962 |
| o_stop_two | 0, 2, clock | 71,064 | 112,029 |
| o_stop_full_two | 1, 2, clock | 38,908 | 61,525 |
| o_stop_last_one, o_stop_last_two | 3 (the shape of the direct bug), 1 and 2, clock | 2,822 | 3,322 |
| o_budget_two | 0, 2, budget | 46,859 | 85,208 |
| o_fail_two | 0, 2, failures | 16,630 | 26,131 |
| o_stop_fail_two | 2, 2, clock and failures, key table | 32,666 | 44,237 |
| o_one_worker | 0, 1, clock and failures | 5,214 | 6,337 |

Case 3 has at most one state in a level, so 2 workers run like 1 (same counts).

Mutations (spec `om_*`; each gave the expected counterexample):

| # | Bug it copies | Caught by |
|---|---|---|
| 1 | `expand_state` does not read the clock at its end | holds_covers_reachable, cut_run_is_not_complete, exact_counts (a false Holds) |
| 2 | A state with no Expansion does not count as timed out | the same three |
| 3 | `candidates` does not read the level's `timed_out` | the same three |
| 4 | The disk spill releases a pending claim's key | pending_claim_keeps_key. Shown equivalent for the results: spec `om_pending_key_released_effect` holds. No claim runs between the spill and the publication that gives the ID, because expansion has joined. |
| 5 | A cancelled compare counts as "not equal" | one_slot_per_state |
| 6 | A read error counts as "not equal" | one_slot_per_state |
| 7 | Publication does not read an assigned ID | no_double_claim (exact_counts cannot fail: the model bound of ten rows stops first) |
| 8 | `seen.assign` releases the key before the row exists | released_key_has_row |
| 11 | A failed append is ignored | rows_unique_in_id_order, io_failure_is_not_a_result |

Read, not changed in the code: `search_level.rs:80-83` reads an Expansion's
`timed_out` before its successors. When a read error and the deadline come in the
same state, the run reports the timeout and does not name the read error. The run
still does not pass. `io_failure_is_not_a_result` states this: an I/O failure gives
no Holds, and a found violation after it carries a stop (an error or a timeout).

Left out of the historical ordered cases: fingerprint mode, the state limit (`take_state`), the
interrupt (the report replaces any result when the flag is set,
`checking.rs:260-270`), `--stop-at-first`, symmetry (the orbit read at
`ordered_search.rs:421` also panics on a read error), the parallel publication
threads (`parallel_publication.rs`: a stop gives `None` for an edge, and the
publisher computes it again, so no edge is lost), liveness edges, more than two
workers.

## Steps and reductions

Each action names its Rust source. These reductions keep the model small.

- The worker path of `Visited` uses `claim_entry_until` only. The
  `visited-entry` switch selects `claim_fingerprint_until`. It scans the slots in
  the same order under the same lock, so the results are the same.
- `worker_store_store` is one step: `fetch_add`, the pending row and
  `assign_pending`. No other thread reads a pending row, and a released key
  cannot belong to a pending claim, so no thread reads the ID before the join.
- `next_ids` is a set, read in ID order. The code keeps worker-order lists and
  sorts them by ID at 2 or more workers. With 1 worker the store order is the ID
  order. `frontier-order` off changes the order only, not the set.
- Transition counts are added at the count step, not at `merge_worker`. A sum
  does not depend on when it is added, and only the report reads it.
- `merge_worker` and the stop updates are folded with the `shared` lock. They
  hold no other lock and they do not block. `cancellation/` checks that
  `stop_due` does not take `shared`.
- The memory branch of `merge_states` is one step, because the workers have
  joined and the coordinator holds `shared`.
- The spill write checks stop before each row. The real check is at each 64 KiB,
  so the model has more stop points than the code. A flush failure is the same
  path as a row failure.
- `keys.bin` is one step. `states.bin` has shown the row loop.
- A stop that arrives during a disk compare gives `None` at the last line of
  `equals_until`. That is the same outcome as a stop before the compare.
- A shard is a set of nodes. Fingerprints have 4 bits, and the shard is the top
  `shard_bits` bits, as in `shard_index`. A shard has no capacity in the code, so
  "full shard" means that every state is in one shard.
- Stop inputs are monotone. Only one failure may happen in a run.
- A state ID is one model ID. The row value is the node number.

## Bounds

Five nodes, 1 or 2 workers, one failure at most, one stop at most.

| Case | Graph | Purpose |
|---|---|---|
| 0 | re-reach, 2 initial states | 4 shards. Fingerprints 7 and 8 sit on a shard boundary. Shard 0 stays empty. Each fingerprint has a collision. |
| 1 | 4 states | 1 shard: every state in one shard with one fingerprint. This is the full shard case. |
| 2 | diamond to node 4 | Trace of the bad node. Distinct fingerprints. |
| 3 | last level drops a state | The real bug. |
| 4, 5 | collisions in fingerprint mode | Node 4 is lost (case 4). A trace passes a merged state (case 5). |

## Properties

Property 1 of the task: `no_double_claim`, `holds_covers_reachable`,
`holds_means_no_bad`, `released_key_has_row`, `rows_unique_in_id_order`.
Property 2: `exact_never_merges`, `fingerprint_merge_is_a_collision`,
`fingerprint_closure`, `warning_only_in_fingerprint_mode`.
Property 3: `exact_counts`, in every interleaving and at every spill point, with
no spill too (`no_spill_two`).
Property 4: `io_failure_is_not_a_result`, `cleanup_always_runs`,
`no_lock_held_at_report`. Property 5: `trace_is_the_parent_chain`.
Property 6: the cases above and the `reach` witnesses. `the_run_ends` is liveness,
under weak fairness of each thread. Spec `unfair_threads` shows that it depends on
that fairness.

Fingerprint mode has a limit in the model: replay ignores the transition label.
The code matches the label and the fingerprint (`graph_read.rs:180`). The
property for this mode therefore asks only for an equal fingerprint at the end of
the trace.

## Results

Run on a 16-core Linux machine. All 40 spec and scenario jobs of `spill.tal` gave
their expected result with native at 1 worker and at 4 workers (exit 0). Native
counts at 1 and 4 workers are equal in all 40 jobs. TLC state counts equal native
in all 40 jobs. `talia fmt --check` passes.

TLC ran in two parts. The full run used the text just before the last edit. That
edit added a model bound that the code scenarios cannot reach, split one spec and
renamed one. Scenarios `m2`, `bug_wide_two`, `m10` and `m12` ran again on TLC on
the final text. Native ran in full on the final text.

| Scenario | States (native = TLC) | Transitions (native) | Result |
|---|---|---:|---|
| one_worker | 3,251 | 4,152 | all exact properties hold |
| spill_two | 25,948 | 42,980 | hold; 9 spill witnesses found |
| no_spill_two | 4,888 | 8,394 | hold; the same final counts as spill_two |
| keys_two | 25,948 | 42,980 | hold |
| full_shard_two | 5,214 | 8,698 | hold |
| trace_two | 24,575 | 36,097 | hold; trace_after_spill found |
| stop_budget_two | 1,865 | 2,361 | hold: the budget flag hides the bug |
| stop_budget_wide | 118,212 | 212,565 | hold |
| stop_fixed_two | 2,220 | 2,706 | hold with the fix; 3 stop witnesses found |
| stop_fixed_wide | 106,893 | 193,238 | hold with the fix |
| fail_two | 7,570 | 9,932 | hold; write and read failure witnesses found |
| fail_wide | 36,612 | 57,880 | hold |
| keys_stop_fail | 32,059 | 46,607 | hold with the fix |
| full_shard_stop_fail | 42,171 | 73,088 | hold with the fix |
| fingerprint_two | 459 | 465 | hold; state_lost_to_collision found |
| fingerprint_stop_two | 2,021 | 2,618 | hold |
| fingerprint_trace_two | 508 | 514 | trace_with_collision found |
| liveness_two | 3,006 | 3,808 | the_run_ends holds when fair; a counterexample when not fair |
| bug_clock_one | 2,362 | 2,858 | REAL BUG: holds_covers_reachable, holds_means_no_bad, exact_counts fail |
| bug_clock_two | 2,362 | 2,858 | REAL BUG: the same; the frontier has one state, so one worker runs |
| bug_wide_two | 118,361 | 212,714 | REAL BUG: holds_covers_reachable, exact_counts fail |

Repro of the bug with the real binary (`repro/deadline_compare.tal`, native,
`--memory-limit 16`):

| Options | Result |
|---|---|
| `--workers 1 --timeout 1` | never_two holds, 4,001 states, exit 0: FALSE |
| `--workers 4 --timeout 1` | never_two holds, 4,001 states, exit 0: FALSE |
| `--workers 1 --timeout 60` | Counterexample, 4,002 states |
| `--workers 1 --max-millis 1000` | stopped at 4001 states (incomplete), exit 1 |
| `--workers 1 --timeout 1 --deterministic` | ToolError: memory limit reached at 4000 states, exit 1 |

The last row does not test the ordered path at the stop. The run fails first, on
the memory limit. So the statement above about `--deterministic` comes from
reading the code, not from a run.

Limit of the bounds: two workers at most are active, because the largest frontier
in these graphs has two states. No run has three active workers.

## Mutations

Parameter `mutation` seeds one bug. Spec `m_*` expects the counterexample.

| # | Spec | Bug it copies | Caught by | States |
|---|---|---|---|---:|
| 1 | m_lost_bucket | A shard's slots are lost when its keys go to disk | no_double_claim | 28,684 |
| 2 | m_memory_only | A claim checks memory only, so a released key misses | no_double_claim | 622,744 |
| 3 | m_parent_late | The parent ID is written after the row is visible, and a stop skips it | trace_is_the_parent_chain | 3,203 |
| 4 | m_write_ignored | A failed write is ignored | io_failure_is_not_a_result, rows_unique_in_id_order | 3,280 |
| 5 | m_read_error_miss | A read error counts as "not equal" | io_failure_is_not_a_result | 1,950 |
| 6 | m_fingerprint_on_disk | A released key matches on the fingerprint alone | holds_covers_reachable, exact_never_merges | 639 |
| 7 | m_release_before_row | The key is freed before its row exists | released_key_has_row | 48,156 |
| 8 | m_no_cleanup | An error path leaks the directory | cleanup_always_runs | 1,300 |
| 9 | m_no_warning | Fingerprint mode gives no warning | warning_only_in_fingerprint_mode | 459 |
| 10 | m_disk_hit_not_counted | A transition to a state on disk is not counted | exact_counts | 571 |
| 11 | m_full_shard | A full shard refuses an insert and reuses a slot | holds_covers_reachable | 63 |
| 12 | m_shard_key | The map key loses low bits, so a shard neighbour merges | fingerprint_merge_is_a_collision, fingerprint_closure | 89 |
| 13 | m_lock_kept_on_cancel | The cancelled path keeps the shard lock | no_lock_held_at_report | 2,362 |

Every safety property has a mutation or the real bug that breaks it.
`holds_means_no_bad` fails on the real bug. `the_run_ends` fails in spec
`unfair_threads`. Mutation 7 is a model of a key freed at store. In Rust the
compare would then report a missing row as an error, so the property catches the
cause and not a wrong verdict.

## Left out

- The ordered path: modeled in `ordered.tal` since 2026-11-10 (see "Ordered path").
- Liveness state access, symmetry and views, except that `uses_keys` selects the
  key table. A parameter `uses_keys` scenario does not model a tag or a canonical
  key: the key equals the node.
- The fingerprint value: 128 bits in the code, an arbitrary table here. That table
  does not model byte or incremental hashing. With incremental encoding the raw replay
  fingerprint has tag zero; seen keys can include a stop tag or a projection. The
  warning text and the probability formula (`checking.rs:311-320`).
- The non-parallel read path (`--disable-opt spill-io`). It takes the file lock and
  seeks, and it returns the same results. `push` seeks to the end, so a reader's
  seek does not move a write.
- The 4 GiB row limit, `SPILL_ID`, the 8 GiB cleanup reserve, the diagnostic
  counters, unrelated panics, weak memory.
- A crash, a kill or a disk that returns wrong bytes with no error. A read that
  succeeds is assumed correct. The Rust level-file reader validates each block
  before giving records to the search; the model represents rejection as a read error.

## Reading the code: other points

- Trace read failure, confirmed on the real binary (2026-11-10):
  `graph_trace` calls `.expect` on a disk read (`trace_values.rs:19`, `:48`, `:83`),
  so a read error after the search gives a panic and not a `ToolError`.
  `ordered_search.rs:421` (a symmetry orbit read during the search) does the same.
  `repro/trace_read_error.sh` truncates `states.bin` while the last state expands
  (a slow guard of about 60 s), so the search needs no more reads and the trace of
  `never_last` reads row 0 from a short file. Native, `--workers 1 --memory-limit 64`,
  with and without `--deterministic` (direct and ordered path): exit 101,
  `panicked at src/explore/trace_values.rs:19:10: stored native state can be
  reconstructed for its trace: RuntimeError { message: "cannot read native spilled
  state 0: failed to fill whole buffer", ... }`, then `native evaluation thread
  panicked` at `checking.rs:89:14`. The spill directory is removed (the unwind runs
  the drops). The run never says Holds, so property 4 holds. The message is poor:
  This was an error-reporting fault, not a wrong verdict. The current models
  expect `ToolError`; `om_trace_read_panics` keeps the historical panic witness.
- Records that the spill path did not check the deadline. The current
  code checks it (`memory.rs:51-58`, `storage.rs:262-288`). This model and
  `cancellation/` cover that.
- `docs/reference/cli.md` says that Holds in fingerprint mode has a reported
  collision estimate. It does not say that a collision can also make a replayed
  trace show another state with the same fingerprint and label. The chance is
  very small, but the docs do not state it.
- `talia fmt` refuses `any f in xs, a, b in ys { ... }` in a large file with
  "formatting would change the lowered model". The model uses nested `any`.

## Actions and Rust source

| Rust function | Model action |
|---|---|
| src/explore/worker_levels.rs expand_levels | expand_levels_top, expand_levels_stop_check, expand_levels_start, expand_levels_join, disk_level_top |
| src/explore/worker_ram.rs expand_ram_level | ram_after_join, move_current_file |
| src/explore/worker_disk.rs level_to_disk, waiting_writer | move_current_file |
| src/explore/worker_disk_chunks.rs expand_chunks | read_current_file, write_next_chunk, after_disk_write, finish_next_file |
| src/explore/level_file.rs LevelReader::next_block, LevelWriter::finish | read_current_file, finish_next_file |
| src/explore/direct_io.rs wanted, open, write_blocks; src/explore/direct_read.rs read_block | direct_requested, move_current_file |
| src/explore/ordered_disk.rs drop_resident, load, enqueue | ordered_next_frontier, expand_level_start, ordered_publish_assign |
| src/explore/worker_levels.rs expand_level | expand_level_should_stop, expand_level_fetch, merge_worker |
| src/explore/worker_search.rs expand | expand_transition_poll, expand_count_destination, claim_unlock_cancelled |
| src/explore/worker_search.rs should_stop | expand_level_should_stop, expand_transition_poll |
| src/explore/worker_search.rs stop_with_shared | folded in the stop branches |
| src/explore/worker_search.rs fail | claim_unlock_error |
| src/explore/worker_search.rs maybe_spill | search_maybe_spill |
| src/explore/visited.rs shard_index | fn shard_index |
| src/explore/visited.rs claim_entry_until | claim_entry_until_lock, claim_entry_until_scan, claim_unlock |
| src/explore/visited.rs matches | claim_entry_until_scan |
| src/explore/visited.rs SeenEntry::reserve | seen_entry_reserve |
| src/explore/visited.rs assign_pending | worker_store_store |
| src/explore/visited.rs release_stored_key | append_state |
| src/explore/visited.rs spill_until | visited_spill_until |
| src/explore/storage.rs StateTable::equals_until | equals_until |
| src/explore/storage.rs StateTable::push | append_state |
| src/explore/storage.rs StateTable::spill_until | storage_spill_until_states, storage_spill_until_keys |
| src/explore/storage.rs NativeSpill::new | spill_state_tables_new |
| src/explore/storage.rs NativeSpill::reserve | spill_state_tables_new, append_state |
| src/explore/storage.rs SpillDirectory::drop | report_and_cleanup |
| src/explore/worker_store.rs store | worker_store_store |
| src/explore/worker_store.rs merge_states | merge_states |
| src/explore/worker_store.rs append_state | append_state |
| src/explore/memory.rs spill_state_tables | spill_state_tables_new, spill_state_tables_classify |
| src/explore/memory.rs push_spilled_state | append_state |
| src/explore/memory.rs close_cli_spill | report_and_cleanup |
| src/explore/search_lifecycle.rs next_frontier | next_frontier |
| src/explore/search_lifecycle.rs check_stop | folded in the stop branches |
| src/explore/checking.rs check_with_options | checking_budget_poll, report_and_cleanup |
| src/explore/reporting.rs report_job | report_job |
| src/explore/trace_values.rs read_graph_trace, with_trace | report_job, graph_trace_walk, graph_trace_read |
| src/explore/graph_read.rs graph_state | graph_trace_read |
| src/explore/graph_read.rs replay_successor | fn replay_node |
