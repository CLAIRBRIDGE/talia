# TALIA cancellation model

Bounds: 2 or 3 workers; 1-worker smoke case; one shared
mutex, one visited shard, one synchronous writer, two representative chunks.
Modes: ExploreLimit cancellation, shared deadline, resource failure, exhausted
state allowance. Clock ranks are 0 before deadlines, 1 at the cleanup deadline,
2 at the original deadline. A 10 s total and 2.5 s reserve respect the quarter cap.

The model has at most two levels, one item per worker and one optional repeat
per item. Worker 0 can put the next level in the queue. A level joins before the
next level starts. `work_exhausted` reads the queue and each worker's completed
item and return state; it does not read the reported result.
After scoped workers join, the
coordinator takes shared, polls stop inputs, spills if needed, and polls again.
`spill_after_join` checks that phase rule. The writer also takes the visited
shard to release keys. Disk-comparison callbacks read stop inputs without
acquiring shared. No background spill-write thread is invented. Pre-level
spilling uses the same owned writer protocol and is not a separate case.

The 8 GiB reserve threshold becomes an eligible spill with two chunks. Writes
and flushes have call/return steps, including error returns. `incomplete`
abstracts any result that cannot be complete, including an I/O error. Cleanup
owns the directory before writing, closes files, retires removal, then joins it.
`cleanup_ran` means removal returned or no directory was created; deletion need
not succeed. The final budget sender is dropped at call end.

Each worker, writer, coordinator, deadline receiver and cleanup actor is weakly
fair. No fairness is imposed on cancellation or clock events. File operations
must return. The model assumes coherent atomic observations; it does not prove
Rust memory ordering, elapsed response time, allocation arithmetic, thread-spawn
failure, panic/abort, property-failure witnesses, or multi-job reporting.

`stopped_at_report` captures requests or deadlines present at the final budget
poll; `late_stop` records later requests. One passing safety job is represented.
A stop before graph work ends must not produce a complete result. A stop after
the graph work ends can keep the completed safety result. The early-stop,
queued-stop and late-stop witnesses cover all three cases. This bounded model
does not establish termination for an unbounded input stream.
Cleanup is required after a stop or normal worker completion. Returned calls
stutter explicitly; nonterminal deadlocks are not exempted.

Every operation has a source comment. Main groups:

| Actions | Rust source |
|---|---|
| stop_request, time_limit_reached | search_lifecycle.rs:14 |
| budget_expired, deadline_signal*, reserve_cleanup* | budget.rs:66-92,143-165 |
| should_stop, stop_with_shared* | worker_search.rs:259-290 |
| claim_fingerprint_until* | visited.rs:165,195,231; storage.rs:154 |
| worker_store_merge_worker, run_join | worker_search.rs:195-214 |
| worker_store_merge_states*, spill_state_tables* | worker_store.rs:129-183; worker_search.rs:264-314; explore/memory.rs:46-81 |
| budget_take_state, maybe_spill_memory | budget.rs:109; storage.rs:348-359 |
| storage_spill_until*, abandon_write | storage.rs:23-27,240-311 |
| visited_spill_until* | visited.rs:349-374 |
| finish, checking_check_with_options*, report_job | search_setup.rs:296; checking.rs:196-276; reporting.rs:253-288 |
| close_cli_spill, retire_cli_spill, wait_for_cli_spills | explore/memory.rs:126,171,184 |
| spill_directory_drop, budget_drop | storage.rs:32; budget.rs:27,161 |

An older report records the former
completion rule and its six counterexamples. That rule was replaced by the
completed-safety-result rule.
