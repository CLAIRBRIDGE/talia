# Coverage of the disk protocols: the edge spool, the parent tables and the early candidate entry

The rule of this folder: a change to a protocol of the disk code lands with a self-model change and a
caught mutant, or with two lines that name the model and the invariant that cover it. Three owed items.

## (a) The edge spool (`src/explore/seen_edges.rs`): new model `edge_spool.tal`
Run: `talia check tests/self/seen_files/edge_spool.tal --exact`. 68 checks, 2,279 states in the main scenario.
The model has 2 workers that push rows, joins at any time, 3 partitions, batches of 2 rows, flushes at any time, a stop at
any time before the delivery, and 2 levels (the first with 6 rows, the second with 3).
- `delivered_ascending`: the edges come out strictly ascending by (source, t).
- `done_is_complete`: a finished level has every row once, and pushed = written = resolved = delivered.
- `stop_drops_all`: a stop leaves no spool, no resolved file, no pending row, and delivers nothing.
- `files_removed_at_end`, `lookup_ascending` (the lookup gets ascending queries), `no_false_alarm` (the counts 6 and 7
  never fire without a fault). Witnesses: a stop before and during the resolve, a partition of two batches and of two
  segments, a merge of two resolved segments, a second level.
Caught mutants (each by the invariant named): 1 the partition stream in (source, t) order (`lookup_ascending`);
2 the delivery without a merge, and 3 a flush without a sort (`delivered_ascending`, run with the strict check off; with
it on, the same faults end in an error and not in a wrong delivery); 4 a stop that leaves the spool (`stop_drops_all`);
5 a stop that goes on to deliver (`done_is_complete`); 6 the files not removed at the end (`files_removed_at_end`).
The four faults of the count tests (`edge-lose-buffer`, a lost partition, `edge-drop-segment`, a row spooled twice) end
in the error of count 6 or 7 with the counts on, and reach a finished wrong level with the counts off.
Not modeled: the block format, exact-mode keys (the order compares the key after the fingerprint), the disk limit and the
memory budget of a pass, `direct_io`. Tests only for those: `src/explore/seen_edges_tests.rs`,
`seen_recent_tests/edges.rs`. The lookup that serves it (interface I1) is taken as given; `run_ids.tal` (in the main branch;
this line said "not in the main branch") covers the IDs that it answers; `edge_target.tal` covers the lookup of an edge target.

## (b) The parent tables on disk (`columns.rs`): new model `../spill/parent_table.tal`
See `../spill/PARENT_TABLE.md`.

## (c) The early candidate entry (`enter_candidate_mode`): covered by existing models, no new model
1. `seen_files/confirm.tal:131-132` (`init`: R holds the initial state and it is pinned, no run) with `sweep`
   (`confirm.tal:233`, any join, any time) and the invariants `stored_in_r_or_runs` (:383), `pinned_in_r` (:389) and
   `no_double_store` (:381): the entry is the state of the protocol before its first chunk, and a sweep at any join is the
   free choice that "R has no count cap, written when the memory rule says" makes. Also
   `seen_move/move.tal:137` (`begin_sweep`, the initial move that lists every pinned row) with `stored_once` (:360),
   `no_lost_rows` (:363) and `disk_switch_follows_move` (:339).
2. Not covered by a model, tests only: the memory rule itself (`early_rule`, the first sweep fixes the cap at the size of R)
   changes speed and memory, never a result; `src/explore/seen_recent_tests/early.rs` and `tests/it/native/seen_disk/early.rs`.
   The I2a part (IDs in R, runs of kinds 2 and 4) is in the main branch (this line said "not in the main branch"); its model is `run_ids.tal`.
