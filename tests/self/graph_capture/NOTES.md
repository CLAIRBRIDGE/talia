# Order of the report graph capture on the worker route

Run the model and its mutants with a native Talia binary (release build):

```sh
python3 tests/self/graph_capture/check.py /path/to/talia /path/to/new-output-directory
```

The driver checks with `--exact`, 1 worker. Control: 14 Holds and 2 Witness (case `grid`: 19 states,
case `chain`: 14 states), then four mutants, each a traced Counterexample of its own invariant.

## What the model checks

At level k the search stores the states of level k + 1 (phase B, or the merge of a RAM level), and the
capture takes each state once, in ID order. After that, the edges of level k are resolved and delivered
in (source, t) order. So when an edge arrives the capture already holds its source and its target.
The two cases have an edge to an older state, a self edge, two edges to one state, and an edge
back to state 0.

| Invariant | Mutant that breaks it |
|---|---|
| `captured_once_in_id_order` | `state_captured_twice` |
| `target_captured_before_edge` | `edge_before_target_captured` |
| `states_before_level_edges` | `edges_before_the_states_of_the_level` |
| `edges_in_source_t_order` | `edge_out_of_order` |

## Rust code represented

| Model step | Code |
|---|---|
| `capture` | `search_setup.rs`: `capture_state`; `graph_capture.rs`: `Capture::state`, `stopped_state`, `next_state_id` (a worker-route caller must call it at `merge_states` and in `append_state_rows`, which also serves phase B late states in `seen_late.rs`) |
| `end_store`, `end_level` | the level loop, `worker_levels.rs`: `expand_levels` (the call at the level end, after `expand_disk_level` or the RAM merge) |
| `deliver` | `seen_edges.rs`: `resolve_edges_with` (ascending (source, t)); `graph_capture.rs`: `deliver`, `Capture::resolved_edge` |
| the check of the model | `graph_capture.rs`: `resolved_edge` refuses an edge whose source or target is not yet captured (an engine error) |

The worker route is in the main branch (`worker_live.rs`; corrected 2026-11-21: this note said "not in the main branch yet"). It calls
these in this order (and the levels in memory now deliver through the same closure; no step here names that route), and `tests/it/check/report_graph_move.rs` compares the bytes of the graph with the RAM run.

## What the model does not check

The values of the states and the rows that the report holds, the seen move and its numbers, a state that a
constraint stops (its flag must be known before the state is captured: `seen_late.rs`), the size limit of
the graph, a stop in the middle of a level, and more than one search graph. Only the order is modeled.
