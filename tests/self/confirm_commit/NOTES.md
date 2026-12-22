# Phase-B commit and failure

Use this model to check the publication of one batch of late states and the sweep that follows it.
Phase B stores states that the confirming pass did not find in a disk run. A sweep writes pinned states
from the recent table (R) into runs. The model keeps the candidate and discovery-order rules from
[`confirm.tal`](../seen_files/confirm.tal). It does not change those rules or test filter direct acceptance.

## Assumptions

- Workers are parked throughout the modeled publication and sweep. A nonempty batch has at most two late states.
  The model assumes the full batch reaches the retained-sweep threshold. It does not calculate that threshold.
- The model uses two decoded reader queues, two held heads, one batch and a grown level writer.
  The model counts these owners separately from the recorded charge. Units are symbolic, not bytes or RSS.
- Exact mode uses variable-width state and key columns with separate offsets. Fingerprint mode uses fixed-width rows
  and does not take either exact offset step.
- Two abstract replacements make a failure after the first replacement visible. `retention_inputs` records
  the inputs under consideration. The model does not check which entries remain cached or calculate their capacity.
- The flat sorter emits one pin per leaf from a single modeled sort range. The model checks scratch reuse, ordering,
  and coverage. It does not check range partitioning, the zero-fingerprint special case, tier compaction, or actual sort bytes.
- `stores` counts accepted level entries. Visible graph rows can outlive a failed level append, but that append does not
  advance the accepted prefix. The model does not require truncation, crash recovery or successful unlink.

## Code correspondence

| Model boundary | Native code |
|---|---|
| `r_row`, `r_offset`, `r_key`, `r_offset_fail`, `r_key_fail` | `src/explore/storage.rs::StateTable::push_indexed` writes state bytes first. `src/explore/offset_index.rs::OffsetIndex::push` advances the visible count only after appending the offset. `src/explore/memory/tables.rs::push_spilled_state` restores both visible lengths when the paired key append fails. |
| `r_publish_entry`, `r_writer_fail`, `r_stop`, `r_eval_error` | `src/explore/seen_late.rs::store_late` appends the graph rows, writes the flags and level entry, then inserts the new pin into R. `publish_late` counts an entry only after that call succeeds. A state-limit stop leaves a prefix. An evaluation error can stop even after the last row. |
| `r_preflight` | `src/explore/seen_late.rs::phase_b_owned_bytes` counts readers, heap, held heads and batch. `publish_late` refreshes the level writer charge before the sweep. `src/explore/memory_charge.rs::GraphCharge::estimate` preserves overflow before subtracting duplicate ownership. `src/explore/seen_recent.rs::check_sweep_reserve` rejects overflow or a total above the configured limit. |
| `r_sort_flat`, `r_flat_emit`, `r_build` | `src/explore/visited/flat/retention.rs::sweep_bounded` reuses one sort buffer. `sweep_ranges` splits overfull ranges before sorting leaves. `src/explore/seen_flat_sweep.rs::write_flat_runs` streams the pins into private runs. This sort precedes and does not stand for survivor replacement. |
| `r_list`, `r_allocate_first`, `r_allocate_second`, `r_commit` | `src/explore/seen_recent.rs::publish_sweep` lists exact runs before it rebuilds R. `src/explore/seen_flat_sweep.rs::publish_flat` lists fingerprint runs before bounded retention. The flat path reuses a bounded survivor vector and rebuilds each shard's table and metadata. `listed_pins` records the pins in the listed runs; the model folds them into the resumed graph view only at `r_commit`. |
| `r_replace_fail`, `r_cleanup`, `r_report_prefix` | The sweep reservation guard releases its charge on exit. `src/explore/seen_confirm.rs::confirm_pass` exits phase B on stop or error before it consumes decisions. `src/explore/seen_disk.rs::seen_level_end` marks the search stopped and can apply records from the existing prefix. Cleanup cannot restart lookups or extend the prefix. |

## Checks

Run the full exposed baseline with:

```sh
talia validate tests/self/confirm_commit/confirm_commit.tal
talia check tests/self/confirm_commit/confirm_commit.tal --engine native --exact --workers 1
```

The first-level checks explore through batch commit and level finalization. The later exact-ID scenario allows
two preceding levels and witnesses a newly pinned key that collides with an older pin. The constraints stop
expansion beyond the selected boundary but still check its endpoints. The specs permit deadlock because stop and
error states are intentional. `Holds` applies to the full constrained graph; a reach check requires a trace.
The native checker uses exact model-state identity even for the fingerprint-mode scenarios.

Generate independent faulty models with
`python3 tests/self/confirm_commit/mutations.py /path/to/empty-directory`.
The script prints the mutation name, scenario, property, and expected final action for each row.
Check each copy with `--scenario SCENARIO --property PROPERTY` and the same native options. A mutation counts only
when the named property reports `Counterexample` and its trace ends at the named action. The first nine mutations
cover the original charge, overflow, listing, lookup, lifetime, offset and stop failures. The remaining mutations
test the added boundaries and the finite budget refusal.
