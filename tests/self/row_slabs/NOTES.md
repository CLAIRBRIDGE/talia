# Row slab checks

Run `talia check tests/self/row_slabs/slabs.tal --engine native --exact`.
This file checks the listed schedules and their prefixes. It does not enable other action orders.

The [original model](original.tal.ref) has separate evidence. Its 600-second native search stopped
after 8,267,678 states without a verdict. The [release-only induction](INDUCTION.md) proved its
`reference_counts` invariant. The induction did not prove the other invariants or the fair cleanup
property. Keep the original file outside case discovery; do not use it as a quick check.

## What the bounded model checks

Every scenario checks the original 14 safety predicates without changes. The witness spec for each
scenario checks that the actions under test occur. The schedules include explicit stutter.

| Scenario | Key witnesses |
|---|---|
| `clone_drop` | One clone holds its source while another worker drops the other handle. The clone completes. |
| `memo_install` | An open slab has a reservation. The worker publishes the row and keeps it in the memo. |
| `open_release` | The worker installs a memo. The valid branch then closes and unmaps the slab. Only M3 reaches the faulty retry. |
| `foreign_unmap` | A row pins a partly filled slab after close. The worker exits, then the other worker drops the last handle. |
| `row_offsets` | Two published rows are live on the same slab and generation. Only M5 makes them overlap. |
| `memo_key_reuse` | A second settle hits the memo before any reuse. Only M6 permits a stale hit after reuse. |
| `rollover` | A full slab closes and a replacement map fails while a foreign worker still holds a row. |
| `reuse_after_search` | A row survives search release. Its last drop permits reuse of the slab address. |
| `release_errors` | The model sees map failure and both trim failures. Failed final unmap leaves a mapping outside the logical count. |
| `debug_errors` | The model reaches the debug assertion on a failed trim or final unmap. |
| `payload` | Zero, oversized, inline and disabled paths preserve content. A heap copy survives the slab's unmap. |
| `budget_drain` | A stopped worker with no starts left still has an open slab. A terminal exit start permits reclamation. |

`budget_drain` checks a completed path. The original `success_only / stopped_budget_exhausted_reclaims`
job asks whether all fair paths drain, which these checks do not establish. The unrestricted jobs
for `ownership_core`, `core_witnesses`, `mutation_only_witnesses`, `release_failure_witness`,
`debug_failure_witness` and `successful_cleanup` were not run in this port.

## Match to the Rust source

| Rust code | Model and limit |
|---|---|
| [`RowBlock::settled`, `take`](../../../src/explore/row_slab.rs) | Reserve takes one count. Publish replaces the reservation with a row handle. One slot represents a fitting row. The model does not compute the 64-byte header offset, 16 KiB maximum row size, or 256 KiB mapping layout. |
| [`RowBlock::clone`, `RowBlock::drop`, `release`](../../../src/explore/row_slab.rs) | Each live handle owns one count. The model separates clone borrow from acquisition and final release from the OS result. It does not check atomic ordering, the acquire fence, or pointer provenance. |
| [`Thread::close`, `Thread::release`, `Search::drop`](../../../src/explore/row_slab.rs) | Close removes the open owner. Thread/search release also drops memo owners. Full slab rollover closes the slab without clearing the memo. The model does not execute TLS teardown. |
| [`RowBlock::settled` memo](../../../src/explore/row_slab.rs) | One memo slot retains the heap key and the slab row. A hit compares the key address. The model's saved generation and content detect stale hits. Rust has four slots per thread; the model does not check their replacement order. |
| [`EncodedState`](../../../src/explore/mod.rs), [`encoding.rs`](../../../src/explore/encoding.rs) | `Inline` bypasses `RowBlock`; `Heap` and `Tail` can settle a block. A matching tag can share a `Tail` block with its key. One model content token stands for the row bytes. The model does not check tags or `Arc` layout. |
| [`RowBlock::on_heap`](../../../src/explore/row_slab.rs), [`ordered_publish.rs`](../../../src/explore/ordered_publish.rs) | `copy_on_heap` keeps a separate content value and no slab owner. Rust uses this path for a cached concrete successor when a view exists. |
| [`recent_add_key`](../../../src/explore/visited/recent.rs) and [`visited/claims.rs`](../../../src/explore/visited/claims.rs) | Exact visited keys can be slab handles, including keys in the recent table after the move to disk. The model does not distinguish key owners from other external handles. It does not check the recent table's cap, sweep or byte estimate. |
| [`map`, `unmap`](../../../src/explore/row_slab.rs) | A successful map starts with one open owner. On failed final `munmap`, release mode keeps the mapping but decrements the logical count. Debug stops at the assertion, before that decrement. Trim failures record outside leaks separately. |

The current `slab_identity`, `parked_heap_bytes` and `parked_thread_bytes` support memory accounting.
The model does not check their estimates or the resident memory limit. In particular, a mapping
stays mapped while any owner remains, regardless of how much payload the owner holds.

The field cache lives outside the slabs and retains no arena values or row handles. The
materialized row has the same canonical bytes. The model covers slab ownership for that row,
not the field cache, its epoch, or the separately stored fingerprint.

## Reproduce the mutation checks

`replay.py` uses the sealed original actions and predicates. It adds one program counter to select
scheduled calls. The generator removes its own counter writes and checks that it recovers the
original action and init text. The post-R schedules for M1–M6 keep the original reachable states,
including the branches blocked by the unchanged guards.

```sh
cd tests/self/row_slabs
python3 replay.py > "$scratch/slabs.tal"
talia fmt "$scratch/slabs.tal" | diff - slabs.tal
talia check slabs.tal --engine native --exact --max-states 1000 --timeout 60

# Example: run M1 in a scratch directory, then select its checks separately.
python3 replay.py --mutant M1 > "$scratch/M1.tal"
talia check "$scratch/M1.tal" --engine native --exact --scenario clone_drop --property '<structural>'
talia check "$scratch/M1.tal" --engine native --exact --scenario clone_drop \
  --property clone_happened --property concurrent_clone_drop
talia check "$scratch/M1.tal" --engine native --exact --scenario clone_drop --property reference_counts
```

The last command must report `Counterexample` and exit 1. For M3, M5 and M6, the mutant-only reach
also exits 1 because that reach expects `Unreachable` in the control. Require the named trace;
an error, a bound stop, or a timeout cannot detect a mutation. Generate each mutant from the
original, not from another mutant.

| Mutant | Scenario | Changed action | Required counterexample | Required mutant-only reach |
|---|---|---|---|---|
| M1 | `clone_drop` | `finish_clone` omits the increment. | `reference_counts` | |
| M2 | `memo_install` | `remember` omits the slab retain. | `reference_counts` | |
| M3 | `open_release` | `premature_open_release` drops a count but leaves the open slot. | `reference_counts` | `open_retry_detected` |
| M4 | `foreign_unmap` | `unmap_success` accepts a closed slab with an owner. | `unmap_has_final_initiation`, `live_handles_are_readable` | |
| M5 | `row_offsets` | `reserve` uses offset zero for both rows. | `published_rows_do_not_overlap` | `overlapping_rows` |
| M6 | `memo_key_reuse` | `remember` does not retain the heap key. | `memo_key_stays_live`, `memo_hit_matches_source` | `stale_memo_hit` |
| M7 | `payload` | `heap_fallback` returns the wrong content when slabs are off. | `fallback_preserves_content` | |
