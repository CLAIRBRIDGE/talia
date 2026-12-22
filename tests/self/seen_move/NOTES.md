# Bounded fingerprint sweeps

Run the model and mutation checks with a native Talia binary:

```sh
python3 tests/self/seen_move/check.py /path/to/talia /path/to/new-output-directory
```

The driver checks model states with `--exact`. The search **inside** the model uses fingerprints.
The sweep receives already computed fingerprints, so the model applies to both byte
fingerprints and incremental fingerprints. The model does not check either hash formula.
The controls explore every reachable model state. The mutants stop at the first counterexample
to their selected invariant. A parse error, runtime error, or timeout does not count as a kill.

## What the model checks

The initial move lists the whole pinned table. Only then does it release the table, check the
stored count, and turn on disk mode. Later, a retain sweep publishes new pins before keeping
up to half the recent-table cap as cache entries. A release sweep leaves the table empty.

With cap 4 and headroom 1, a join with one pin and two cache entries skips the retain sweep.
The count check at that level end includes the pin. Another join has more than four live
recent entries. The cap controls sweep frequency and the number of cache survivors; it
does not bound live entries between sweeps or all stored states. The final release has two
pins, below the retain trigger, and still writes them.

The move, retain, and release fixtures admit a reserve at 24, 90, and 75 model units,
respectively. The paired fixtures are one unit short and refuse before writing. The charge
includes stored rows, the old recent table, earlier run metadata, parked workers and level
owners, and any live compare and late-batch owners. The temporary reserve is a separate charge.

The sorter splits a range when its entries do not fit. Smaller ranges emit sorted chunks.
The zero fingerprint travels outside the sort buffer. A partition writer stays open between
chunks from the same partition; the model checks the contents, order, and count of its runs.

A finished private file does not make a fingerprint visible. A cut during writing or just
before listing leaves two previous sweeps visible in the interruption fixtures. An unlink
failure can leave a private file behind without listing it. A rebuild failure **after** listing
keeps all three sweeps visible and can leave stale pins. The search stops before using those
pins or claiming completion from an empty next level.

## Rust code represented

| Model step | Product code |
|---|---|
| Park and charge owners | `src/explore/worker_disk_chunks.rs`: `expand_chunks`, `level_overlap_bytes`; `src/explore/seen_late.rs`: `phase_b`, `publish_late`; `src/explore/seen_recent.rs`: `sweep_current_bytes`, `hold_sweep_reserve` |
| Compare the reserve, then release it | `src/explore/seen_recent.rs`: `check_sweep_reserve`, `SweepReserve::drop`; `src/explore/seen_flat_sweep.rs`: `write_reserve`, `publish_flat` |
| Move, count and enable disk mode | `src/explore/seen_flat_sweep.rs`: `publish_flat`; `src/explore/seen_disk.rs`: `move_seen`, `check_stored` |
| Retain and release | `src/explore/seen_recent.rs`: `sweep_if_full`, `publish_sweep`; `src/explore/visited/flat/retention.rs`: `retain_bounded`; `src/explore/seen_confirm.rs`: the uncached release after phase B |
| Sort and publish partition runs | `src/explore/visited/flat/retention.rs`: `sweep_bounded`, `sweep_ranges`; `src/explore/seen_flat_sweep.rs`: `write_flat_runs` |
| Stop and keep only listed runs visible | `src/explore/seen_flat_sweep/files.rs`: `rollback`; `src/explore/seen_flat_sweep.rs`: `write_flat_runs`, `publish_flat`; `src/explore/seen_error.rs`: `stop_seen`; `src/explore/worker_disk_chunks.rs`: abandon the stopped level |

The model uses one shard, two workers, and small nonempty batches. It does not model the
move heuristic, fingerprint collisions, age ranking, empty sweeps, run tier compaction, or
I/O recovery after restart. The byte counts in the Rust storage gate remain separate from
the model charges. The model also excludes candidate comparison, wait tokens, and the
confirm failure protocol.
