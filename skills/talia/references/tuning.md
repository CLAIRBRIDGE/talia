# The check is slow or runs out of memory: switches that change speed only

Did the checker return a report? Read `stopped` and the result of each selected
job before raising a limit. A later stop can leave an earlier verdict intact.
If the run stopped responding without a report, save the command, input,
last observed phase and any evidence of external termination. Mark an
unobserved phase unknown. Do not infer `Timeout` or repeat the run automatically.

For a slow check or a confirmed resource limit, try one switch before changing
the model. Compare complete runs with and without it on the same machine.
Keep the same jobs and bounds, verify the verdicts and counts, and use the
phase profile and engine log to explain the difference. Report which setting
you kept and the measurements that support it.

## Switches with known tradeoffs

The measurements below apply to the named workloads. Use the middle columns to
choose a comparison on your model. A blank final cell means there is no measured
figure here for that switch.

| Flag | Kind of run it helps | Kind of run it hurts | Measurements and behavior |
| --- | --- | --- | --- |
| `--optimize auto` (the default) | Any `--fingerprint` search: the engine chooses the fingerprint scheme from the model text (a `symmetric` spec: byte scheme), otherwise the fixed default (the per-variable scheme). | None by design. | It prints which it chose and why (below). |
| `--optimize off` | A comparison: the fixed defaults. | None: the fixed default is what the engine does when no rule applies. |  |
| `--disable-opt incremental-state-encoding` | A `symmetric` spec (the engine already does this under `--optimize auto`), and a model whose states are nearly all initial. | A model with large composite values that repeat from state to state: the per-variable scheme digests each repeated field once. | Bakery, 655,200 initial states: the per-variable scheme costs about 5 to 7% (0.3 s of 4.8 s) in the initial phase, and this flag removes it. |
| `--disable-opt seen-disk` | A liveness check that fits in memory: it runs the ordered path. | A liveness check that needs the out-of-core memory of the worker route. | cf1s-folklore: 35.0 s on the worker route, 21.2 s on the ordered path; Huang: 9.0 s and 6.0 s. |
| `--disable-opt edge-ids-at-once` | A liveness or fairness check near its memory limit: the sorted route uses less resident memory. | Every other liveness or fairness check: the sorted route takes more time. | The default route used 43% (cf1s-folklore), 61% (Huang) and 71% (CoffeeCan) more resident memory; the search took 26.3 and 26.0 s with the switch against 9.8 and 9.7 s on cf1s-folklore. `--disable-opt ram-levels` and a view witness search use the sorted route in either case. |
| `--disable-opt deterministic-at-once` | A `--deterministic` or `--tlc-parity` run in exact mode near its memory limit. | The same runs with memory to spare: the sorted protocol numbers on one thread and confirms on files. | `--deterministic` keeps 48% more resident memory than the sorted protocol (406 against 274 B for each state on cf1s-folklore). A run with `--stop-at-first`, `--max-states` or `--max-millis` takes the default numbering too. |
| `--disable-opt dense-seen` | A model that is short on time and has memory to spare: doubling tables copy each member less often. | A large model near its memory limit: the default tables leave less unused table memory. | |
| `--disable-opt wide-field-cache` | None stated: the old cache only. | A model whose state has a growing list or map: the old cache drops that field past 2,048 bytes and encodes it again for every successor. | The new cache reserves 512 KiB for each worker against `--memory-limit`. |
| `--disable-opt trim-watch` | A run with a lot of memory: no trims inside a chunk. | A run near its memory limit: the watch gives free allocator memory back inside a chunk. | mc_160 at 600 MiB: the largest unused memory was 92 to 100 MB with the trim and 105 to 111 MB without it. |
| `--disable-opt arena-cap` | A run with memory to spare: the default arenas are faster. | A run with a small `--memory-limit`: the default arenas can hold more free memory, which counts against the limit. | |
| `--disable-opt malloc-thresholds` | None stated. | A run with a small `--memory-limit`: with the glibc defaults the trim threshold rises by itself to 64 MiB, so free top chunks of the arenas stay resident and count against the limit. | |
| `--disable-opt arena-per-worker` | A run with a small memory limit and few allocating threads. | A run with many workers: fewer arenas than allocating threads make them wait for one lock. | cf1s-folklore with 8 workers at 350 MiB: one arena cost 36.9 s of system CPU against 5.8 s with 8 arenas; the peak resident memory was 250 against 285 MiB. |
| `--disable-opt recent-budget` | A run whose seen set moved to disk, with memory to spare: fewer seen-file writes and reads. | A run near its memory limit: the cap saves memory. | |
| `--disable-opt level-disk` | None stated for speed. | A `--deterministic`, `--tlc-parity`, `--graph`, liveness or view run that needs the disk: it never moves to disk and stops when it reaches the memory limit. | |
| `--disable-opt ram-levels` | A liveness or fairness check near its memory limit: it takes the sorted route, which uses less resident memory. | Every other liveness or fairness check: the sorted route takes more time. A `--deterministic` or `--tlc-parity` run with no spill folder, or with `--disable-opt level-disk` too: it takes the ordered path, which can use more memory than the limit plans for. | The sorted route against the default: 26.3 and 26.0 s against 9.8 and 9.7 s on cf1s-folklore, and less resident memory. |
| `--disable-opt direct-io` | A run that moves to disk: the page cache. | None: direct I/O is off by default; the switch wins over `--direct-io`. | cf1s-folklore at 8 workers: the page cache was 5% faster, and I/O wait was 0.3 s with the page cache and 2.7 s with direct I/O. |
| `--disable-opt worker-timers` | A run with `--engine-log`: no worker reads a clock. | None, except that the `level` event has no `worker_*` fields. | The timers cost about 2% of the wall time on mc_304 with 28 workers when the log is on, and nothing when it is off. |
| `--disable-opt nofile-budget` | A run under a low limit of open files that the confirm pass would bound: as many threads as workers. | The same run: it can fail with "Too many open files". | |
| `--disable-opt spare-move` | None stated. | A run whose chunks grow by more than the room left: it can stop at the memory limit between two joins. | |
| `--disable-opt entry-id-charge` | None stated. | A `--graph` or `--graph-dir` run near its limit whose table of state IDs does not fit: it can end at the hard stop during the move of the seen set. | |
| `--disable-opt sweep-ceiling` | None stated. | A run with no `--memory-limit` whose seen sweep does not fit under the budget: it stops with "the seen sweep temporary reservation ... is over the limit". | |
| `--disable-opt edge-log-cache` | A liveness check short on memory: only the last block of the edge log. | A liveness check with memory to spare: each lookup reads, checks and parses a block again. | The default keeps the smaller of 64 MiB and 1/16 of `--memory-limit` of parsed blocks. |
| `--eviction-threshold RATIO` | A run that stops at the memory limit: a lower ratio (0.5) starts the move to disk earlier. | A run that fits: an earlier move costs time. | |

`--deterministic` and `--tlc-parity` do not turn `edge-ids-at-once` or
`deterministic-at-once` off, also with `--stop-at-first` or `--max-states`. The
`optimize` line of the report says `default` for them, and the output is the
output of one worker.

The number of value arenas is not a flag today: on cf1s-folklore the cap cost about
4 s of 21 s, and the engine does not judge it.

**Read the engine's choice.** A run with `--fingerprint` prints one line on stderr:
`optimize: fingerprint scheme = bytes (decided by model text: symmetry ...)`. The
`--json` report records these choices in the top-level `optimize` **array**
(each entry has `scenario`, `setting`, `choice`, `decided_by`, and `because`;
select by `setting` and `scenario` when multiple choices are emitted). The engine log has it as
the event `optimize_choice`. The engine decides from the model text only, so it can be
wrong for a model that the text does not describe (Bakery, above). If the choice looks
wrong for your model, run again with `--optimize off` or with the `--disable-opt` flag
of the other scheme and compare.

## Every other switch

Use `talia check --help` for the exact effect of each switch below. These
cover expression evaluation, state storage, parallel search, liveness,
symmetry and TLA+ generation. No specific cost is given for these switches.
Change one at a time to isolate a difference between runs.

A name that starts with
`tla-` works with `--engine tlc` or `--engine parity`, except `tla-community-table`
and `tla-choose-points`, which work only with a `.tla` entry, on every engine.

| Flag |
| --- |
| `--disable-opt singleton-union` |
| `--disable-opt action-buffers` |
| `--disable-opt decode-arrays` |
| `--disable-opt liveness-reserve` |
| `--disable-opt liveness-product` |
| `--disable-opt case-slots` |
| `--disable-opt liveness-poll` |
| `--disable-opt tableau-merge` |
| `--disable-opt tableau-memo` |
| `--disable-opt read-owned` |
| `--disable-opt dynamic-expansion` |
| `--disable-opt tuple-membership` |
| `--disable-opt visited-entry` |
| `--disable-opt guard-cache` |
| `--disable-opt write-cache` |
| `--disable-opt constructor-cache` |
| `--disable-opt spill-io` |
| `--disable-opt check-skip` |
| `--disable-opt parallel-init` |
| `--disable-opt parallel-publish` |
| `--disable-opt memo` |
| `--disable-opt operand-fusion` |
| `--disable-opt frontier-values` |
| `--disable-opt derived-pair` |
| `--disable-opt invariant-memo` |
| `--disable-opt intern-front` |
| `--disable-opt guard-lease` |
| `--disable-opt classification-cache` |
| `--disable-opt frontier-order` |
| `--disable-opt worker-pool` |
| `--disable-opt level-block-compression` |
| `--disable-opt liveness-search` |
| `--disable-opt batch-publication` |
| `--disable-opt symmetry-prune` |
| `--disable-opt ordered-frontier-disk` |
| `--disable-opt row-slabs` |
| `--disable-opt join-trim` |
| `--disable-opt recent-cache` |
| `--disable-opt candidate-dedupe` |
| `--disable-opt seen-filter-direct` |
| `--disable-opt ram-budget-gate` |
| `--disable-opt tla-constant-hoist` |
| `--disable-opt tla-membership` |
| `--disable-opt tla-let-share` |
| `--disable-opt tla-simplify` |
| `--disable-opt tla-range-proof` |
| `--disable-opt tla-inline-args` |
| `--disable-opt tla-community-table` |
| `--disable-opt tla-choose-points` |
