# Check options and tuning

The [command-line reference](cli.md#check) lists every `talia check` flag, its usage, the exit
status rules and the text report format. Use this page to choose limits for a run, interpret
engine decisions and tune a search.

For repeatable results, start with deterministic mode. For a search that approaches a resource
limit, check the engine's budget and spill behavior before changing individual optimizations
with `--disable-opt` or `--optimize`. The final sections cover simulation, bounded symbolic
checks and trace certificates.

## Flag details

### Parity-symbolic rules

`--engine parity-symbolic` runs Z3 and Apalache on each job. For jobs that both engines can
decide, they must agree on the outcome and the length of the shortest witness or counterexample.

A timeout on either side makes that comparison inconclusive. Talia counts it without treating
the comparison itself as a failure. At least one pair of jobs must yield a definite comparison.
Talia skips comparisons for temporal properties that Apalache cannot check and for deadlocks
that Apalache finds but Z3 cannot check.

The spec's `expect` still applies to each engine independently. A mismatch or `ToolError` fails
the run even if the other engine timed out.

### Fingerprint mode

Fingerprint mode is the default of the native engine, so `--fingerprint` changes nothing.

- For each state the engine keeps a 128-bit fingerprint and links to parent states and transitions
  instead of the full state table. Expansion keeps only the full states of the current frontier.
- To read a state for a trace or for liveness, the engine replays successors from an initial state
  and matches fingerprints.
- The report estimates how likely two fingerprints are to collide. That estimate gives no upper
  bound on the risk of a wrong result.
- The native engine automatically stores full states for liveness checks and for views it cannot
  prove safe. The report explains why.
- See [Fingerprints and `--exact`](../learn/native-exploration.mdx#fingerprints-and---exact).

### Switch rules

Use `--disable-opt NAME` to compare search strategies. Changing a switch must preserve every
job's verdict and the state and transition counts. Any counterexample must still describe a
behavior the model allows.

Search order can affect state numbers and which valid counterexample appears. Messages about the
method, such as the fingerprint collision warning, can also change. The
[flag table](cli.md#check) shows how `--seen-filter-direct` affects a printed trace. Even with
`--deterministic`, repeatability applies to the same command. Changing a switch changes the
command.

- Names starting with `tla-` normally apply to `--engine tlc` or `--engine parity`. Other names
  apply to `--engine native` or `--engine parity`.
- The exceptions are `tla-community-table` and `tla-choose-points`. Both apply to experimental
  import on every engine and require a `.tla` entry.

### Graph output

```sh
talia check model.tal --json --graph > report.json             # the graph in the report, up to 3,000,000 bytes of JSON
talia check model.tal --json --graph-dir out/ > report.json    # any size: out/states.parquet, out/steps.parquet, out/meta.json
```

- The state numbers in the graph are the same in each run, at each count of workers, only with
  `--deterministic`. Without it they may differ from run to run, so compare two graphs by the values
  of their states, not by the state numbers.
- See [Report format](report-format.md#optional-explored-graph) for the fields.

### Stop at first

`--stop-at-first` ends the native search at the first stopping event:

- With several workers, the winning job can change from run to run. With `--deterministic`, one
  worker, or WebAssembly, it is the same every run.
- The winning job keeps its shortest trace, and all other jobs are `NotChecked` with a
  `not decided` explanation.
- When an `assert` fails in a state that has no step, the deadlock ends the run. Its trace is one
  step shorter than the trace of the assertion, which is `NotChecked`.
- Without this flag native exploration still runs to completion and judges every job.

### TLC parity

`--tlc-parity` makes the native engine decide each job as TLC does:

- By default native goes on after a deadlock and reports deeper failures, but with this flag, a job
  reports `Deadlock` if the deadlock comes first.
- Events on the same level can still differ from TLC.
- Talia numbers states in discovery order, as with `--deterministic`, and the search uses the seen
  set on disk from level 0.
- The promise of `--deterministic` holds here: the same command gives the same output if the clock
  does not stop the run.
- A run that `--max-millis`, `--timeout` or Ctrl-C stops has the note "stopped by time" in
  `clauses` (the output is not repeatable), and `--max-millis` with `--tlc-parity` or
  `--engine parity` gives the `clock_not_repeatable` warning.

### Strict TLA+ text

With `--strict-tla`, TLC evaluates an argument at the call even if the function never reads it. TLC
also evaluates potentially failing entries when it constructs a map or filter, so it reports the
same failures as native and Z3. Without it, the text follows TLC, which evaluates a value only where the model reads it, and
the TLC report has a warning of kind `unread_argument` or `lazy_value` at each value that can fail.

```text
a call with the argument 10 // d, d = 0, whose body does not read that argument
default text:  TLC does not evaluate the argument and reports no error; the TLC report warns unread_argument
--strict-tla:  TLC evaluates the argument at the call and reports the division error, as native and Z3 do
```

### Inductive check

`--inductive NAME` proves one invariant by induction, in two parts: `Init => Inv` (the invariant
holds in each initial state) and typed `Inv /\ Next => Inv'` (each step from a state where the
invariant holds keeps it). A counterexample to induction (CTI) is a state where the invariant holds
and a step that breaks it, and that state need not be reachable from `init`.

```sh
talia check m.tal --engine symbolic --inductive safe   # prove the invariant safe by induction with Z3
```

- A proof reports `inductive: proved`.
- A failed induction step reports a CTI as `not inductive` and states that it is not a reachable
  bug.
- Use `parity-symbolic` to compare induction results. `--length` does not bound the induction check.
- The native engine replays each counterexample before Talia prints it.
- On Apalache, a model with a state of one of these types gets a `ToolError` at the state:
  - `String` or `List`;
  - an `Int` with no range inside a set or as a map key;
  - a map inside a set or a map;
  - a type that contains itself.
- `--engine symbolic` accepts the `Int` and map forms.
- See [Inductive invariants](../learn/symbolic-checking.mdx#inductive-invariants).

### Engine log

`--engine-log FILE` writes one JSON object per line. The first three lines and the last line of a
small run on Linux (`talia check transition-stats.tal --engine-log run.jsonl --engine-log-counters`):

```text
{"command":"check","counters":true,"event":"start","pid":3836535,"schema":"talia-engine-log-v1","t_ms":0.0,"talia":"0.7.0"}
{"error":null,"event":"nofile_limit","hard":524288,"soft_after":524288,"soft_before":524288,"t_ms":0.044}
{"event":"trim_watch","mallinfo2":"available","reason":null,"state":"on","t_ms":0.21,"watch_threshold":134217728}
{"event":"end","events":38,"t_ms":13.346}
```

The times, the process ID and the count of events in `end` can differ between runs of the same
command.

- The first line names the schema, and the last line, `end`, counts the events.
- The native engine writes events such as `initial`, `level`, `memory`, `spill`, `search` and
  `liveness_check`.
- Every engine writes `child_start`, `child_end`, `temp_made`, `temp_removed` and `exit_check` for
  the child processes and temporary folders of the run.
- The ordered search (`--disable-opt seen-disk`) also writes `store_checks`, the number of states
  that it checked when it stored them.
- With `--deterministic` or `--tlc-parity`, the engine also logs how it stopped after a runtime
  error.
  - `run_error` for each run-time error (the level, the worker, the kind, and its place in
    discovery order, or `no place`);
  - `stop_flag` for the worker that stopped the search;
  - `worker_stop` for each worker at a stopped level (its sources fetched and finished, and the
    source it cut short);
  - `stop_level` at the end of that level (the states and check records kept and dropped, the
    transitions, and the cut);
  - `error_place_winner` when the place of a check error moves from the source that claimed the
    state to the smallest source that reaches it.
- The place of an error in an initial state is its index in the order of the initial states (kind
  `initial check`).

## Experimental TLA+ import

To check a `.tla` entry, opt into experimental import with `--experimental tla-import`. Without
that flag, Talia exits with code 2 and reports the following error.

```text
error: Spec.tla is a TLA+ file. TLA+ import is experimental in this release. Run it with: talia check --experimental tla-import Spec.tla
```

With the flag, the first line on stderr is this warning:

```report excerpt
warning: TLA+ import is experimental in this release. A result for an imported spec is not covered by the guarantees of v0.7.0. Compare it with TLC.
```

In `--json` output the same warning appears first in `warnings` with kind
`experimental_tla_import`. It leaves the result and exit code unchanged. Passing the flag with a
`.tal` entry is an error.

## Deterministic mode

Use `--deterministic` to reproduce the same output across runs and worker counts. This option
applies only to the native engine, including the native side of `--engine parity`. It is off by
default because it can lengthen a search.

```sh
talia check model.tal --deterministic --workers 8   # the same output as with --workers 1
```

Talia numbers states in the order a single worker would discover them, first by parent
position and then by transition index. When several transitions reach the same state, the
first determines its parent and the trace follows that path. A completed run keeps the
same verdicts, counts and trace lengths.

With multiple workers, preserving this order requires coordination at each level. Talia
switches to disk files earlier as memory fills, or uses files from level 0 with
`--disable-opt ram-levels`. Models with many small levels can therefore run more slowly.
Deterministic mode rejects `--seen-filter-entries` and the associated `--seen-filter-direct`.

Without `--deterministic`, worker timing can change state numbers, counterexamples and where
`--max-states` stops a search. If the model has several reachable run-time errors, the
result is still `ToolError`, but the reported error can vary across worker counts.

With `--deterministic`, the same error wins across runs and worker counts. The engine
finishes all work before that error in discovery order and counts nothing after it.
This can take as long as one worker would.

Within each level, the first applicable event in discovery order determines where to stop.
It can be a run-time error, a stopping event under `--stop-at-first` or the first state
beyond `--max-states`. The report cuts off state and transition counts at that point and
omits later errors.

- Talia builds and stores the entire initial set before checking it. An initial violation
  under `--stop-at-first` therefore keeps every initial state, just as a single worker
  would without `--deterministic`.
- `--max-states` counts states as Talia stores them, so it can truncate the initial set.
- With either flag or the library state limit, the output follows single-worker order up
  to the first failing step or the first N states in discovery order.

Repeatability applies to the same command, including `--max-states` and `--stop-at-first`.
Changing a `--disable-opt` switch can change state numbers and traces. Timing fields such
as `elapsed_ms` in the budget report can vary even with an identical command.

A run stopped by `--max-millis`, `--timeout` or Ctrl-C is not repeatable. The report adds
"stopped by time" to `clauses`. When you combine `--max-millis` with `--deterministic`,
the first entry in `warnings` is `clock_not_repeatable`, explaining that a time limit
can interrupt the run and change the output.

## Budgets of the engines

In `parity` and `parity-symbolic`, each of the two engines gets half of the run budget, although the engines run one after the other. The split keeps the limit safe if the two engines ever run at the same time. JVM figures below show `heap + direct/native reserve`:

| Physical RAM | Default run budget | One native or Z3 | One TLC or Apalache | `parity` | `parity-symbolic` |
| --- | ---: | ---: | ---: | ---: | ---: |
| 24 GiB | 18,432 MB | 18,432 MB | TLC 13,824 + 4,608 MB; Apalache 9,216 + 9,216 MB | native 9,216 MB; TLC 6,912 + 2,304 MB | Z3 9,216 MB; Apalache 4,608 + 4,608 MB |
| 8 GiB | 6,144 MB | 6,144 MB | TLC 4,608 + 1,536 MB; Apalache 3,072 + 3,072 MB | native 3,072 MB; TLC 2,304 + 768 MB | Z3 3,072 MB; Apalache 1,536 + 1,536 MB |

The minimum budgets are 16 MB for native, 256 MB for TLC, 2,048 MB for
Apalache, and 64 MB for Z3. Because differential modes split equally, their
minimum run budgets are 512 MB for `parity` and 4,096 MB for `parity-symbolic`.
A smaller value exits 2 before model loading with, for example:

```text
memory budget of 4095 MB is too small for --engine parity-symbolic; minimum is 4096 MB
```

Native spill directories, where the native engine writes the data that it moves to disk:

- Name and place: `native-spill-<pid>-<nonce>-<id>` under the Talia cache.
- Disk allowance: by default, the cache filesystem's free space minus the larger of 1 GiB or 10%.
  If the allowance is exhausted, native ends with the error
  "spill disk limit reached at N states (M MB)".
- Exactness: state bytes are append-only and an offset index preserves exact identity, IDs, BFS
  order, counts, and traces.
- Cleanup: Talia removes spill files after success, failure, timeout, Ctrl-C, SIGTERM, a panic and
  the memory stop. A process that is killed (SIGKILL) cannot remove them.
- Each run locks its spill directory. The next run that spills into the same cache removes
  directories left by processes that have exited and logs their names and sizes in `spill_swept`. A folder without a lock (made by an older
  version of Talia) is removed only when no process has the process ID in its name.

Talia knows no memory option for the built-in Z3 of Apalache 0.62.3, so it sets no solver-specific
bound.

- It sets `JVM_ARGS` (`-Xmx` and `-XX:MaxDirectMemorySize`) itself and, on Linux, starts the
  launcher in a transient systemd user scope (`systemd-run --user --scope -p MemoryMax=<share>M -p
  MemorySwapMax=0`), so the Java process and its in-process Z3 share one cgroup v2 `memory.max`.
- The cgroup counts memory actually used, not the much larger address space the JVM reserves.
- Before the first launch Talia checks once that such a scope really receives the limit. This needs
  a systemd user manager with the memory controller delegated, as on a default Ubuntu login, and no
  root.
- When the Apalache process is killed at that limit, or its Java heap is exhausted, the job reports
  an inconclusive `Timeout` with `Apalache exceeded its memory limit of N MB`.

Where no such limit is available (macOS, Windows (not part of this beta), or Linux without cgroup v2, a
systemd user manager or `systemd-run`), Apalache runs with no OS limit. `-Xmx`
and direct memory are bounded, but nothing enforces its built-in Z3 reserve.
`talia check` prints one line on stderr after the report:

```text
note: Apalache's built-in Z3 memory is not enforced (<reason>); only its Java heap and direct memory are bounded
```

The budget is per `talia` process. Several `talia` processes started at the
same time (two checks, or parallel test threads) each receive their own budget,
and nothing bounds their sum.

## Timeouts by engine

Use `--timeout` to limit one native search, one TLC or Apalache checker process, or one symbolic
job. The value must be positive and defaults to 60 seconds. To limit the entire call, set
`--max-millis`. If you set both, each search uses the earlier deadline.

```sh
talia check model.tal --timeout 300                    # each native search may take 5 minutes
talia check model.tal --timeout 300 --max-millis 600000   # but the whole call stops at 10 minutes
```

**Native explicit exploration: the timeout is per search, not per run.**

- Each scenario's search starts its own clock and gets its own deadline, its start plus the timeout.
  A model with N scenarios can run up to about N times the timeout.
- Native explicit exploration checks the deadline within worker expansion and the liveness phases.
- A safety violation or reach witness found before expiry keeps its verdict and trace, and only
  undecided jobs become `Timeout`.
- The run ends soon after the deadline, because after a stop the native engine writes no more
  liveness facts.
- A deadline that passes after the last level of a search, before the liveness facts of that search
  are complete, gives `Timeout` for each temporal property and each refinement with fairness (the
  job `X.fairness`) of that search with no result found before the deadline. The search was
  complete, so each other job of that search keeps its result: a safety job with no violation is
  `Holds`. The error of each `Timeout` job says that the search was complete and asks for a run with
  a longer timeout.
- On the default native path, the run then exits 1. Under `--tlc-parity` and on TLC, a run exits 0
  only when each liveness job was decided before the timeout.

**TLC and Apalache** apply the timeout to the checker process. With `--engine apalache` it also
limits the time that Talia takes to write the TLA+ text, and a write that passes it gives `Timeout`
for the selected jobs.

**The symbolic engine** applies it to each job. The timeout starts when the job begins and covers
both building and running its Z3 queries. The minimum is 1 second. If the deadline passes, Talia
reports `Timeout` with "Z3 timeout after N seconds" but preserves the verdict and trace of any
counterexample it already found. The next job gets its own deadline. `--max-millis` is the deadline of
the whole run.

With `--deterministic` or `--tlc-parity`, a run that this timeout stops has the note "stopped by
time" in `clauses` (the output is not repeatable). `--timeout` alone gives no warning at the start,
because it is always on.

## Memory limit

`--memory-limit MB` sets the budget for the entire `talia check` run. A single engine gets the full
amount, while `parity` and `parity-symbolic` split it equally between the two engines. For the concept, see
[Memory budget and disk spill](../learn/native-exploration.mdx#memory-budget-and-disk-spill). For
the measured unused memory and the measured times of `--graph` runs, see
[Known limits](known-limits.md#native-engine-memory-and-disk).

<!-- figure:MemoryThresholdsFigure -->

For example, with `--memory-limit 1000` on the native engine:

```sh
talia check model.tal --memory-limit 1000
# 750 MB (0.75 x 1000) is the default threshold for moving data to disk
# above 1,000 MB: the watch asks the native engine to stop and report
# above 1,250 MB (1000 + the larger of 1000 / 4 and 64): the hard stop can end the run
```

**What stops the run.** A watch thread reads the current resident memory of the `talia`
process. On Linux it reads `/proc/self/statm`. On macOS it uses `task_info` (`resident_size`).
Windows (outside this beta) has no watch.

- **Stop.** When a reading exceeds the limit, the watch asks the native engine to stop.
  The engine ends as on Ctrl-C and reports `memory limit` (`ToolError`, exit 1).
  During a symbolic job, Talia interrupts Z3 and reports `Z3 exceeded its memory limit of ...`
  (`Timeout`), and then tries the next job. With the built-in Z3, only the hard stop acts outside a symbolic job.
- **Hard stop.**
  - Until Talia starts printing the report, the watch can end the whole run if a reading exceeds
    the limit plus the larger of 25% of the limit and 64 MB. It can also end a native run if a
    reading exceeds the limit more than 60 seconds after the first stop request.
    With built-in Z3, it applies after 60 continuous seconds over the limit. It can interrupt any
    phase, including setup, the gaps between symbolic jobs and the work of preparing a Z3 query or
    reading its answer. `talia` then prints an error and a short report that gives each job as stopped, and
    exits with code 1.
  - Cleanup: before the exit it stops its child processes, removes its temporary folders and closes
    the engine log. This takes about one second at most.
- A limit near the start size of the process (about 20 MB) stops the run at once.
- If the watch thread cannot start, `talia check` stops before any job with "cannot start the memory watch (REASON), so the memory limit cannot be applied" and exit status 2. This holds for `--memory-limit` and for the default budget: no run goes on without the stop.

**Why the numbers in a stop message can match.** The native engine compares bytes.
In `--memory-limit` and the stop message, 1 MB means 1 MiB (1,048,576 bytes).
The message drops the fraction. With `--memory-limit 1000`, a reading of 1,000.25 MiB
can therefore give `resident memory 1000 MB is over the limit of 1000 MB`.
If the message lists memory use by part, it rounds each part to the nearest MiB.
The parts may not add up to the displayed total.

**A run can pass the limit before it stops.** The watch waits 10 ms between checks.
That interval does not bound the time to stop. Memory can grow between checks and while
workers stop. One allocation can cross even the hard stop between checks. The gap between
the two stops gives no extra budget. The same check can finish on one system and reach
its limit on another.

**What moves to disk.** The eviction threshold (`--eviction-threshold`) defaults to 3/4 of the
limit. The native engine can move the following data to disk:

- the spill of the level and the frontier;
- the hand-off inside a RAM level;
- the spill of the state table;
- the move of the seen set (three rules start it, below), and with it the parent links.

Liveness checks and runs with `--graph` or `--graph-dir` move the same data. Liveness checks write
edges to files from the start. With `--graph-dir`, the graph being written stays in memory
([known limits](known-limits.md#disk-spill-and-liveness-memory)).

The engine estimates how much memory it needs to merge the workers' states. It can request
a move before the merge to leave room for that work. The seen set moves at a join when one
of three rules holds. See [How the engine decides (advanced)](#how-the-engine-decides-advanced).

TLC and Apalache run in separate processes. Each divides its share of memory
between the Java heap and memory outside the heap.

| Engine | Java heap | Reserve |
| --- | --- | --- |
| TLC | 75% | 25% for direct and native memory |
| Apalache | 50% | 50% for native memory and the solver |

On Linux, a cgroup caps the whole Apalache process, including its built-in Z3,
at its full share via `memory.max`.

Talia runs its own symbolic checks in process. With `parity-symbolic`, the memory
monitor applies half the budget to each Z3 job while Apalache gets the other half.
Trace replay can continue past the ordinary limit, but the hard stop still applies.

**With no flag.** The budget is 3/4 of RAM. On Linux, if the cgroup v2 `memory.max` of the process is lower, that value is the RAM. The native engine moves data to disk at the eviction threshold of RAM (0.75 by default, so at that budget) and stops at 90% of RAM. `parity` and `parity-symbolic` give each engine half of the budget (37.5% of RAM) and keep the stop at 90% of RAM.

A run with the default budget prints one line on stderr when it starts. The line gives the limits of each engine in the run, for example one of these two:

```text
memory: no --memory-limit given; disk use of the native search starts at 34.4 GiB (75% of RAM), stop at 41.3 GiB
memory: no --memory-limit given; TLC gets 34.4 GiB (75% of RAM): Java heap 25.8 GiB, direct memory 8.6 GiB
```

The `--json` report has the field `memory_default` with the same numbers (see [report format](report-format.md)). The line and the field are absent when `--memory-limit` is given.

### How the engine decides (advanced)

To estimate the cost of a merge, the engine multiplies the number of states held
by workers by the measured cost per merged state. Before the first merge in exact
mode, it uses 170 B per state.

The engine requests a join when resident memory plus the estimated merge cost
exceeds the eviction threshold. It uses half the space above that threshold to
estimate how many states a chunk can hold. The total space above it is
`(1 - threshold) x limit`.

With fingerprint keys and `--graph` or `--graph-dir`, moving the seen set also
requires a state ID table at 24 B per state. The engine requests a join if
resident memory, the merge and this table together would exceed the limit.
Use `--disable-opt entry-id-charge` to disable this additional check.

At a join, any of three conditions can move the seen set to disk. The estimate and spare rules use
the full memory limit, while the resident rule uses the eviction threshold (3/4 by default).

1. The estimate rule: the seen table is at least 1 MiB (a flat table also at 70% load), and the
   estimate of the memory that the search holds, plus the size of the old table in exact mode or
   the next growth of the flat table in fingerprint mode, passes the limit.
2. On Linux and macOS the spare rule applies when the seen table is at least `limit / 16`
   (at least 1 MiB) and the current resident memory plus 125% of the last chunk's growth would
   exceed the limit. Use `--disable-opt spare-move` to turn off this rule.
3. On Linux and macOS the resident rule applies when resident memory exceeds the eviction
   threshold. The seen table must be at least `limit / 16` (at least 1 MiB) and large enough to
   cover the excess above that threshold.

## Recent-state table

After the seen set moves to disk, `--recent-states N` controls how many entries accumulate before
each sweep. Lowering `N` increases write frequency and can save memory in exact mode without
changing results. This advanced setting applies only to native searches, including the native part
of `--engine parity`.

- When sweeps happen: at batch joins, so a batch can exceed the threshold.
- Exact mode: in `--exact` mode the default threshold in bytes is the smaller of the old table's
  size and a sixteenth of `--memory-limit`. `--disable-opt recent-budget` keeps the old table's
  size. This option overrides either default.
- Fingerprint mode: in `--fingerprint` mode `N` is clamped to 72% of the table's slots. A smaller
  threshold in fingerprint mode causes more sweeps but does not free the table's allocation.

## Seen filter on disk

`--seen-filter-entries N` lets a fingerprint search skip the fingerprint files on disk that cannot
hold a state. The filter answers No or Maybe for a state: a definite No rules out those files, but a
Maybe still needs confirmation. The advanced filter is off by default. Set `N` to a positive number
to cover up to `N` entries in the listed fingerprint files on disk.
This limits the filter capacity without limiting the number of states the search can explore.

The filter works with native fingerprint search, including the native side of `--engine parity`.
The following restrictions apply.

- `--exact`, `--simulate`, `--deterministic` and `--tlc-parity` reject this flag.
- Before searching, Talia also rejects `--seen-filter-entries` for runs that retain graph edges.
  These include temporal checks, `--graph` and checks under a view Talia cannot prove safe. Those edges need the state IDs stored on disk, but the filter reads only fingerprints.
- A run whose jobs need full states for another reason keeps them and ignores the filter. Its
  report says why.

## Direct I/O

Use `--direct-io` to bypass the page cache when the search reads or writes files on disk. On
`cf1s-folklore` with 8 workers, the page cache was 5% faster than direct I/O. The run spent 0.3 s
waiting for I/O with the page cache and 2.7 s with direct I/O.

Native searches, including those under `--engine parity`, use the page cache by default. On Linux,
`--direct-io` uses `O_DIRECT` for level files, join columns and fingerprint rows. A writer thread
writes engine-sized blocks while a reader stays one block ahead. This advanced option affects speed
and I/O but preserves verdicts and counts.

- The engine never turns it on by itself. `--disable-opt direct-io` with `--direct-io` turns it
  off, because the switch wins, and the run is not an error.
- The `optimize` field, the stderr line and the engine event `optimize_choice` report the choice.
  The stderr line of a plain run is
  `optimize: direct I/O = off (decided by default: the files go through the page cache unless --direct-io is given)`,
  and with `--direct-io` it is `optimize: direct I/O = on (decided by user: --direct-io)`.
- On a system other than Linux the flag has no effect, and the report says so.

## Eviction threshold

Set `--eviction-threshold RATIO` to control when the native engine starts moving data to disk.

```sh
talia check model.tal --memory-limit 1000 --eviction-threshold 0.5   # set the threshold to 500 MB
```

- This advanced setting controls when levels and the frontier spill, when a worker hands off work
  within an in-memory level and when resident memory triggers a move of the seen set to disk.
- The ratio defaults to 0.75. Talia rejects values outside 0.10 to 0.95.
- The engine can request a move when the latest resident memory reading plus the estimated
  cost of merging the workers' states exceeds the threshold. The estimate can be too low.
  The merge can still take the run over its memory limit.
- A lower ratio can start the move earlier and leave more room for work in progress.
- Talia sizes a chunk of work in memory so its merge should use half the room above the ratio,
  `(1 - RATIO) x limit`.
- Changing the eviction threshold affects speed, memory use and disk usage while leaving both the
  normal and hard stop limits unchanged. When both runs finish, the verdicts and the counts
  of states and transitions are the same. One run can reach a limit before it finishes.
- With no `--memory-limit`, the threshold is RATIO of RAM (of the cgroup limit when that is
  lower), so the default 0.75 starts it at 75% of RAM. A parity run uses half of RAM for the native
  engine.
- Only the native search uses this option. With another engine it changes nothing.

## Optimization names

Pass one of the names below to `--disable-opt` to turn off an optimization without changing the
verdict. The tables group the names by the part of the engine they affect.

Most `tla-` names change the TLA+ that Talia emits for TLC. Two of them, `tla-community-table`
and `tla-choose-points`, control experimental import of a `.tla` entry and also work with
`talia import`. Names without that prefix control native exploration.

```sh
talia check model.tal --disable-opt edge-ids-at-once   # the sorted edge route: less memory, more time
```

For example, the command above trades time for memory by sorting edges before resolving their
targets.

### Native speed

| Name | What it turns off |
| --- | --- |
| `action-buffers` | Turns off buffer reuse, which lets each worker reuse action traversal data and argument buffers. |
| `batch-publication` | Turns off batch publication, which publishes each arrival-order expansion batch before the next batch is expanded. |
| `candidate-dedupe` | Keep duplicate candidates even while the original candidate is pending. Results stay the same. |
| `case-slots` | Turns off case slots, which resolve the field positions of a case pattern once, during compilation. |
| `check-skip` | Turns off the check skip, which skips invariant parts that a step cannot change. |
| `classification-cache` | Turns off the classification cache, which caches constraint and view results for each encoded state. |
| `constructor-cache` | Turns off the constructor cache, which reuses constructor names and string literals without locks. |
| `decode-arrays` | Turns off ordered decoding, which decodes a collection in its stored order, without sorting it again. |
| `derived-pair` | Turns off the derived pair, which keeps the derived values of the last two states on each worker, not one. |
| `dynamic-expansion` | Turns off dynamic expansion, which shares small chunks of expansion work among the workers. |
| `frontier-order` | Turns off frontier ordering, which, at two or more workers, orders the next frontier by state ID at the end of each level. |
| `frontier-values` | Turns off frontier values, which keeps the values of new frontier states and expands from them without decoding. |
| `guard-cache` | Turns off the guard cache, which reuses a costly guard's result when the values it reads repeat. |
| `guard-lease` | Turns off the guard lease, which shares one evaluation cache lease across the guards of an action. |
| `incremental-state-encoding` | Turns off incremental state encoding, which lets workers cache field digests and defer encoding eligible successors until admission. It is on by default for eligible flat native fingerprint searches. Use `--disable-opt incremental-state-encoding` to restore eager encoding and the byte fingerprint. Exact and ordered searches do not use this optimization. |
| `intern-front` | Turns off the intern front, which keeps a table of recent value slices on each thread, ahead of the shared table. |
| `invariant-memo` | Turns off the invariant memo, which remembers invariant parts that passed, by the values they read. |
| `memo` | Turns off the memo, which caches the results of definition calls. |
| `operand-fusion` | Turns off operand fusion, which reads slot, state-variable and literal operands inside their parent evaluator node. |
| `parallel-init` | Turns off parallel init, which prepares and checks large sets of initial states on all workers. |
| `read-owned` | Turns off owned reads, which keep the selected value directly when resolving a projection. |
| `singleton-union` | Turns off the singleton union, which inserts a single union element without a temporary set. |
| `symmetry-prune` | Turns off symmetry pruning, which encodes only the renamings that can give the least symmetry key. The key is the same. |
| `tuple-membership` | Turns off tuple membership, which searches tuple membership without interning a temporary tuple. |
| `visited-entry` | Turns off the visited entry, which uses one hash-table lookup when a visited fingerprint is new. |
| `wide-field-cache` | Disable the parts encoder's wide-field cache, which holds fields of any size within 512 KiB per worker. Without the cache, the encoder processes fields over 2,048 bytes again for every successor, including growing lists and maps. Only speed and memory use change. See [details](#native-speed-switches-in-detail). |
| `worker-pool` | Turns off the worker pool, which keeps one set of worker threads across the levels of the search. |
| `worker-timers` | Disable worker timers to omit `worker_*` phase timings from each `level` event in `--engine-log`. The timers cost about 2% of wall time with logging enabled and nothing otherwise. Only speed changes. See [details](#native-speed-switches-in-detail). |
| `write-cache` | Turns off the write cache, which reuses a write's result when the values it reads repeat. |

### Native speed switches in detail

`wide-field-cache`:

- The field cache of the parts encoder (the fingerprint of a state is built field by field) is
  bounded by the total bytes that it holds, 512 KiB for each worker, and a field of any size may
  enter. When a new field does not fit, a clock hand evicts held fields until it does.
- The reserve against `--memory-limit` is that budget (0.53 MB for each worker).
- Off: the old cache, which holds a field only up to 2,048 bytes (and never more than 256 fields of
  that size, 0.53 MB). With the old cache, a model whose state has a growing list or map (a
  history) loses the cache for that field once it passes 2,048 bytes, and encodes it again for
  every successor.
- The switch changes speed and memory only.

`worker-timers`:

- With `--engine-log`, the `level` event splits `workers x expand_ms` into the phases of the
  workers (successors, claims, publication, checks, the park at the join, the CPU time and the time
  off the CPU). For this, each worker reads a clock about 5 times for each transition.
- Off: no worker reads a clock and the event has none of the `worker_*` fields.
- Measurement: the timers cost about 2% of the wall time on `mc_304` with 28 workers when the log is
  on (the first version, with `Instant::now`), and nothing when the log is off.
- The switch changes speed only.

### Memory and allocator

| Name | What it turns off |
| --- | --- |
| `arena-cap` | Turns off the cap on the number of glibc malloc arenas under `--memory-limit` (Linux glibc). Tradeoff: off, the default arenas are faster and can hold more free memory, which counts against a small limit. See [details](#memory-and-allocator-switches-in-detail). |
| `arena-per-worker` | Turns off one arena for each worker under `--memory-limit` (Linux glibc). Tradeoff: off, fewer arenas, so the workers can wait for one lock. It changes only the number of arenas. See [details](#memory-and-allocator-switches-in-detail). |
| `dense-seen` | Turns off dense seen tables, which grow the flat seen tables of fingerprint mode by an eighth up to 7/8 full. Dense tables waste less space but copy entries more often. With this optimization disabled, tables double in size and fill to 3/4 capacity. |
| `entry-id-charge` | Ignore the ID table when deciding when to move data to disk for `--graph` or `--graph-dir`. The table needs 24 bytes per state. If it doesn't fit during the move, the run can hit the hard stop. Only memory use and speed change. See [details](#memory-and-allocator-switches-in-detail). |
| `join-trim` | Turns off the join trim, which gives the allocator's free pages back to the system after a spill (Linux glibc). Tradeoff: off, the allocator keeps its free pages. See [details](#memory-and-allocator-switches-in-detail). |
| `malloc-thresholds` | Turns off the glibc trim and mmap thresholds that Talia sets under `--memory-limit` (Linux glibc). Tradeoff: off, the glibc defaults. It changes only the thresholds. See [details](#memory-and-allocator-switches-in-detail). |
| `ram-budget-gate` | Apply the state budget to chunk sizes from the first merge, even when the run has enough memory for full chunks. Only speed and memory use change. See [details](#memory-and-allocator-switches-in-detail). |
| `recent-budget` | Turns off the recent budget, which caps the exact recent-state table after the seen set moves to disk. The cap can save memory at the cost of more reads and writes to the seen file. Disabling it preserves the old table's size. See [details](#memory-and-allocator-switches-in-detail). |
| `recent-cache` | Turns off the recent cache, which keeps recently seen run members in the recent table. Off: the table does not keep them. Results stay the same. |
| `row-slabs` | Turns off row slabs, which keep stored state rows over 15 bytes in 256 KiB blocks of each worker, given back to the system when no row in them is live. |
| `spare-move` | Disable the rule that reserves room for chunk growth before moving the seen set to disk. Rapid growth can then exhaust memory between joins. Only memory use and speed change. See [details](#memory-and-allocator-switches-in-detail). |
| `sweep-ceiling` | Turns off the sweep ceiling of a run with no `--memory-limit`. Tradeoff: off, such a run can stop with "the seen sweep temporary reservation ... is over the limit". See [details](#memory-and-allocator-switches-in-detail). |
| `trim-watch` | On Linux with glibc, disable the memory monitor's calls to return free allocator pages to the system. Trimming then happens only at joins. The monitor's trim operation never stops a run. See [details](#memory-and-allocator-switches-in-detail). |

### Memory and allocator switches in detail

`arena-cap`:

- With `--memory-limit` under 512 MiB, it caps the glibc malloc arenas at the limit divided by
  256 MiB, at least 1 and at most the workers plus 1 (Linux glibc).
- The cap is never fewer than one arena for each worker and 4 more for the other threads that
  allocate (`arena-per-worker`).
- The `malloc-thresholds` setting fixes the trim threshold at 1 MiB so glibc can return free space
  at the top of each arena to the system during `free`. By default glibc can raise the threshold to
  64 MiB.
- Why: many arenas can each keep tens of MiB of free memory resident, and that memory counts
  against a small limit.
- Off: the default arenas, which are faster and can hold more free memory.

`arena-per-worker`:

- With `--memory-limit`, it uses at least one glibc malloc arena for each worker and 4 more (Linux
  glibc), also under 512 MiB.
- Off: from 512 MiB half of the workers plus one, at least 2, and under 512 MiB the limit divided
  by 256 MiB, at least 1.
- This switch changes only the number of arenas. `malloc-thresholds` and `arena-cap` are separate
  switches.
- One arena at 350 MiB made the 8 workers and the short-lived threads wait for one lock
  (cf1s-folklore, liveness, 8 workers: 36.9 s of system CPU and 12.5M voluntary context switches
  against 5.8 s and 0.69M with 8 arenas). Peak resident memory was 250 MiB with one arena and 285
  MiB with eight.

`entry-id-charge`:

- A run that keeps edges with fingerprint keys (`--graph`, `--graph-dir`) builds, when its seen set
  moves to disk, a table of the ID of each stored state, 24 bytes for each state.
- The move rules count this table against the memory limit, so the move starts while the table
  fits.
- Off: the rules do not count it, and a run whose table does not fit can end at the hard stop
  during the move.
- The switch changes memory and speed only. Results are the same.
- Measured with `--graph` on `tests/fixtures/level_disk/grid_wide.tal` (2,251,501 states): at 160
  and 190 MB both settings moved the seen set within 0.02 million states of each other and
  finished. At 240, 300 and 400 MB neither moved. These are diagnostic numbers.

`join-trim`:

- After a spill on Linux with glibc, `join-trim` can return unused allocator pages to the system at
  a chunk join or during a phase-B batch of the disk search. The threshold is the larger of 64 MiB
  and 1/16 of the memory limit. Resident memory must exceed the estimate by that amount and have
  grown by at least that much since the last trim.

`malloc-thresholds`:

- With `--memory-limit`, it sets the glibc trim threshold (limit / 64 MiB, 1 to 8 MiB, under
  512 MiB; 1 MiB from 512 MiB) and, under 512 MiB, the mmap threshold (256 KiB) (Linux glibc).
- Off: the glibc defaults.
- This switch changes only the thresholds. `arena-per-worker` and `arena-cap` are separate
  switches.

`ram-budget-gate`:

- The gate cuts a chunk of work in memory by its state budget only when resident memory plus the
  room above the eviction threshold, `(1 - threshold) x limit`, is over the eviction point.
- So by default a run far under its memory limit keeps chunks of full size, and
  `--eviction-threshold` does not change its speed.
- With this switch the state budget is always on, from the first merge.
- The switch changes speed and memory only. Results are the same.

`recent-budget`:

- After the seen set moves to disk, it caps the exact recent-state table at the smaller of its old
  size and a sixteenth of the memory limit.
- Off: keep the old table's size.
- `--recent-states` overrides either setting. Fingerprint mode is unchanged.

`spare-move`:

- The spare rule moves the seen set to disk when resident memory plus the growth that a chunk added
  between the last two joins (with a margin of a quarter) would pass the memory limit before the
  next join.
- Off: only the estimate rule and the resident rule (`--eviction-threshold`) start the move, and a
  run whose chunks grow by more than the room that is left can stop at the memory limit between two
  joins. See [How the engine decides (advanced)](#how-the-engine-decides-advanced).
- The switch changes memory and speed only. Results are the same.

`sweep-ceiling`:

- A run with no `--memory-limit` tests the temporary reservation of a seen sweep against its stop
  (90% of RAM), not against the budget (3/4 of RAM, or half of that under `--engine parity`).
- The move starts before the budget, so most runs are not affected.
- The budget refuses a sweep when the estimate has passed it between two joins, or in exact mode
  when the reservation, about the size of the recent set, does not fit under it.
- Off: the test is against the budget, and the run then stops with "the seen sweep temporary
  reservation ... is over the limit".
- A run with `--memory-limit` is not affected.

`trim-watch`:

- The memory watch trims the allocator's free pages when glibc free memory is over a threshold, at
  most once in 200 ms (Linux glibc).
- The threshold is `min(limit / 10, 256 MiB) / 2`, with the memory limit, or the default budget when
  there is no `--memory-limit` (30 MiB at a limit of 600 MiB).
- It is a trim threshold only: it never stops a run.
- The engine log event `trim_summary` gives it as `watch_threshold` (0 with this switch).
- Free memory that builds inside one chunk of the worker search, between two joins, is returned
  there. Off: only the trims at the joins.

### Disk spill

| Name | What it turns off |
| --- | --- |
| `direct-io` | This switch overrides `--direct-io` and restores the default page cache behavior. Only speed changes. |
| `level-block-compression` | Turns off block compression, which compresses each native level-file block independently with zstd level 1. Small or incompressible blocks stay uncompressed if compression does not make them smaller. Before decompression, the reader checks the checksum of the header and the stored compressed bytes. With `--disable-opt level-block-compression`, the writer stores every block uncompressed. WebAssembly builds do not use this codec. |
| `level-disk` | Turns off level files, which, after a spill, keep the waiting states of the worker search in level files on disk. |
| `nofile-budget` | Let the disk confirmation pass run one thread per worker regardless of the soft open-file limit. Each thread needs one descriptor per run in its partition. At a limit of 256, the macOS default, this can cause "Too many open files". Normally the engine reduces concurrency and logs `confirm_threads_capped`. The switch affects speed but preserves results. |
| `ordered-frontier-disk` | Turns off the ordered frontier on disk, which, after a spill, reads the waiting states of the ordered search back from the state file. |
| `seen-disk` | Use ordered search instead of the worker search that moves the seen set to disk after a spill near the memory limit. See [Seen set on disk in detail](#seen-set-on-disk-in-detail). |
| `seen-filter-direct` | Turns off direct admission even when `--seen-filter-direct` was supplied. Keeps ordered admission without disabling the filter itself. |
| `spill-io` | Turns off spill buffering, which buffers spill writes and compares disk keys with parallel reads. |

### Liveness

| Name | What it turns off |
| --- | --- |
| `edge-ids-at-once` | Turns off edge IDs at once, which give each edge of a liveness or fairness run the ID of its target from the seen table in memory. Off: the sorted route, which uses less resident memory and more time. See [Edge IDs at once in detail](#edge-ids-at-once-in-detail). |
| `edge-log-cache` | Turns off the edge log cache. By default the cycle search of the liveness check keeps a bounded set of parsed blocks (the smaller of 64 MiB and 1/16 of `--memory-limit`, counted in the memory of the liveness files) and does not read, check and parse a block again at each lookup. With this switch it keeps the last block of the edge log only. The switch changes speed and memory only. Results are the same. |
| `liveness-poll` | Turns off the deadline poll, which polls a deadline flag instead of the clock during liveness checking. |
| `liveness-product` | Turns off product precomputation, which precomputes literal matches for large plain liveness automata. |
| `liveness-reserve` | Turns off the reserve limit, which limits product reservations and allocates the members of a component once. |
| `liveness-search` | Turns off the one-search check, which decides the liveness components in one search, with nested searches for the refinements. |
| `parallel-publish` | Turns off parallel publication, which stages liveness edges and decoded predecessors for ordered publication. |
| `tableau-memo` | Turns off the tableau memo, which expands each tableau `next` set once, merges equal tableau nodes and drops covered ones. |
| `tableau-merge` | Turns off the tableau merge, which merges compatible eventually-always clauses before the tableau is built. |

### Deterministic numbering

| Name | What it turns off |
| --- | --- |
| `deterministic-at-once` | Turns off numbering at the join, which gives each new state of a `--deterministic` or `--tlc-parity` run its ID in memory when a worker claims it. Off: the sorted protocol, which uses less memory and more time. See [Deterministic at once in detail](#deterministic-at-once-in-detail). |
| `ram-levels` | Turns off numbering in memory. With `--deterministic` or `--tlc-parity`, the switch numbers the states in discovery order with level files and a confirm pass from level 0, instead of in memory until the memory budget asks for files. The switch changes speed and memory only. The numbers and the verdict are the same. |

### TLA+ export

These names change the TLA+ text that Talia writes for TLC. See also
[Known optimizations in generated output](optimizations.md).

| Name | What it turns off |
| --- | --- |
| `tla-constant-hoist` | Turns off constant hoisting, which writes a closed expression as one definition, which TLC evaluates once. |
| `tla-inline-args` | Turns off argument inlining, which inlines a call that has state arguments. TLA+ text only (`--engine tlc` or `parity`). Off: the call stays a call. |
| `tla-let-share` | Turns off `LET` sharing, which gives a value repeated under a quantifier one `LET` in the quantifier's body, and moves a value that does not read the quantifier's variable into a `LET` above it. |
| `tla-membership` | Turns off membership tests, which write a type check as one `\in` of a set, not as a predicate. |
| `tla-range-proof` | Turns off the range proof, which removes the range check of a built value or a write when a proof shows that the check cannot fail. |
| `tla-simplify` | Turns off the `simplify` rules. Each rule removes an evaluation from the TLA+ text. |

### Import

These names work only with a `.tla` entry, on every engine, and with `talia import`.

| Name | What it turns off |
| --- | --- |
| `tla-choose-points` | Experimental import. Turns off choose points: for a `.tla` entry, keep a constant map of the keys at which a function defined by `CHOOSE` has a witness, computed once. |
| `tla-community-table` | Experimental import. Turns off the community table: for a `.tla` entry, import `FiniteSetsExt` `Max` and `Min` as native Talia forms. |

### Seen set on disk in detail

`seen-disk` lets the worker search move its seen set to disk, after a spill, near the memory limit.
With `--disable-opt seen-disk`, the run takes the ordered search:

- The ordered search checks each new state as it stores it, publishes states in discovery order and
  uses the stopping point defined by [deterministic mode](#deterministic-mode). This preserves the
  default results even if the search stops early or encounters a runtime error.

Four answers differ from those of the earlier ordered search, which checked a state when it
expanded it:

| Case | Answer now | Earlier ordered search |
| --- | --- | --- |
| A violation stored before a time stop | `Counterexample` | `Timeout` |
| A violation stored before a failed read of the state file | `Counterexample` | `ToolError` |
| A run-time error in a later state, after a counterexample was found | `Counterexample` (the error no longer removes it) | `ToolError` |
| With `--max-states`, a limit before a run-time error | `NotChecked`, "budget exhausted" (the run ends at the limit) | `ToolError` |

### Edge IDs at once in detail

`edge-ids-at-once` makes a liveness or fairness run faster by giving each edge its target's ID at
once, at the cost of more resident memory.

- On (the default): a run that checks liveness or fairness gives each edge the ID of its target at
  once, from the table of seen states in memory, and writes the edge one time.
- Off: the edges go through the spool and a sorted resolve at the end of each level, and the state
  tables are in files. This uses less resident memory and more time.
- `--disable-opt ram-levels` and a view witness search use the sorted resolve in either case
  ([route table](#edge-target-routes)).
- `--deterministic` with `--stop-at-first`, and `--deterministic` or `--tlc-parity` with
  `--max-states`, keep the route of this optimization (the report says `edge targets = at once`,
  decided by `default`), and their output is the output of one worker.
- The report says which route a run took (`optimize`, `edge targets`).
- The switch affects speed and memory use while preserving verdicts and counts.
- The liveness check after the search is not faster by default. The measurements are in
  [Known limits](known-limits.md#optimization-routes-and-measured-tradeoffs).

### Deterministic at once in detail

`deterministic-at-once` makes a `--deterministic` or `--tlc-parity` run faster by numbering each
level in memory at its join, at the cost of more resident memory.

What it does:

- On (the default): `--deterministic` and `--tlc-parity` in exact mode, and with liveness or
  fairness, give each new state its ID when a worker claims it, and number each level in discovery
  order at its join: the order in which one thread finds the states, by (parent position,
  transition index), on all workers and in memory.
- Off: the sorted protocol (one numbering thread for a level of up to 512 positions, then a confirm
  pass on files).
- The state numbers, the traces and the whole report are the same on both sides at every worker
  count. A test checks this on a wide model (198,600 states) 20 times at 8 workers. The switch
  changes speed and memory only.
- A run with `--stop-at-first`, `--max-states` or `--max-millis` takes this numbering too (the
  report says `at join`). A run with `--disable-opt deterministic-at-once` uses the sorted protocol.
- To see which numbering method ran, look under `optimize` for `deterministic numbering` in a search
  without edges, or `edge targets` in a search with edges.

With `--fingerprint`: a fingerprint run takes the new numbering too. The flat table keeps an ID for
each state, a `u32` array of 4 bytes for each slot, only for a run under `--deterministic` or
`--tlc-parity` (a fingerprint run without them has no array).

The cost is memory (the tradeoff of the switch): the state tables stay in memory, as on the route
of `edge-ids-at-once`. At the end of the search `--deterministic` on the new route keeps 48% more resident memory than the sorted protocol, 406 against 274 B for each state on `cf1s-folklore` (8 workers).
The measurements (speed, resident memory, the memory ledger and the ID array of a fingerprint run)
are in [Known limits](known-limits.md#optimization-routes-and-measured-tradeoffs).

## Edge target routes

When a search keeps edges, it needs the state ID at the end of each edge. The `at once` route
looks up the ID as the search discovers states. The `sorted` route resolves targets after
sorting the edges. Both give the same verdicts and counts, but `at once` generally takes less
time and uses more memory.

Look for `edge targets` in the `optimize` report to see which route the engine chose and why
(see `--optimize`).

| Run | Route | `decided_by` | Why |
|---|---|---|---|
| Checks liveness or fairness, or `--graph` (also with symmetry, refinement, constraints, a view that is proved safe) | `at once` | `default` | The seen table in memory gives the ID of a target when the state is claimed. The engine writes the edge one time. The state tables move to disk at the eviction threshold on this route too. When the seen set moves to disk, the sorted resolve takes over for the rest of the run. |
| The same, with `--disable-opt edge-ids-at-once` | `sorted` | `user` | The edges go through the spool and the sorted resolve at the end of each level. This uses less resident memory and more time. |
| `--disable-opt ram-levels` | `sorted` | `user` | The user asked for the protocol with files from level 0. |
| `--deterministic` or `--tlc-parity`, with liveness or fairness, in exact mode | `at once` | `default` | The engine renumbers each level in discovery order at its join (the order of one thread). The report is the same as that of the sorted protocol. |
| The same, with `--disable-opt deterministic-at-once` | `sorted` | `user` | The sorted protocol numbers the levels. |
| `--deterministic` with `--stop-at-first`, or `--deterministic` or `--tlc-parity` with a budget | `at once` | `default` | The stop or budget leaves the route unchanged. States and counts match a single worker's output up to the stopping point. With `--max-states`, the engine keeps the first states in discovery order. Runs stopped by `--max-millis` can differ. |
| A view that is not proved safe (its witness search) | `sorted` | `model text` | The witness is the first difference in (source, transition) order across a level, and the lists of the workers have no such order without a sort. |

- When more than one case applies, the switch is named first, then `--disable-opt ram-levels`,
  `--disable-opt deterministic-at-once`, and the view.
- A `--graph` run in fingerprint mode keeps the ID of each state in the flat table (4 bytes for
  each slot).
- A search that keeps no edges makes no choice.
- Both routes give the same verdicts and counts, and the same trace at one worker.
- The state numbers (also in the `--graph` output) depend on the order in which the workers find
  the states on the `at once` route. Only `--deterministic` promises the same numbers for the same
  command at each count of workers and in each run.

## Optimize choices

Before a native `--fingerprint` search, `--optimize auto` lets the engine choose a fingerprint
scheme from the model text. This advanced setting currently selects between incremental per-variable
encoding and a byte fingerprint of the whole state. Use `--optimize off` to disable that choice. In
the report, `parts` is the per-variable
scheme and `bytes` is the whole-state encoding.

`auto` is the default. It decides in this order:

1. A user switch: `--disable-opt incremental-state-encoding` forces the byte scheme, and
   `--optimize off` keeps the fixed defaults.
2. The model text: a `symmetric` spec gets the byte scheme, because its key is the canonical
   representative and the per-variable scheme only adds work.
3. The fixed default: the per-variable scheme.

Talia runs no timing trial. Each scenario chooses its scheme before the first state is stored, and
the scheme does not change during a search. The choice changes speed only, so the states,
transitions and verdict are the same.

Talia reports the choice in three places:

- On stderr (with the scenario name after `optimize:` when the run has several scenarios; also with
  `--json`), for example:

  ```text
  optimize: fingerprint scheme = bytes (decided by model text: ...)
  ```

- The JSON report lists each decision under `optimize`. Each entry names the
  `scenario`, `setting` and `choice`. Read `because` for the reason and
  `decided_by` for the source (user, model text or default).
- In the engine log as the event `optimize_choice`.

A plain run of a small model with no rule that applies prints, for example:

```text
optimize: fingerprint scheme = parts (decided by default: no rule of the model text applies: the fixed default)
optimize: direct I/O = off (decided by default: the files go through the page cache unless --direct-io is given)
```

When a run makes the choice:

- The fingerprint-scheme choice exists only for a search that uses the flat fingerprint table. A
  run that keeps full states makes none: `--exact`, a check of a `temporal` property (a liveness
  check keeps full states), and a view that is not proved safe.
- A `--graph` run with fingerprints on the worker path does make the choice.
- The other engines and `--simulate` accept the flag and ignore it.

A search that keeps edges (a check of a `temporal` property or of a refinement with fairness,
`--graph`, `--deterministic` or `--tlc-parity` with edge data, a view witness search) makes a second
choice, `edge targets`, with the same fields. [Edge target routes](#edge-target-routes) describes
how the search finds the destination state ID for each edge.

- `at once` looks up the ID in the in-memory seen table when the search claims the target state.
  This is faster but uses more memory.
- `sorted` spools the edges and resolves their targets in sorted order at the end of each level. It
  saves memory at the cost of a slower search.

Its `decided_by` is:

- `user` when `--disable-opt edge-ids-at-once` is given;
- `--deterministic` or `--tlc-parity` when that flag turned the optimization off (the reason says
  that its numbering depends on timing and that a run without the flag uses it);
- `model text` for the other cases of the [route table](#edge-target-routes) that keep the sorted
  resolve;
- `default` otherwise.

Each search on the worker path also records `direct I/O`:

| Flags | `choice` | `decided_by` |
| --- | --- | --- |
| none | `off` | `default` |
| `--direct-io` | `on` | `user` |
| `--disable-opt direct-io` | `off` | `user` |

## Simulation

`--simulate N` samples `N` random behaviors instead of exploring every state. A simulation can
expose a bug, but a clean sample cannot establish that the property holds on every path. It works
on the native engine only and requires `--depth`.

```sh
talia check model.tal --simulate 1000 --depth 50 --seed 7   # repeatable with the same seed
```

Simulation checks state and step invariants, action assertions and the types and ranges job.
A failed `assert` produces a `Counterexample` whose trace ends at the step that reached the
assertion. The sampled behavior continues. If no step is possible, that behavior ends
without a deadlock report.

Unless the run ends in `Timeout` or `ToolError`, jobs without a recorded violation
report `NotViolatedInSimulation`. Even `reach` and `temporal` jobs get this result
although simulation skips them.

A sample without a violation cannot establish `Holds`. The simulation result
therefore never satisfies an `expect` clause.

You cannot combine `--simulate` with `--exact`, `--fingerprint`, `--stop-at-first`,
`--tlc-parity` or `--seen-filter-entries`.

## Bounded length

`--length N` sets how many steps Apalache and the symbolic engine (Z3) search in bounded mode. The
default is 10. A pass means no violation within `N` steps and does not prove the property beyond
`N` steps. The flag does not limit `--inductive`. See [symbolic checking](../learn/symbolic-checking.mdx).

```sh
talia check model.tal --engine symbolic --length 20   # search behaviors of up to 20 steps
```

| Expectation | No violation within `N` steps | Violation within `N` steps |
| --- | --- | --- |
| `expect Holds` or `expect Unreachable` | `bounded to length N: no violation` (JSON `BoundedHolds`, `matched` null), exit 0 | exit 1 |
| `expect Counterexample`, `expect Witness` (also the default of a `reach`) or, on Apalache, `expect Deadlock` | A mismatch (JSON `matched` false), exit 1 | the expected result |

The mismatch line of the text report reads:

```report excerpt
✗ X: expected Counterexample, found none to length N
```

Deadlocks on Apalache:

- Bounded Apalache reports `Deadlock` only when no execution of exactly `k` steps can go on.
- It can thus miss a deadlock on one branch while another branch continues, a deadlock at the last
  state of the bound, and every deadlock in a spec with `constraint` or `action constraint`.
- Its trace can be longer than the native one. Talia confirms each Apalache `Deadlock` on the
  native engine in the last state of the trace.
- `allow Deadlock` turns the check off, and `--inductive` does not check deadlocks.

Deadlocks on Z3: Z3 reports no deadlock, so a Z3 run with a reachable deadlock can report
`no violation` and exit 0. Against `expect Deadlock`, a Z3 job fails with
"expected Deadlock; Z3 does not check deadlocks" and the run exits 1. Use native or TLC to check for deadlocks.

## Trace certificate

With `--certify`, Talia invokes the Lean checker `talia-ref` once per run under `--timeout`. The
checker verifies supported finite traces in the report, including counterexamples, witnesses,
deadlocks and CTIs. The
[known limits](known-limits.md#experimental-tla-import-and-lean-certificates) describe which
traces qualify.

```sh
talia check model.tal --certify --json > report.json   # each trace is checked by talia-ref
```

| The checker | Result | Exit code |
| --- | --- | --- |
| accepts the trace | The result stays. | unchanged |
| rejects the trace | Talia has a fault: the job becomes `ToolError`, and Talia keeps the report file that the checker read and names it. | 1 |
| finds the trace outside its coverage | The result stays, and the trace is marked not checked with its class. | unchanged |
| fails: it crashes, times out, prints output of another format, or reads a report that does not belong to the model files on disk | The result stays. | 1 |
| is missing, gives no answer to `--version`, or names an output format other than `talia-ref-trace 2` there | No search runs. | 2 |

`--certify` cannot go with `--no-source-text`, or with a `.tla` entry under `--engine parity`. The
text report ends with a block `Lean certificate (...)`, one line per trace. The JSON report gets the
field `certificate` ([report format](report-format.md)).

In short: "accepted" means that the Lean checker read the trace from the report and found that its
states form a path of your model, as the Lean reference reads it, that ends at the claimed failure.
The certificate excludes `Holds` results. The model and report readers rely on tests for correctness.

In detail, "accepted" means two things:

1. The checker read your model files from disk and the report file that Talia wrote.
2. The theorem `checkClaim_sound` establishes that the states read from the trace
   form a path under the job's spec and scenario in the Lean reference model.
   The first state is initial, every consecutive pair forms a valid step and
   no action constraint stops the path before its last state.

The evidence at the end depends on the claim.

| Claim | What the checker verifies |
| --- | --- |
| State invariant | The last state violates it. |
| `reach` | The last state satisfies the goal. |
| Step invariant | The last step changes state and violates the invariant. |
| Deadlock | The last state has no step and the spec disallows deadlock. |
| `assert` | A step from the last state or the preceding state fails the assertion. |

Two parts are tested, not proved: the reader of your `.tal` files and the reader of the report (the
JSON, the rebuild of each state from its changes, the values of Boolean and enum states, the removal
of a `stutter` step of the symbolic engine (Z3)). Tests check that the states passed to Lean match
the trace in the printed report. Talia's matching of the checker's answer to the job is also
tested, not proved, and an accepted
trace is not a proof that Talia's verdict is right.

`--certify` does not check lasso traces or traces in a report from a `.tla` entry. It does not
certify `Holds` results, trace action names, or the importer's translation.

The checker is the trusted part: a wrong `talia-ref` can print "accepted", and Talia cannot detect
it, so the output names the path and the SHA-256 hash of the checker that ran. To take Talia out of
the chain, run the checker on the `--json` output yourself with a checker that you build:

```sh
cd proofs && lake build talia-ref              # build the checker from the Lean sources
talia-ref --trace MODEL.tal REPORT.json        # check the traces of a saved --json report
```
