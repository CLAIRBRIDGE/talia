# Known limits in Talia 0.7

Use these limits to choose an engine and set budgets for `0.7.0`. The measurements
describe particular models and runs. Each release archive includes this reference alongside
`CHANGELOG.md`.

## Platforms and packaging

[Prebuilt archives](install.md) support Apple Silicon Macs running macOS 13.3 or newer and Linux
on x86-64 or ARM64 with glibc 2.31 or newer. Build from source on Intel Macs. Talia has
no native Windows release. [Docker](install.md#docker) runs the Linux build. WSL remains untested.

Under the beta [compatibility policy](compatibility.md), archives are unsigned. They also omit
the Lean trace checker `talia-ref`.

## Native engine, memory, and disk

### State and graph caps

A native search stops with `ToolError` (and never reports `Holds`) if it would
exceed any of these bounds:

- `4,294,967,295` (`2^32 - 1`) states, liveness/fairness/refinement graph edges,
  successors of one state, or bytes of liveness data on one edge.
- `2,147,483,647` (`2^31 - 1`) states or `4,294,967,295` edges in a full
  state-by-automaton product graph for a liveness, fairness, or refinement check.

Talia preserves violations it found before the stop and notes that the search stopped.

### Fingerprints and full states

- Fingerprint mode (128-bit state fingerprints) is the default for safety
  checks. Temporal checks, `--exact`, and views that Talia cannot prove safe
  keep full states automatically, and the report states why.
- The `reference_bound` field in the `fingerprint_collision` warning is a
  reference calculation for fixed seen keys of the observed size under random
  hash keys. Because Talia ships fixed, public hash keys, it is not a
  probability guarantee. It does not cover `first_divergence` (a collision that
  hides a state before publication), `replay` (including 64-bit fingerprint
  checks on spilled trace rows), `classification` (the raw fingerprint cache for
  state constraints), or `incomplete_search`. A bound of zero does not rule out
  a wrong verdict or trace.
- In native worker fingerprint mode, spilled trace rows keep only the low 64
  bits of the raw row fingerprint. Replay checks the stored transition index
  when present, the action label, and those 64 bits.

### Memory budget and unused memory

- Unused resident memory includes empty slots in the checker's tables and free space retained by the
  system allocator. In `0.7.0`, Talia leaves the share of resident memory used this way
  uncapped. Here are three examples from Linux runs.
  - At a 256 MiB limit with 32 workers (`--fingerprint`), unused memory was
    48.0 to 50.6 MB (18% to 19% of the limit).
  - At a 600 MiB limit with 12 workers (`mc_160`, `--fingerprint`), peak unused
    memory was 92 to 100 MB (15% to 16% of the limit) with `trim-watch` enabled
    and 105 to 111 MB without it. The seen table grows by one-eighth at 7/8
    load, leaving 12.5% to ~22% free inside the table (53 to 58 MB in these
    runs), plus 35 to 42 MB of retained allocator memory with `trim-watch`
    (52 to 56 MB without it). The unused share peaks just before the seen set moves to disk, when
    the table reaches its maximum size.
  - At a 2 GiB limit in RAM (no spill), 125 MB (5.8% of the limit) was unused at
    the end of the run (93 MB free in a 531 MB seen table and 32 MB in the
    allocator).
  - The free space of the seen table in these numbers is an estimate: the live
    table bytes less 16 bytes for each state.
- The run stops when resident memory passes `--memory-limit`. The hard stop,
  which ends the whole run at once, is the limit plus a quarter of it (at least
  64 MB). Memory is read every 10 ms, so one large allocation can pass even the
  hard stop before the run ends. The full rules are in
  [Memory limit](check-options.md#memory-limit).
- On glibc 2.31 a run can stop at its memory limit where the same run on a newer
  glibc completes. The Linux archives are built for glibc 2.31. On glibc 2.31 the model stopped
  after 47,884 of 198,600 states at 128 MiB but finished at 160 MiB. On glibc 2.44 it finished at
  128 MiB. We don't know why the results differ.
- On Linux systems with glibc older than 2.33 (no `mallinfo2`, including glibc
  2.31), the `trim-watch` memory watch is off and unused memory is returned only
  at batch, join, level, and spill trims. In one measurement, the allocator trimmed memory with 28
  workers but never did so with 3. The engine log then gives the readings that need `mallinfo2` as
  `null`, not 0. Verdicts and state counts do not change.
- Under `--memory-limit`, worker invariant memo tables share 1/32 of the limit
  and state validation tables share 1/128 (full tables reset to free memory).
  Without `--memory-limit`, each table holds up to 65,536 entries. A smaller
  table can slow a run, but the verdicts are the same.
- When no `--memory-limit` is given, Talia prints the default memory budget line
  to stderr before loading the model, so a model with a compile error still
  prints that line first.

### macOS can need more memory than Linux

A native check that finishes on Linux can hit the same `--memory-limit` on
macOS. Talia measures resident memory (RSS). On macOS, pages the allocator
can reuse may still count toward RSS after Talia moves state tables to disk.

On one Apple M2, a four-worker check explored all 198,600 states on both
systems. With a 230 MiB limit, Linux ARM64 wrote the graph. On macOS the
JSON report said `"graph_omitted": "memory_limit"`. At 320 MiB, macOS wrote
the graph too.

Allow room for initial states, liveness checks and graph export. With
`--graph-dir`, check the `graph_dir` field even when the property holds.
If Talia omits the graph for lack of memory or reports `ToolError` with
`memory limit`, retry with a higher [`--memory-limit`](check-options.md#memory-limit)
if the machine has memory to spare.

### Disk spill and liveness memory

- When Talia creates the spill directory, it measures free space on the cache filesystem once.
  It reserves the larger of 1 GiB or 10% of that space and allows the native search to use the
  rest. There is no separate disk-cap flag.
  An unbounded model can use up this allowance quickly. Set both `--max-states` and `--timeout`,
  for example `talia check model.tal --max-states 10000000 --timeout 600`. Talia removes the
  directory on normal exit. After `SIGKILL`, remove it manually.
- A liveness check writes its edges to files from the start and moves its state
  table, parent links, level and seen set to disk like a safety run. The search
  for cycles keeps part of its data in memory, for example one 32-bit index for
  each vertex of the product, and that part does not move to disk. So a liveness
  run can still stop at its memory limit. On an earlier version of the liveness
  route, one measured liveness check (the coffee-can model with 3,000 beans, at
  a 2 GiB limit) stopped at 1.83 million of about 4.5 million states. To check
  such a model, raise `--memory-limit`.
- A `--graph` run that moves its seen set to disk is slower than a run in
  memory, and each worker needs about 1.8 MB of caches. Measured on a model of
  2.25 million states:

  | Workers | Limit | Seen set | Finished | Time | Peak |
  | ---: | --- | --- | --- | --- | --- |
  | 4 | 160 and 190 MB | moved | yes | 4.3 to 6.3 s | 134 to 159 MB |
  | 4 | 240 MB and more | stayed in memory | yes | 2.5 s | not given |
  | 28 | 160 and 190 MB | moved | yes | 8.4 to 10.2 s | 127 to 153 MB |
  | 28 | 240 MB | moved | yes | 5.8 s | 196 MB |
  | 28 | 300 MB and more | stayed in memory | yes | 4.3 s | not given |
- A `--graph-dir` run keeps the graph that it writes in memory for the whole
  run, about 120 bytes for each state, and this part does not move to disk. The same model hit the
  160 MB memory limit with 4, 8 and 28 workers. Raise the memory limit for this workload.
- In one fingerprint search with 12 workers and a 600 MiB limit, throughput fell to about 85,000
  states per second after the seen set moved to disk. Individual intervals ranged from 70,000 to
  130,000 states per second on that workload.
- In `--exact` mode, a large run that moves its seen set to disk is roughly 10x
  slower after the move (about 113,000 vs 1,100,000 states/s on a
  15-million-state level at 4 GiB) because sweeps and level writes serialize
  while workers wait. Verdicts and counts are unchanged.
- A native liveness check writes edges into one file per BFS level. On a model
  with thousands of levels on a busy disk, file creation can dominate search
  time.
- If a lookup misses a state present in a merged file, the engine silently counts it as new. This
  affects liveness checks and exact safety checks. In the test, the counts grew by one state and one
  transition while the verdicts stayed the same. If a sweep or merge actually drops a state, the
  engine stops the jobs and names the lost state in an error.
- Spill files use the OS page cache by default (`--direct-io` is off). On
  `cf1s-folklore` at 8 workers, the page cache was 5% faster than `--direct-io`
  and cut I/O wait from 2.7 s to 0.3 s.

### Optimization routes and measured tradeoffs

- `--optimize auto` (the default) decides from model text only: a `symmetric`
  spec selects the byte fingerprint scheme, and other flat fingerprint searches
  use the per-variable scheme (`incremental-state-encoding`). It does not run a
  timing trial, so it does not automatically adjust for three model-dependent
  cases:
  - **Models with mostly initial states:** on `Bakery` (655,200 initial states),
    the per-variable scheme adds about 5% to 7% (0.3 s of 4.8 s) in the initial
    phase. `--disable-opt incremental-state-encoding` removes it.

    ```sh
    talia check model.tal --disable-opt incremental-state-encoding   # the byte scheme
    ```

  - **In-RAM liveness checks:** on models that fit in memory, the ordered path
    (`--disable-opt seen-disk`) can be faster than the worker route
    (`cf1s-folklore`: 21.2 s vs 35.0 s; `Huang`: 6.0 s vs 9.0 s).
  - **Allocator arena count:** capping arenas below the worker count cost about
    4 s of 21 s on `cf1s-folklore` (5 arenas for 8 workers). The default now
    allocates one arena per worker plus 4.
- **In-RAM state IDs (`edge-ids-at-once` and `deterministic-at-once`):** By
  default, native liveness, fairness, `--graph`, and exact `--deterministic` /
  `--tlc-parity` runs assign state IDs in memory as states are claimed and hand
  over to the sorted on-disk route if the search must spill. This is faster than
  spooling and sorting edges, at higher resident memory:
  - Liveness runs use 43% to 71% more resident memory per state (`cf1s-folklore`:
    392 vs 274 B; `Huang`: 637 vs 396 B; `CoffeeCan` 1,000 beans: 633 vs 370 B).
    These numbers were measured on three liveness models at 8 workers, two runs
    each, on a machine that was not quiet. Memory is the resident memory at the
    end of the search, for each state. Here, "sorted" is the run with `--disable-opt edge-ids-at-once`:

    | Model | Default B/state | Sorted B/state | Default uses more | Search, default | Search, sorted |
    | --- | ---: | ---: | ---: | --- | --- |
    | `cf1s-folklore` | 392 | 274 | 43% | 9.8 and 9.7 s | 26.3 and 26.0 s |
    | `Huang` | 637 | 396 | 61% | 1.4 and 1.6 s | 4.8 and 4.9 s |
    | `CoffeeCan` with 1,000 beans | 633 | 370 | 71% | 1.7 and 1.1 s | 6.3 and 5.6 s |

    These are diagnostic numbers.

    Use `--disable-opt edge-ids-at-once` or `--disable-opt ram-levels` to force
    the sorted route when tight on RAM. The search is shorter on the default
    route, but the liveness check after the search does not get faster: on
    `Huang` and `CoffeeCan` it is now the larger part of the run.
  - Exact `--deterministic` keeps 48% more resident memory than the sorted
    protocol (`cf1s-folklore`: 406 vs 274 B/state). Use
    `--disable-opt deterministic-at-once` to restore the sorted protocol. The
    numbering of each level at its join adds about 11 B for each state (48 MB on
    that model), in temporary tables that are freed at each level. In detail:
    - On `cf1s-folklore` with 8 workers and `--deterministic`, numbering states at once retained 406
      B per state at the end of the search, 48% more than the sorted protocol's 274 B.
    - The release `counters` build ran on the same model with 8 workers while
      other work was running on the machine.

      | Configuration | Resident memory |
      | --- | --- |
      | Default route with `--deterministic` | 917 MB |
      | `--disable-opt deterministic-at-once` | 606 MB |
      | Default route without `--deterministic` | 869 MB |

      Numbering at the join added about 48 MB (11 B per state). Estimated named
      engine allocations for the two default-route runs totaled 966 and 967 MB.
      At the widest level (214,188 states), the offered keys, best claimant per
      state and sort order took about 23 MB. The engine frees the tables at
      each join, but the allocator retains the remaining memory.
    - Measured on `cf1s-folklore` (2,057,174 states, four jobs) with `--deterministic` at 8 workers on a machine that was not quiet (load 6 to 26): the engine phase took 40.4 s with the switch and 13.3 s by default, the levels 34.7 against 9.6 s, and the run wrote 5.77 GB against 1.07 GB (`/proc/PID/io`).
  - In fingerprint mode, `--graph`, `--deterministic` and `--tlc-parity` store
    a 4-byte ID per table slot. At 7/8 load, `--graph` adds 4.6 B per state.

    On `cf1s-folklore` with `--property type_ok --fingerprint`, the search
    reached 2,057,174 states. The ID array for `--deterministic` added
    9,971,936 B to the seen set, or 4.85 B per state at that table load.

    | ID array | Seen set | Bytes per state | Resident peak |
    | --- | --- | --- | --- |
    | Without | 40,018,816 B | 19.45 | 217 MiB |
    | With | 49,990,752 B | 24.30 | 232 MiB |
- Under `--max-states N` with `--deterministic` or `--tlc-parity`, Talia
  finishes the full BFS level containing the `N`-th state before cutting the
  level to `N`, so peak memory includes that boundary level.
- The ordered search lacks level storage and keeps the seen set in memory, so it can use more memory
  than the budget allows for. These runs
  still use it:
  - a library caller with fingerprint mode and a view that is not proved safe
    (the CLI turns such a run exact);
  - runs with `--disable-opt seen-disk`;
  - builds without the `native` feature;
  - a `--deterministic` or `--tlc-parity` run with `--disable-opt ram-levels`
    and no spill folder, and a run with `--disable-opt ram-levels` together with
    `--disable-opt level-disk`.

  With `--disable-opt level-disk` alone, a run with `--deterministic`,
  `--tlc-parity`, `--graph`, a liveness check or a view stays on the worker
  route and numbers its states in memory for the whole search. It never moves
  to disk, so it stops when it reaches `--memory-limit`.
- A native temporal counterexample includes a stem and a loop. In the measured cases the symbolic
  engine found the shortest such traces, while the native engine returned longer ones. A shortest trace is promised for an invariant only.

## Early stops, views, folds, and replay

- **Early stops and deadlocks:** After an early stop, deadlock is reported for
  invariants only, while temporal properties (`always` or `eventually`) show
  `NotChecked`.
- **Memory limit or signal across multiple scenarios:** Stopping at
  `--memory-limit` or on Ctrl-C / `SIGTERM` stops the whole run. Earlier
  scenarios' safety jobs keep their verdicts, while earlier scenarios' liveness
  jobs are reported as `ToolError` with the stop message.
- **Errors mid-level:** If a run hits an engine error during a level (such as
  running out of disk while spilling), violations generated in that level that
  have not yet been checked are not reported, but violations checked earlier are
  kept.
- **TLC memory errors:** Any TLC `java.lang.OutOfMemoryError` (including
  `unable to create native thread`) is reported as `Timeout` with the budget
  Talia assigned to TLC (not TLC's measured usage).
- **Unverified views:** If Talia cannot prove a `view` safe, every result is
  marked `conditional on an unverified view` and the run exits 1 unless you pass
  `--unverified-view`. If the search finds two reachable states with the same
  view value that disagree on a checked property, every job ends in `ToolError`
  naming both states.
- **Folds over sets:**
  - Rule: folds over a set or map keys require a commutative and associative
    operation (see `talia:functions` in [standard libraries](libraries.md)).
    Talia does not check this.
  - Engines: native, TLC, and Z3 visit elements in `pick` order, while Apalache
    fixes no order. Where Z3 cannot preserve `pick` order (such as unbounded
    `Int` map keys, ranged set states, or `list.to_set(...)`), it refuses the
    fold with a located `ToolError` (`a set whose element type is not finite`).
    The keys of a fixed state map such as `state score[{3, 1, 2}]` are such a
    case.
  - Workaround: a fold whose result depends on the order of the members must be
    written over a list (`set.to_list`, then `fold_list`). On Z3 the folds above
    stay refused even through `set.to_list`, so run them on native or TLC.

  An order-sensitive fold, and the same fold over a list:

  ```talia fragment
  use talia:functions

  fn shift(acc: Int, v: Int) -> Int { acc * 10 + v }

  const by_set  = functions.fold_set({1, 2}, shift, 0)                 # depends on the visit order: breaks the rule, but Talia accepts it
  const by_list = functions.fold_list(set.to_list({1, 2}), shift, 0)  # one fixed order
  ```
- **Counterexample replay:** Replay checks the path of every lasso, but skips
  the fairness check on lassos that contain a `kept by view` step in a spec with
  fairness clauses (or in refinement fairness). The report records this in
  `not_checked`.

## Symbolic engine (Z3)

- **Choice among multiple errors:** When several counterexamples or runtime
  errors are reachable, Z3 reports one and may report a different one if the
  encoding changes.
- **Interrupts and memory:** Z3 may not stop immediately while reading solver
  input. When the memory watch hits its hard stop, Talia prints a memory report
  and ends the run, but if the OS refuses an allocation while Z3 is reading input,
  Z3 can exit Talia with status 101 before a report is printed. Linux tests exercise the
  built-in Z3 memory watch. Its behavior under memory pressure on macOS remains unverified.
- **External Z3 fallback (`TALIA_Z3`):** For this beta only, `TALIA_Z3` can
  point to an external `z3` executable. With an external `z3`, passing
  `--memory-limit` ends the entire run (`ToolError`) rather than only that job
  (`Timeout`).
- **Unsupported record types:** The symbolic engine refuses any model that
  declares a self-recursive record (through collections, tuples, or other
  records) or a record with no finite value, even if no property uses it
  (`ToolError`: `recursive collection datatype` or `has no finite value`). Use
  native or TLC.
- Z3's `unknown` cannot establish `Holds` or `BoundedHolds`. Talia keeps any
  safety counterexample or witness it found before the query.
  Otherwise a time or memory limit gives `Timeout`. Solver limitations such
  as `incomplete quantifiers` or `incomplete (theory array)` give `ToolError`.
- **Quantifiers over map keys and liveness sensitivity:** Universal quantifiers
  over map keys can make Z3 return `unknown` (`incomplete quantifiers`)
  depending on the solver seed (Talia uses one fixed seed).
  - **Expanded:** Talia expands a map `forall` into explicit per-key checks when
    it can enumerate every key: `Bool`, enums, and tuples of `Bool`, enums, `Int`
    with a declared range of constant bounds, sets and records of these, when the
    whole key has at most 10,001 values. A set part counts every subset, so the
    type of its elements can have at most 13 values.
  - **Kept as a quantifier, keys not enumerable:** a bare `Set` key, an `Int`
    with no such range (also as the keys of a fixed state map), a record key that
    is not part of a tuple in a map equality, or maps.
  - **Kept as a quantifier, other cases:** a map refinement that itself contains
    a quantifier, or an expansion that exceeds the size/cost caps (1 MiB per
    refinement, 64 MiB per job, or a map-equality expansion cost above 500,000).
  - The caps of the expansion:

    | Cap | Limit |
    | --- | --- |
    | Values of the whole key | at most 10,001 |
    | Values of the element type of a set part | at most 13 (2^13 = 8,192 subsets) |
    | Size of one map refinement | 1 MiB |
    | Size of one job | 64 MiB |
    | Cost of a map-equality expansion | at most 500,000 |
- **Models on which Z3 gives no verdict:** use the native engine or TLC for
  these.
  - When a map stores a filtered set built from a function call, such as
    `{m in neighbors(n) | m < n}`, Z3 can immediately return `incomplete (theory array)`. Talia
    reports `ToolError`. Increasing the timeout won't help.
  - A liveness check whose fairness condition chooses a member of a set that
    the actions fill, such as a message in a mailbox: in the measured model
    (Chang-Roberts leader election) Z3 gave `Timeout` at the default
    `--length 10`, also with 300 s and 6 GiB. The native engine gave `Holds`
    (137 states).
  - Even safety checks can exceed the default timeout. Across 20 Z3 seeds, the final query for that
    model's type invariant took 57 to 101 s. Changing only the seed took one query from under 5 ms
    to over 12 s. Talia fixes the seed, but no known `--timeout` guarantees completion on every run. Use `--length 2`, native or TLC:
    `talia check model.tal --engine symbolic --length 2`.
- **Upstream Z3 dependency:** Like Apalache, Talia's symbolic engine depends
  directly on Z3 and inherits upstream Z3 bugs, incompleteness, and performance
  regressions. Talia replays every proposed counterexample or witness to reject
  spurious solver models (`ToolError`), but defects in Z3 itself must be fixed
  upstream unless an encoding workaround is possible.
- **Z3 5.1.0 filtered-set equality:** Linked Z3 5.1.0 can return a spurious
  model on some filtered-set equality queries. Talia replays every proposed
  trace and turns any rejected trace into `ToolError`. Talia stays on Z3 5.1.0
  in this beta because newer Z3 versions (including 5.3.2) show severe
  performance regressions on some tuple-graph queries.

## Apalache

- **Recursion unroll depth:** Talia caps recursive function unrolling in
  Apalache at depth 64 when the Apalache JVM heap is below 1,536 MiB (half of
  Apalache's memory budget), and at 100 otherwise. Exceeding the cap is reported
  before Apalache starts. In that case, use `--engine native` or lower the starting bound.
- **Timeouts and TLA+ text size:** `--timeout` (default 60 s) applies per
  Apalache process and also limits TLA+ text generation for Apalache. Because
  the emitted Apalache module expands paths to runtime checks (division, modulo,
  map lookup), deeply nested mapped instances can produce very large TLA+ text.
  `--timeout`, `--max-millis`, Ctrl-C, and `SIGTERM` stop the write cleanly,
  but **`--memory-limit` does not bound TLA+ text generation**, so deeply nested
  indexed mapped instances can exhaust host memory before the timeout fires.
  Use native, TLC, or Z3 for those models.
- **Shared mapped-instance assertions:** Every Apalache job in a model shares
  one emitted module, so an `assert` inside a mapped-instance action adds check
  overhead to all Apalache jobs in that model and can cause jobs to hit
  `Timeout`. Raise `--timeout` or `--memory-limit`, lower `--length`, or use
  another engine.
- **Scaling limits:** Apalache does not check temporal properties and can hit
  time or memory limits quickly on very large boolean chains (such as 100,000
  conjuncts), large graph reachability (200-node graphs), and indexed mapped
  instances at small `--length` bounds. Use native or Z3 where Apalache stalls.
- **Short bounds only on some models:** On one measured model (the YoYo leader
  election of the public examples) Apalache needed 125 s for `--length 4`, each
  step more took several times as long (681 s and 5,250 MB at `--length 5`), and
  only `--length 18` covers every reachable state. The native engine checks the
  same scenario, liveness included, in less than a second (60 states). A
  bounded answer of Apalache on such a model is far from the whole state space.

## Browser wasm, workbench, and MCP

The [browser build](wasm.md) (`talia.wasm`) runs only the native engine, on one thread, with
full states in memory. It has no disk spill, Z3, TLC or Apalache. The 32-bit WebAssembly limits
are 4 GiB of memory and `2^30` numbered states. A small counter model reached 3,833 MiB at 16.2
million states. Each scenario has a 60-second search timeout in addition to the cooperative
`max_millis` budget for the whole call.

The workbench (`talia serve`) and MCP (`talia mcp`) support native and TLC (`--engine tlc`). For
Z3 or Apalache, use `talia check --engine symbolic` or `--engine apalache`.

Inline check graphs can contain up to 3,000,000 JSON bytes. The live workbench endpoints have
separate limits.

- `POST /api/graph` caps responses at 200,000 bytes.
- `POST /api/refinement` switches from full states to counts above 200,000 bytes and omits
  counts above 1,000,000 bytes.

Both routes require a live, retained native run with one scenario and one spec. For `--report`
files they return `omitted: "report_file"`.

The `talia mcp` tool `check` accepts `max_states` and `deterministic` only on native. By default
there is no state limit and the order may vary. A time limit can change the result even with
`deterministic: true`.

## Experimental TLA+ import and Lean certificates

- In `0.7.0`, `--experimental tla-import` falls outside the beta guarantees. The importer may
  refuse a spec. For accepted specs, compare results with TLC on the original. See [TLA+ import](tla-import.md).
- Lean can certify supported finite traces for `Counterexample`, `Witness`,
  `Deadlock` and `NotInductive`. The [certification guide](certification.md)
  describes the limits of `--certify`.
- Lasso traces, traces from TLA+ (`.tla`) entries and `Holds` results
  fall outside that scope. A trace marked `not checked` has no Lean certificate.
