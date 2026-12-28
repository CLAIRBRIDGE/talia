# Command-line reference

Run `talia --help` or its alias `talia help` for a synopsis of all commands. Use
`talia COMMAND --help` for one command's options. Every subcommand accepts `--help` and `-h`,
prints its usage and exits 0. To check the installed version, run `talia --version`.

All commands use the same exit codes.

| Code | Meaning |
| --- | --- |
| `0` | The command completed successfully. For `check`, every selected actual outcome matched its expectation, or a bounded run found no violation (`matched: null`). For `fmt --check`, every input was already formatted. |
| `1` | A model-checking outcome did not match (including a reported checker failure or timeout), or `fmt --check` found a difference. |
| `2` | Talia couldn't produce normal output. Check the arguments, setup, I/O and source diagnostics for parse, type or compilation errors. A `.tla` entry also requires `--experimental tla-import`. |
| `70` | This is a bug in Talia, not in the model. Please report it with the command and error message. |
| `101` | Talia could not write its report. Rust exits with code 101 when a panic goes uncaught. |
| `130` | `talia check` received Ctrl-C or SIGTERM. Talia stopped native exploration, interrupted the Z3 search, or terminated the active TLC or Apalache process tree. Talia removed its temporary files. Unfinished work has only non-matching `ToolError`/`NotChecked` outcomes. |

Exit 70 means Talia caught a panic. What you can include in a bug report depends on when the
panic occurred.

- During a search, a panic in a worker thread, the evaluation thread or the command itself
  produces a complete report (the full object with `--json`). Each job reports `ToolError` with
  a message starting with `internal error:` and the file and line of the first panic. Talia
  discards the run's verdicts, traces and counts and writes no graph.
- Before or after the search, Talia writes the message to stderr and exits 70 without a report.

## Setup

```sh
talia setup [OPTIONS]
```

`setup` installs the pinned TLC 1.7.4 jar. Without `--jar`, Talia downloads the jar with `curl`, verifies the
pinned SHA-256, and then renames the jar atomically into the user cache.

`--jar <path>` copies and verifies an existing jar instead, which is the form to use
on an offline machine. The destination is `$XDG_CACHE_HOME/talia` when
`XDG_CACHE_HOME` is set, otherwise `~/.cache/talia`.

This release does not support Windows (see [install](install.md) and
[known limits](known-limits.md)). The source of `setup` still has a Windows branch, which uses
PowerShell `Invoke-WebRequest` for the download and `%LOCALAPPDATA%\talia` for the cache,
but that branch is not part of this beta. Symbolic checks use Z3 linked into Talia
and do not need `setup`.

## Doctor

```sh
talia doctor
```

`talia doctor` prints the Talia version and a separate line for each tool. A missing tool
appears as `unavailable` without hiding the other results. The command exits 0.

The default native engine needs no external tools. For other engines and certification, read the
lines that apply to your command.

- `--engine tlc` and `parity` need Java and TLC. Check the Java executable, its version and
  whether it meets the Java 11 minimum, then check the selected TLC jar and its hash result.
- `--engine apalache` and `parity-symbolic` need Apalache. The report gives its executable and
  version.
- Symbolic checks use the linked Z3 unless `TALIA_Z3` selects a separate executable. The report
  shows the linked version and the selected solver, even if the override is unavailable.
- For `talia check --certify`, the report lists Lean when configured and the output format and
  Lean version of `talia-ref`. Talia finds that checker beside `talia` or through
  `TALIA_REF_BIN`.

## Upgrade

```sh
talia upgrade [OPTIONS]
```

`talia upgrade` checks for or installs a published release using the same side-by-side directory
layout and SHA-256 verification rules as the installer. Each version lives in its own directory
under `$HOME/.local/opt/talia` (`TALIA_INSTALL_ROOT`), and `$HOME/.local/bin/talia`
(`TALIA_BIN_DIR`) is updated atomically to point to the selected executable.

| Flag | Meaning |
| --- | --- |
| `--check` | Query the latest published stable release (or `--version`), compare it with the running `talia` version, print whether an update is available, and exit 0 without modifying disk. |
| `--version <VERSION>` | Target a specific published version, with or without a leading `v` (for example `0.7.1` or `v0.7.1`). Allows pinning or switching to an older version. |
| `--json` | Write one JSON object with `current_version`, `target_version`, `status` (`"up_to_date"`, `"update_available"`, `"upgraded"`, or `"switched"`), `install_path`, `link_path`, and `previous_target`. |

Safety checks before modifying disk:

- Supported platforms are `aarch64-apple-darwin`, `x86_64-unknown-linux-gnu`, and
  `aarch64-unknown-linux-gnu`. On Linux, `upgrade` checks for glibc 2.31 or newer via
  `getconf GNU_LIBC_VERSION` before downloading.
- `upgrade` refuses to replace a regular file or a symlink to a directory at `$TALIA_BIN_DIR/talia`.
- Unless `TALIA_INSTALL_ROOT` is set explicitly, `upgrade` refuses to modify `$TALIA_BIN_DIR/talia`
  when the running binary is outside `$HOME/.local/opt/talia` (for example a Homebrew, Cargo, or
  container-managed binary).
- Downloaded archives are verified against the unique 64-character hex entry in `SHA256SUMS` and
  checked for safe paths and symlinks before atomic publication.
- If the target version directory already exists with a valid `talia` executable owned by you and
  not writable by group or others, `upgrade` reuses it without downloading again. If you are already
  running that version and the symlink already points to it, `upgrade` reports `up_to_date` and
  exits 0.

## Compile

```sh
talia compile [OPTIONS] --out <DIRECTORY> <ENTRY>
```

`compile` resolves the entry file's transitive `use` graph, plans every property/spec/scenario job,
and writes a TLA+ module, one TLC config per job, and `manifest.json`. Choose a new output path.
Talia refuses even an empty existing directory and never merges or overwrites files there.

For a model `door.tal` with one spec `main` and one invariant `few_opens`:

```sh
talia compile --out build door.tal
# Compiled 1 sources into build (2 checking jobs)
```

```text
build/
  Model.tla              # the TLA+ module (--module sets the name)
  main__few_opens.cfg    # one TLC config per job: spec main, invariant few_opens
  main__types.cfg        # the generated types-and-ranges job of spec main
  manifest.json          # the jobs, the Talia version and the hash of each source
```

| Flag | Meaning |
| --- | --- |
| `--out <directory>` | Required output directory. Talia refuses to overwrite it. |
| `--module <name>` | The TLA+ module name defaults to `Model`. Start it with an ASCII letter and use only ASCII letters, digits and underscores (`_`). |
| `--no-fold-constant-eventually` | For a constant-level `P` with no state variables, this flag emits `eventually { P }` as `<>P` instead of the equivalent `P`. Talia leaves it off because TLC 2.19, the version reported by `tla2tools-1.7.4.jar`, always reports a violation for that form. Once TLC 1.8.0 ships and Talia pins it, Talia will deprecate and then remove the flag. |
| `--no-simplify-temporal-negation` | Keep double negations and negated temporal duals in the TLA+ text. By default Talia simplifies them, to work around TLC 1.7.4. |
| `--certify-translation` | Require the entire model to be in the [certified scalar subset](certification.md), run the pinned Lean certificate before creating the output directory, and write `certificate/` evidence. |
| `--profile <file>` | Write a JSON profile (`talia-profile-v1`) of each phase to the file: load, parse, check, lowering, each TLA+ emitter pass, print, and the native engine. Each phase has its time and its exact node and byte counts. The counts repeat exactly from run to run. The times do not. Talia names the phase with the most time of its own on stderr. The profile changes no result and no TLA+ text. `check` accepts this flag too. |
| `--emitter-log <file>` | Write each rewrite of the TLA+ emitter to the file as JSON lines (`talia-emitter-log-v1`): the rule, the source place, and the node before and after. For each pass, the log also has a check that the log explains every change of the text. The log changes no result and no TLA+ text. `check` accepts this flag too. |
| `--` | Treat the following entry path literally when it begins with `-`. Put flags such as `--out` before this marker. |

`compile` also takes `--strict-tla` and `--emitter-facts MODE`, as `check` does (see [Check](#check)).

Certification is all-or-nothing. If any authored construct is outside the subset,
Talia exits 2 and lists every unsupported occurrence with its source span. If Lean
is missing, has a version other than 4.24.0, or rejects the packet, Talia exits 2
without publishing the output directory.

Successful certified output contains `certificate/packet.json`, the three bundled
Lean proof sources and compiled modules, Lean logs, `report.json` for compatibility
with the pilot tooling, and `certificate/manifest.json`. The certificate manifest
records the exact certified scope, Lean version, packet and proof SHA-256 hashes,
authored source hashes, emitted artifact hashes, and the trusted boundary.
The ordinary build `manifest.json` records the Talia version and every loaded
source path with its SHA-256 hash.

## Validate

```sh
talia validate [OPTIONS] <ENTRY>
```

`validate` runs parsing, static checking, backend emission, and job planning but
writes no artifacts and does not start TLC. `--module`, `--no-fold-constant-eventually`
and `--no-simplify-temporal-negation` have the same meaning as for `compile`. Use `--`
before source paths beginning with `-`.

```sh
talia validate transition-stats.tal
# Validated 6 declarations and 2 checking jobs
```

## Import

```sh
talia import [OPTIONS] <SPEC.tla>
```

`import` translates a TLA+ module and its TLC model configuration into a Talia
model. The entry must be a `.tla` file, and the output file has the name of the
module with the extension `.tal`. Talia prints `wrote <path>` when it has written
the file, and the warnings and notes of the import go to stderr.

TLA+ import is experimental in this release. Read
[TLA+ import (experimental)](tla-import.md) before you use it.

| Flag | Meaning |
| --- | --- |
| `--cfg <path>` | The TLC model configuration. The default is the `.cfg` file next to the module. |
| `--out <directory>` | New output directory for the `.tal` file. Talia refuses an existing path. Without this flag, Talia writes the file in the current directory and refuses an existing file. |
| `--disable-opt NAME` | Advanced. Turn off one optimization of the import: `tla-community-table` or `tla-choose-points`, the only two names that `import` accepts. See [Optimization names](check-options.md#optimization-names) and the note below. |
| `--experimental tla-import` | Required. Without it, `import` stops with exit 2 and prints the command to run. See the note below. |

Notes on the flags:

- `--disable-opt` preserves job verdicts and state and transition counts. A different search order
  can change state numbers, which valid counterexample appears and which method-specific messages
  you see, including fingerprint collision warnings. `--deterministic` keeps the same output for the same command,
  with the same switches.
- `--experimental tla-import`: TLA+ import is experimental in this release. With this flag, the
  first line on stderr is the experimental warning (see `--experimental NAME` under
  [Check](#check)). The written `.tal` file starts with the same warning as a `#` comment.

```sh
# Write imported/Spec.tal from Spec.tla and Spec.cfg; Talia prints "wrote <path>".
talia import --experimental tla-import --out imported Spec.tla
```

`talia check` takes a `.tla` entry only with `--experimental tla-import`. See
[TLA+ import (experimental)](tla-import.md).

For the type annotations of the experimental import, see
[TLA+ import (experimental)](tla-import.md#annotations).

## Check

```sh
talia check [OPTIONS] <ENTRY>
```

`talia check` verifies a model's properties and runs every planned job unless you supply explicit
selection filters. The default engine, `native`, is Talia's own explicit-state checker, and
`--engine tlc` runs pinned TLC instead.

```sh
talia check model.tal                                    # every job, native engine
talia check model.tal --scenario small --property safe   # only property safe in scenario small
talia check model.tal --simulate 1000 --depth 50 --seed 7   # 1,000 random behaviors of at most 50 steps
talia check model.tal --max-states 1000000 --max-millis 60000   # stop at 1M states or 60 s for the whole call
talia check model.tal --memory-limit 1000                # move data to disk at 750 MB, stop at 1,000 MB
talia check model.tal --engine-log run.jsonl --engine-log-counters --profile profile.json   # instruments
```

`--engine parity` runs both TLC and native, with native under `--tlc-parity`, and fails unless they
agree on every outcome, on state counts for complete explorations and on safety-trace lengths.
Native results are held to strict parity wherever TLC can produce an outcome. Two cases are
not a disagreement:

- If TLC hits its integer limit and native reports `outside_tlc_range`, Talia counts and lists the
  job as `TLC cannot check`. A TLC integer-limit failure without that native warning still fails.
- Talia treats a model that TLC refuses by name ("TLC cannot check this model: ...") the same way.

Talia lists these jobs under `TLC cannot check (N)`, and native decides the run. Every conformance
profile that runs TLC includes the `native-differential` stage. To find the jar, Talia uses
`TALIA_TLC_JAR` if it is set, and otherwise it checks the user cache that `setup` uses.

Under a [view](semantics.md#spec-constraints-and-views), native with `--tlc-parity` or under
`--engine parity` follows TLC's liveness rule:

- A state predicate of a property that TLC checks with a tableau reads the state that the step
  generated.
- Of two steps from one state to one view value that TLC has already expanded, only the first
  counts.
- Where TLC's choice depends on its own internal order and the two engines differ, the
  disagreement says `differs by TLC's rule under a view`.
- When native finds that the view is not safe, its jobs report that error and the disagreement
  says so.

Exhaustive native jobs also count the generated successors of each source site. Talia attributes
each successor to a source location called a site. It uses the innermost `choose` on the path, or
the innermost action call if the path has no `choose`. Each successor belongs to one site.

- Counts include duplicates, even when multiple generated successors lead to the same state.
- The JSON list (`transitions_by_site`) is sorted by descending count.
- Human output adds the top three sites below the native stats line, only when the job has at
  least 10,000 transitions.
- Native simulation does not collect this profile and reports an empty list.

For a model whose one action is `choose next_value in 0..100`:

```report excerpt
transition-stats.tal, spec main: 101 states, 10,201 transitions (native)
  most transitions: transition-stats.tal:6 choose next_value (100%)
```

The JSON form of the same site:

```json
{"location": {"file": "transition-stats.tal", "line": 6, "column": 3, "start": 56, "end": 62}, "kind": "choose", "name": "next_value", "count": 10201, "percent": 100.0}
```

| Flag | Meaning |
| --- | --- |
| `--cfg <path>` | Experimental. The TLC model configuration of a `.tla` entry, which needs `--experimental tla-import`. The default is the `.cfg` file next to the entry. With a `.tal` entry, this flag is an error. See [TLA+ import](tla-import.md). |
| `--experimental NAME` | Turn on an experimental part. The only name is `tla-import`, which a `.tla` entry requires. With a `.tal` entry, this flag is an error. See [Experimental TLA+ import](check-options.md#experimental-tla-import). |
| `--scenario <name>` | Select a configured case by scenario name, or a direct spec case by its spec name. Repeat to select a union of cases. A spec name selects only its direct case. It does not select scenarios based on that spec. |
| `--property <name>` | Select a property declaration by name. Name a job of an instance as the report shows it, such as `cs.small` or `os.bs.ok`. For a refinement, the names are `cs` and `cs.fairness`. Use `--property '<structural>'` (quoted for the shell) for the generated structural/type job. Repeat to select a union of properties. |
| `--engine NAME` | The engine: `tlc` runs TLC, `native` the native explicit engine (the default), `apalache` bounded or inductive Apalache, `symbolic` the symbolic engine (Z3), `parity` the TLC/native differential, and `parity-symbolic` the symbolic/Apalache differential. See [Parity-symbolic rules](check-options.md#parity-symbolic-rules). |
| `--workers N` | Native: expand each breadth-first level with `N` standard-library worker threads. The default is the number of available CPU cores. Counterexample traces for invariants remain shortest. `--engine tlc`: run TLC with `N` workers. The default is 1. |
| `--deterministic` | Native engine only (also `--engine parity`): keep counterexamples and state numbers repeatable across worker counts. The same command gives the same output in each run and at each count of workers. The promise holds only for a run that the clock does not stop. Off by default. After a run-time error the run finishes the work before the error's place in discovery order and counts nothing after it, so it can take as long as one worker would. See [Deterministic mode](check-options.md#deterministic-mode). |
| `--fingerprint` | Native searches already use fingerprints, so this flag remains for older scripts. You cannot combine it with `--exact` or `--simulate`. See [Fingerprint mode](check-options.md#fingerprint-mode). |
| `--exact` | Native searches, including those under `--engine parity`, can store and compare full states to avoid fingerprint collisions. This uses more memory and excludes `--fingerprint` and `--simulate`. |
| `--visited-shards N` | Advanced. Native engine only (also `--engine parity`): split the visited-state set into `N` shards, a power of two from 1 to 65536. The default is 1024. More shards mean less lock waiting with many workers, and fewer shards use less fixed memory. Most models check in the same time with any value, so leave it unset unless a profile shows lock waiting. |
| `--recent-states N` | Advanced. Native engine only (also `--engine parity`): the sweep threshold of the recent-state table, in entries, after the seen set moves to disk. See [Recent-state table](check-options.md#recent-state-table). |
| `--seen-filter-entries N` | Advanced, off by default. A filter of capacity `N` (positive) over the fingerprint files on disk, so that a definite No skips them. See [Seen filter on disk](check-options.md#seen-filter-on-disk). |
| `--seen-filter-direct` | Requires `--seen-filter-entries N`. When the disk filter answers No and the in-memory check also finds the state new, allow the worker to store it during expansion. The printed counterexample may be a different one of equal length, even with one worker. State numbers may also differ. With `--deterministic` or `--tlc-parity` it is an error. Off by default. `--exact` and `--simulate` reject this flag with `--seen-filter-entries`. |
| `--direct-io` | This advanced Linux option makes native searches, including those in `--engine parity`, use `O_DIRECT` for level files, join columns and fingerprint rows. On cf1s-folklore with 8 workers, the default page cache was 5% faster and spent 0.3 s waiting for I/O compared with 2.7 s for direct I/O. See [Direct I/O](check-options.md#direct-io). |
| `--disable-opt NAME` | Advanced. Turn off one optimization, to compare resource use or to work around a problem. Repeat it to turn off more than one. `NAME` is one of the [optimization names](check-options.md#optimization-names). `talia check --help` lists them too. A switch never changes an answer. See [Switch rules](check-options.md#switch-rules). |
| `--eviction-threshold RATIO` | Advanced. The share of the memory limit at which the native engine starts to move data to disk. Default 0.75, range 0.10 to 0.95. See [Eviction threshold](check-options.md#eviction-threshold). |
| `--optimize auto\|off` | Advanced. Chooses fingerprint settings automatically (`off` keeps fixed defaults). `auto` is the default. See [Optimize choices](check-options.md#optimize-choices). |
| `--memory-limit MB` | Set a positive memory budget in MB for the whole `talia check` run. The default budget is 3/4 of RAM. Native exploration starts moving data to disk at `--eviction-threshold`, by default 3/4 of that budget, and stops when resident memory exceeds the budget. See [Memory limit](check-options.md#memory-limit). |
| `--max-states N` | A positive state budget for the whole call, for exhaustive native checks (`--engine native` only, incompatible with `--simulate`). It counts states across all explored graphs and scenarios. A run that stops at the budget is incomplete. The stop is never a verdict. |
| `--max-millis N` | A positive time budget for the whole call, in milliseconds, with `--engine native`, `tlc`, `parity` or `symbolic`. It cannot go with `--simulate`. The deadline starts before loading and checking the model. See [Text report](#text-report) for what each engine reports at the deadline. |
| `--graph` | Return the completed native graph if its JSON is at most 3,000,000 bytes. Otherwise `graph_omitted` explains why. See [Graph output](check-options.md#graph-output). |
| `--graph-dir DIR` | With `--json`: write the completed native graph, of any size, to the graph folder `DIR` (`states.parquet`, `steps.parquet`, `meta.json`), and give `graph_dir` in the report in place of `graph`. Otherwise `graph_omitted` explains why. See [Graph output](check-options.md#graph-output). |
| `--no-source-text` | With `--json`: record the SHA-256 hash of each source file in the report's `sources`, in place of its text, so that the report does not hold the model's source. |
| `--stop-at-first` | Native engine only, opt in: stop after the first invariant/structural violation, reach witness, or disallowed deadlock in breadth-first order. The winning job keeps its shortest trace. It cannot go with `--simulate` or `--tlc-parity`. See [Stop at first](check-options.md#stop-at-first). |
| `--tlc-parity` | Native engine only: the first event in search order decides each job, as on TLC. This can change results, so it is not an [optimization switch](check-options.md#optimization-names). The flag rejects `--seen-filter-entries`. It cannot go with `--stop-at-first` or `--simulate`. See [TLC parity](check-options.md#tlc-parity). |
| `--no-view` | To debug a `view`, run any engine with this flag. The report notes that Talia ignored all spec views and gives the results for the underlying model. |
| `--instance-constraints` | Check the module constraint for each instance. TLC runs an extra check per scenario and spec, while Z3 and Apalache check up to `--length`. A violation produces a warning and trace without changing the verdict or exit code. With `--engine native`, a complete search always performs this check. |
| `--unverified-view` | Accept a result under a view that Talia cannot prove safe. Without this flag such a result fails the run. With it, the result matches by its verdict and keeps the mark `conditional on an unverified view` in the text and in the JSON (`view.accepted` is true). See [Spec constraints and views](semantics.md#spec-constraints-and-views). |
| `--strict-tla` | The TLA+ text evaluates each value where Talia evaluates it, so TLC reports a failure as native and Z3 do. Off by default. `--engine parity` always runs TLC on the strict text. `compile` accepts this flag too. See [Strict TLA+ text](check-options.md#strict-tla-text). |
| `--emitter-facts MODE` | Advanced. How the TLA+ text treats a check that a proof removes. `facts` puts each one back as an internal check and states the facts that the proofs use. A failure names the rule. `no-proofs` keeps every check. `off` is the default text. `compile` accepts this flag too. |
| `--simulate N` | Native engine only: sample `N` random behaviors instead of exploring the whole graph. Requires `--depth`. A pass is `NotViolatedInSimulation`, never `Holds`. See [Simulation](check-options.md#simulation). |
| `--depth D` | Simulation only: take at most `D` transitions in each sampled behavior. |
| `--seed S` | Simulation only (needs `--simulate` and `--depth`): use the unsigned integer seed `S` for reproducible action choices. Without it, Talia seeds from the current system time. |
| `--length N` | Apalache and symbolic bounded mode: the number of steps to check (default 10). A pass means no violation within `N` steps only. It does not limit `--inductive`. See [Bounded length](check-options.md#bounded-length). |
| `--inductive NAME` | Apalache and native symbolic engines: prove the one invariant `NAME` by induction. A proof reports `inductive: proved`, and a failed step reports a counterexample to induction (CTI) as `not inductive`. The flag cannot go with `--property`. See [Inductive check](check-options.md#inductive-check). |
| `--save-smt <directory>` | Native symbolic engines only: create the directory if needed and retain one replayable SMT-LIB 2 transcript per selected job. Talia replaces existing files with the same job names. |
| `--engine-log FILE` | Write the events of the run to `FILE` as JSON lines, schema `talia-engine-log-v1`. Talia writes the file line by line, so a killed run keeps the lines before the kill. The log changes no report, verdict or exit code. See [Engine log](check-options.md#engine-log). |
| `--engine-log-counters` | Needs `--engine-log`. Add the events `encode`, `checks` and `action_cache`: the time of state encoding, the skipped and evaluated checks, and the hits of the action cache. With `--deterministic` or `--tlc-parity` also `stop_counts`: the totals of the stop events. These counters slow the search, so the times in such a log are not those of a plain run. A build with the cargo feature `phase-trace` also writes the spans of the phases of the worker search. |
| `--json` | Write one `talia-check-v1` JSON object instead of the human report. |
| `--no-save` | Do not save the completed report to the local run cache (`TALIA_RUN_CACHE_DIR`, `$XDG_CACHE_HOME/talia/runs` or `~/.cache/talia/runs`) that `talia serve` reads automatically when `--report` is omitted. |
| `--color <when>` | `auto` (default), `always` or `never`. Colors the text report. `auto` colors only on a terminal, and it is off when `NO_COLOR` is set to a non-empty value or when `TERM` is `dumb`. `always` overrides both. JSON never has color. |
| `--timeout <seconds>` | Positive timeout, default 60 seconds. Native explicit exploration: the timeout is per search, not per run. Each scenario's search starts its own clock. TLC and Apalache apply the timeout to the checker process. The symbolic engine applies it to each job. See [Timeouts by engine](check-options.md#timeouts-by-engine). |
| `--no-assumption-check` | Skip the extra runs that identify which fairness conjuncts a passing temporal property depends on. Above 200000 states Talia skips them anyway, with a note. |
| `--no-fold-constant-eventually` | As for `compile`: emit constant-level `eventually { P }` as `<>P` instead of the equivalent `P` (a workaround for TLC 2.19). This also applies to fairness-assumption dependency reruns. |
| `--no-simplify-temporal-negation` | As for `compile`: keep double negations and negated temporal duals in the TLA+ text. |
| `--profile <file>` | As with `compile`, write a `talia-profile-v1` JSON profile of each phase. Before a last-resort memory exit, Talia records `"stopped": "last-resort memory exit"` and lists unfinished phases in `open_phases` with their elapsed times in `open_ns`. If another thread holds the profile for more than 250 ms or the write fails, Talia reports the problem on stderr and produces no profile. |
| `--emitter-log <file>` | As for `compile`: write each rewrite of the TLA+ emitter to the file as JSON lines (`talia-emitter-log-v1`). |
| `--certify-translation` | Require and Lean-check the complete scalar certificate before backend compilation or model checking begins. `check` keeps no certificate directory. |
| `--certify` | Check each supported finite trace of the report (counterexamples, witnesses, deadlocks, and CTIs) with the Lean checker `talia-ref` (next to `talia`, or `TALIA_REF_BIN`), once per run, under `--timeout`. See [Trace certificate](check-options.md#trace-certificate) and [known limits](known-limits.md#experimental-tla-import-and-lean-certificates). |

### Selection and exit status

The model determines which jobs exist. A spec that says `check p, q` plans jobs only for those
properties. The `run` and `expect` clauses retain their meaning in the model and never become
command-line filters.

The CLI narrows the planned list before starting any engine, including native simulation and
fairness assumption-dependency reruns. A job must match both the scenario and property filters.
Within either filter, any of the repeated values can match. A filter never changes an
expectation, and `--property` cannot restore an omitted property.

The report also shows how the engine applied
[constraints and views](semantics.md#spec-constraints-and-views). In the following excerpt, the
first two lines are alternative reports for the same constraint.

- Native, including `--engine parity`, counts the states it stopped expanding
  (`412 states not expanded`). TLC reports `applied (TLC does not count the states it stops)`.
- Apalache and Z3 report `not applied` for a view. Native and TLC print one line per view using
  one of the last two forms.

```report excerpt
constraint counters_bounded: 412 states not expanded
constraint counters_bounded: applied (TLC does not count the states it stops)
view ledger_view: not applied (bounded search does not merge states)
view shown (spec with_view): proved safe
view v is not proved safe: action c reads y, which view v hides (view_multi.tal:21); the results of spec main under it are conditional
```

An unknown selected name exits 2, suggests a close name when available, and
lists all valid names of that kind. A valid combination that selects zero jobs
also exits 2.

Each name given with `--property` must have a job in the selected scenarios. A
property that the spec's `check` list leaves out, or one whose jobs are in a
scenario you did not select, stops the run with exit status 2, and no job
runs. Add the property to the `check` list, or select its scenario. The
message names the reason and lists the properties that have a job:

```text
property "i2" has no job to run: no spec of the selection checks it; properties with a job: <structural>, i1
```

For a property of another scenario, the reason is `its jobs are in another
scenario than the selected ones`.

When `--property` narrows the run, the text report starts with
`checking 1 of 3 properties (--property safe)`. It does not list or trace the
jobs that were not selected. The JSON report keeps every job and its
`selection` object.

The exit status of `check`:

- **Exit 0**: every selected job matched its authored or default expectation (or is a bounded job with no violation and `matched: null`), and on the default native
  path the search did not stop.
  - The report gives unselected jobs as `NotChecked` with `reason: "not selected"` for coverage,
    but they do not affect the exit status.
  - A bounded run with no violation (`bounded to length N: no violation`) exits 0 against
    `expect Holds` or `expect Unreachable`. It proves nothing beyond `N` steps.
  - Under `--tlc-parity` and on TLC, a job decided before a timeout can exit 0.
- **Exit 1**: at least one selected job did not match, including a recoverable checker
  discovery/start failure, checker crash, or timeout that can be represented in the report.
  - Other reported `ToolError`, `Timeout`, `NotChecked`, and `NotViolatedInSimulation` outcomes do
    not count as matches.
  - The default native search never exits 0 if a budget, timeout, memory limit or runtime error
    stops it, even when every job matched. Results found before the stop stay, and
    the report shows the error or the stop beside them. The JSON report's `stopped` field names a
    stop.
  - A bounded run that finds no expected counterexample, witness or deadlock within `N` steps
    exits 1.
  - A result under a view that Talia cannot prove safe is conditional and does not match, unless
    the run has `--unverified-view`.
  - Missing Java, an invalid TLC jar, a missing Apalache executable, and checker process-start
    failures are `ToolError` results and exit 1.
  - Under `--certify`, a trace that the Lean checker rejects makes its job `ToolError` (exit 1). A
    checker that fails, or that is not bound to the model files, keeps the verdict and exits 1.
- **Exit 2** is reserved for argument, source, compile, or I/O errors that stop the checking
  pipeline before it can produce the requested report, or an I/O failure while writing `--graph-dir`
  files after the check prints its report. Under `--certify`, a missing checker, or one
  of another output format, exits 2 before the search.
- **Exit 130**: Ctrl-C and SIGTERM exit 130 after printing a partial report on every engine.
  - The interrupted job is `ToolError`, later jobs are `NotChecked`, and neither outcome can
    satisfy an `expect` clause.
  - The native engine explores one state graph per scenario, so every job of an interrupted or
    later scenario is `ToolError` with "native exploration interrupted by Ctrl-C", except a job
    that reads no liveness fact, of a search that was complete (it keeps its result).
  - The symbolic engine interrupts its Z3 search and reports "Z3 check interrupted by Ctrl-C".
  - After SIGTERM each of these texts says `SIGTERM` in place of `Ctrl-C`.
  - The interrupted results carry `reason: "interrupted"`. A kept complete safety result has no
    interruption reason.

For `check`, as for `compile`, `validate`, `view`, and `serve`, `--` ends option
parsing so filenames beginning with `-` can be passed literally.

### Text report

The header gives a static bound on the number of possible state values. A finite bound can be
much larger than the number of states reachable from `init`. In text, the bound appears as
`at most N states` or `unbounded (state: type)`. In JSON, `bound` uses the
[`talia-bound-v1` format](report-format.md).

If exploration stops early, use the stop reason to interpret each job and the exit status.

| Stop | Engines | A job that it stops | Exit status |
| --- | --- | --- | --- |
| `--max-states N` | exhaustive `--engine native` | `NotChecked` with an `incomplete` object; later jobs `NotRun` | not 0; under `--tlc-parity`, 0 when all selected jobs match |
| `--max-millis N` | `--engine native`, `tlc`, `parity` and `symbolic`; not simulation | native: `Timeout` or `NotChecked` with `incomplete`; TLC and symbolic: `Timeout` | not 0. A search that had explored every reachable state keeps its result |
| Ctrl-C or SIGTERM | every engine | `ToolError` (reason `interrupted`). Later jobs `NotChecked`. A job that reads no liveness fact of a finished search keeps its result | 130 |
| Memory stop | native; Z3 inside a symbolic job | native: `ToolError` (`memory limit`); Z3: `Timeout`. A job that reads no liveness fact of a finished search keeps its result | from the reported results |

The budgets apply across all selected scenarios and graphs. Both options
require positive values. Without them, the command has no overall state or
time budget. Each checker's `--timeout` and the memory limit still apply.

With `--engine symbolic`, the deadline stops SMT text building or interrupts a
Z3 search. Jobs that do not have a result report `Timeout`. Z3 might not
respond to an interrupt while it reads SMT text.

With `--engine tlc`, `--max-millis` covers all TLC jobs of the call. Each TLC
process stops at the earlier of its `--timeout` and the deadline. A job that
reaches the deadline is a `Timeout`, not an incomplete stop.

With `--engine parity`, `--max-millis` is one deadline for the TLC leg and the native leg together. The TLC jobs stop as above, and the native leg stops at its budget (`NotChecked` with `incomplete`, then `NotRun`). Without `--max-millis`, `--timeout` applies per TLC job and per native scenario search, so a model with many scenarios or TLC jobs can run for many timeouts.

When the native search runs out of budget, look for `stopped` at the top of
the JSON report. It names the cause, for example `"the state budget"`.
Read each job according to how far it got.

| Job | JSON result | What you can recover |
| --- | --- | --- |
| Already decided | Original `actual` and `matched` | A counterexample or witness keeps its trace and its own `expect` comparison. |
| Incomplete | `actual: "NotChecked"`, `matched: null` | The `incomplete` object gives the budget name and cumulative counts. There is no verdict or trace. |
| Hasn't started | `actual: "NotRun"`, `matched: null` | The search never reached this job. |

A state-budget stop normally fails the command, even when all decided jobs match.
The text report includes these lines.

```text
stopped at N states (incomplete)
The search stopped at the state budget; the run does not pass.
```

With `--tlc-parity`, the final line reads `The search stopped at the state budget.`
The command exits 0 if all selected jobs match their expectations.

A `--max-millis` deadline can arrive after the native engine has explored every
reachable state. In that case the completed result determines the exit status,
including 0 for a matched `Holds`. If states remain, the job reports `Timeout`
or an incomplete result.

Ctrl-C and SIGTERM always give exit status 130. If the signal arrives after
exploration, even during liveness writes or just before reporting, the result
depends on whether the job still needs liveness data.

- Invariants, reachability checks, step properties and refinements without
  fairness keep their results.
- Temporal properties and refinements with fairness report `ToolError` with
  reason `interrupted`.

A memory stop also keeps the result for a job that reads no liveness fact if
the native search had finished before the stop. If Talia cannot rebuild a trace
within the memory limit, the job has `ToolError` with reason `memory limit`.
The report names the memory stop and shows which jobs it left undecided. The
exit status follows the reported results: 1 if a job remains undecided, or 0
if all results match. If the memory limit forces the process to exit before it
can finish the report, Talia prints a short memory-stop report instead.

`--graph` uses the graph from the check itself and does not start another search.
Talia joins the graphs of multiple explorations with separate numeric IDs. The
[report format](report-format.md) describes the fields and omission reasons.
[wasm.md](wasm.md) describes the browser API of the wasm build.

Without `--json`, `talia check` prints one header per spec and scenario, then
one line per result with its source location:

```report excerpt
at most 8 states
approvals.tal, spec main: 4 states, 5 transitions (native)
✓ types and ranges hold                           approvals.tal:42
✓ only_eligible_reviewers_approve holds           approvals.tal:65
✓ everyone_eligible_has_approved is reachable     approvals.tal:69
  0 init (approvals.tal:42)
     approvals: {}
  1 approve(Bo) (approvals.tal:46)
     approvals: {} → {Bo}
  2 approve(Cy) (approvals.tal:46)
     approvals: {Bo} → {Bo, Cy}
  trace replayed: state 0 is an initial state, the 2 steps are steps of the model, and the last state reaches everyone_eligible_has_approved
```

The first line gives the static bound. Below each trace, `trace replayed:` lists what the
replay confirmed. The full report ends with a fingerprint note, omitted here. Piping the
output removes escape codes but preserves every mark and its meaning.

1. When a result matches its expectation, the report prints only the outcome (`holds`,
   `is reachable`, `is unreachable`, `has a counterexample` or `reaches a deadlock`).
   A mismatch shows both values, as in `✗ safe: expected Holds, got Counterexample`.
2. Each spec and scenario has its own header. If the model declares no scenario, the
   header names only the spec. Summary lines such as `engines disagree:` identify the
   relevant specs and scenarios.
3. The generated structural job reads `types and ranges`. The JSON report and
   `--property '<structural>'` keep `<structural>`.
4. A line `checking 1 of 3 properties (--property safe)` opens the report only
   when `--property` narrows the run.
5. The header shows state counts once per spec and scenario. With `--engine parity`, matching
   counts appear together (`4 states, 5 transitions (tlc and native agree)`). If counts differ,
   the header lists each engine separately. If an engine omits a count, as TLC does for
   transitions, the header uses the count from the engines that supply it when they agree.
   A job whose count differs from its engine's header gets a separate count line. This can
   happen when TLC stops at a violation.
6. When engines agree on the outcome, the report prints one result and prefers the native
   details. If their traces differ, the first line of the chosen trace names its engine.
   A disagreement puts all verdicts on one line, as in `✗ safe: tlc Counterexample, native Holds`.
   A result from just one engine keeps its engine suffix.
7. The native report groups a disallowed deadlock and its trace under one
   header. A structural job that didn't expect the deadlock has no separate
   line. Other jobs keep any result the search already found. The table
   below shows the messages for each case, including TLC's reporting rules.
8. Under a temporal property that was not checked, a hint can say what it does
   without the deadlock: ``With `allow Deadlock`, this property holds.`` or
   ``With `allow Deadlock`, this property has a counterexample.`` The hint never
   changes `actual` or the exit code. It does not run under `--tlc-parity`, on TLC,
   or after an incomplete search.
9. On the default native path, a job that keeps its result after a timeout or a
   runtime error says so:
   `✗ small: expected Counterexample, got Counterexample, and the search stopped`,
   or `no failure in 7 states before the search stopped`. The job fails even when
   the two outcomes are the same.

Rules 7 to 9 at a glance:

| Case | What the text report prints |
| --- | --- |
| A deadlock that is not allowed (default native path) | `✗ deadlock: no action is enabled in the last state`, one trace, then "If this stop is correct, add `allow Deadlock` to the spec." |
| A deadlock that each job that reports it expected | The mark `•`, and no "If this stop is correct" line |
| A job with no failure before the deadlock | "no failure in 7 states, but the deadlock blocks a pass" |
| A job with no witness before the deadlock | "no witness in 7 states, but the deadlock blocks a result" |
| A job that the deadlock left unchecked | "not checked because of the deadlock" |
| A job with its own result | That result, for example `✗ fails_deep has a counterexample` |
| A deadlock under TLC rules (`--engine tlc`, `--tlc-parity`, `--engine parity`) | "✗ safe: expected Holds, got Deadlock" |
| A temporal property not checked because of the deadlock | A hint: ``With `allow Deadlock`, this property holds.`` or ``With `allow Deadlock`, this property has a counterexample.`` |
| A job that keeps its result after a timeout or a runtime error | `✗ small: expected Counterexample, got Counterexample, and the search stopped`, or `no failure in 7 states before the search stopped` |

For example, an agreeing `--engine parity` report names both engines in its header and
shows the native trace (`talia check --engine parity approvals.tal`, the note on
fingerprints left out):

```report excerpt
at most 8 states
approvals.tal, spec main: 4 states, 5 transitions (tlc and native agree)
✓ types and ranges hold                           approvals.tal:42
✓ only_eligible_reviewers_approve holds           approvals.tal:65
✓ everyone_eligible_has_approved is reachable     approvals.tal:69
  0 init (approvals.tal:42)
     approvals: {}
  1 approve(Bo) (approvals.tal:46)
     approvals: {} → {Bo}
  2 approve(Cy) (approvals.tal:46)
     approvals: {Bo} → {Bo, Cy}
  trace replayed: state 0 is an initial state, the 2 steps are steps of the model, and the last state reaches everyone_eligible_has_approved
```

A deadlock that is not allowed, with its trace in the block:

```report excerpt
at most 2 states
deadlock.tal, spec main: 2 states, 1 transition (native)
✗ deadlock: no action is enabled in the last state
  0 init (deadlock.tal:7)
     phase: Waiting
  1 finish (deadlock.tal:9)
     phase: Waiting → Done
  trace replayed: state 0 is an initial state, 1 step is a step of the model, and the last state has no step
  If this stop is correct, add `allow Deadlock` to the spec.
✗ valid_phase: no failure in 2 states, but the deadlock blocks a pass     deadlock.tal:16
```

A selection over several scenarios:

```report excerpt
checking 1 of 4 properties (--property consistent_progress)
simple-execution.tal, spec main, scenario two_workers: 13 states, 17 transitions (native)
✓ consistent_progress holds     simple.tal:86
simple-execution.tal, spec main, scenario three_workers: 51 states, 85 transitions (native)
✓ consistent_progress holds     simple.tal:86
simple-execution.tal, spec main, scenario five_workers: 723 states, 1,841 transitions (native)
✓ consistent_progress holds     simple.tal:86
```

Lines under a result give its trace, `symmetry:`, `diagnosis:`, the fairness it
depends on, notes and errors.

A fairness line names a fairness clause the result needs, what that clause covers and where it is:

```report excerpt
holds only because of fair worker_progress (fair to the action as a whole), model.tal:10
```

The middle part is `fair to each id separately` for an action with parameters, `fair to the action
as a whole` (or `the branch`) for one without, and `fair to this one instance only` for
`fair serve(0)`.

A temporal property that Talia finds always true from its text, such as a quantifier over an empty
set (`all p in 1..0 { always { x } }`), adds this line:

```text
always true: holds whatever the model does, so it checks nothing
```

Talia does not find every such property: `always { True }` holds and has no such line.

The text report of a native search ends with a note that starts with `fingerprint mode:`. In short, the note gives a hash-collision estimate, not a guarantee, so if you need certainty, run with `--exact`.

- The four to six lines correspond to the JSON [warning](report-format.md#warnings)
  `fingerprint_collision`. The default native search keeps a 128-bit fingerprint of each seen state, not the state.
- For a fixed set of keys of the sizes observed in this run, `at most N` estimates the chance that
  two distinct seen keys collide. It is not a bound on the chance that the run missed a state or gave a wrong verdict or trace.
- Extra lines: a line is added when the model has a `constraint` (the calculation does not cover the raw fingerprint cache for state constraints) and when the search did not finish. The last line says that `--exact` compares full states.

```text
fingerprint mode: observed-size reference calculation at most 2 in 10^37 (6 stored rows including stopped rows; longest observed seen key: 3 bytes; 4 POLYVAL blocks per pair)
  This calculation applies only to a fixed, key-independent set of distinct seen keys within these dimensions, with two independent uniform POLYVAL keys. Talia uses fixed public keys.
A collision can hide a candidate before it is stored. This number does not bound the chance that this run missed a state or returned a wrong verdict or trace.
Raw replay comparisons, including the 64-bit spill check when used, are not covered. --exact compares full states
```

When the note appears:

- It comes only from a native search: `--engine native`, and the native leg of `--engine parity`. It shows after a result with exit code 0 and after one with exit code 1.
- Talia omits the fingerprint note with `--exact` or `--simulate` and whenever it automatically
  keeps full states for a temporal property, a refinement with fairness or a view it cannot prove
  safe.
- `--exact` is the flag that turns it off for a run that would show it.

For detailed rules on individual flags, deterministic mode, engine budgets and
timeouts, memory limits and disk spill, optimization switches (`--disable-opt`,
`--optimize`), simulation, bounded length, and trace certificates, see
[Check options and tuning](check-options.md).

## Eval

```sh
talia eval [OPTIONS] <ENTRY> '<EXPRESSION>'
```

`eval` loads and checks the same project and transitive `use` graph as `check`,
then evaluates one constant-level expression with the native evaluator. You can
qualify imported public names, for example `lib.answer`. The result uses the
same Talia value syntax as trace values.

The expression may use constants, parameters, pure functions, enum and record constructors,
collections, and qualified names from loaded modules. It cannot read state, use a prime, or use an
action. There are no parameter defaults.

`--scenario <name>` supplies that scenario's parameter bindings. Without it,
the command applies `check`'s ordinary unfiltered scenario selection. If the
expression has different values in selected scenarios, the command exits 2 and
lists every scenario's value, followed by `pick one with --scenario`.
An unbound parameter error names the parameter and the scenarios that bind it.
State reads, primed values, and actions are not constant expressions and exit 2
with a source location in `<eval>`.

For example, with the `simple` model of the public examples, whose `workers` is `0..worker_count - 1`:

```sh
talia eval --scenario two_workers simple-execution.tal 'workers'
# {0, 1}
talia eval simple-execution.tal 'workers'
# two_workers: {0, 1}, three_workers: {0, 1, 2}, five_workers: {0, 1, 2, 3, 4}; pick one with --scenario
```

`--json` writes one object with a report-encoded `value` and a Talia type string:

```json
{"value":{"set":[1,2]},"type":"Set(Int)"}
```

## Init

```sh
talia init [DIRECTORY]
```

Before writing anything, `init` checks every target and refuses to overwrite
existing files. It creates a starter `model.tal` and a `talia.toml` manifest.
Outside a Git worktree, it also runs `git init` and creates `.gitignore`.

The manifest's `[project]` table contains `name` and `minimum-talia-version`.
Talia rejects unknown keys and refuses to load a project that requires a newer version.

## Git dependencies

```sh
talia add <git-url>[@<version>]
talia tidy
```

Starting in the current directory, `add` searches upward for the nearest `talia.toml`.
It records the dependency under the project name in the dependency's own manifest.
Fetching uses your `git` command, so your usual credentials and host settings
also work for private repositories.

For `<version>`, supply an exact semver tag with an optional leading `v`, or
a hexadecimal commit hash of 7 to 40 digits. Omit the version to select the
highest semver tag.

`tidy` removes direct dependencies not named by any project `use`, resolves the
remaining transitive graph with minimal version selection, and rewrites
`talia.lock`. It never guesses a repository or adds a dependency. For example,
`use zseq/rotate` without a resolved `zseq` reports
`zseq is not a dependency; run talia add <git-url>`.

The root project may import only the dependencies listed in its own
`[dependencies]` table. A package may import its own declared transitive
dependencies, but their presence in `talia.lock` does not make them direct
dependencies of the root project. The error for such an import names the package that
introduced it and gives the locked Git URL to pass to `talia add`.

Both commands populate the cache at `$XDG_CACHE_HOME/talia`, or
`$HOME/.cache/talia` when `XDG_CACHE_HOME` is unset. `talia check`,
`talia compile`, and the LSP fetch an exact locked commit when its verified
content is missing from that cache. They never select or change a version. An
offline fetch error names the dependency and commit. A dependency name may not
clash with a top-level project directory. Cache extraction rejects absolute
paths, `.` or `..` path segments, unsupported Git tree entries, and symlinks
that escape their package cache directory.

### `talia.toml`

Each dependency is an inline table of one fixed shape:

```toml
[project]
name = "orders"
minimum-talia-version = "0.7.0"

[dependencies]
zseq = { git = "https://example.com/specs/zseq.git", version = "v1.2.0" }
```

Each dependency key must equal the `name` in that repository's own
`talia.toml`. After `add`, the `version` is always explicit. `add` normalizes a
commit request to the full commit hash. Transitive dependencies use the same table
in their manifests. For one package name, minimal version selection chooses the
highest semver requested anywhere in the graph. Talia rejects different Git URLs,
different commit hashes, or a mixture of a commit and semver request for one name
as incompatible.

`add` and `tidy` edit this table with `toml_edit`, and keep comments, whitespace,
quote style, and the order of unrelated keys. New dependency entries use the
inline-table shape above.

### `talia.lock`

The lock file is deterministic JSON with format version 1:

```json
{
  "version": 1,
  "packages": [
    {
      "name": "zseq",
      "git": "https://example.com/specs/zseq.git",
      "version": "v1.2.0",
      "commit": "0123456789abcdef0123456789abcdef01234567",
      "content_hash": "9f4c..."
    }
  ]
}
```

Packages are sorted by name. `commit` pins Git identity and `content_hash` is a
SHA-256 over sorted paths, entry kinds, and contents. When Talia loads a package, it
verifies the cached content against that hash. If the manifest and lock disagree, run `talia tidy`.
The wasm build never invokes Git or reads the cache. Its file-map provider
receives project files under their root-relative keys and resolved dependency
files under `@deps/<package>/<root-relative-path>`, including
`@deps/<package>/talia.toml`.

## Format

```sh
talia fmt [OPTIONS] [PATH]...
```

With one file and no mode flag, `fmt` writes formatted source to standard output.
With no path, it reads standard input. `fmt` searches directories recursively for
`.tal` files.

| Flag | Meaning |
| --- | --- |
| `--check` | Print files that need formatting and return 1 when any differ. It does not write files. |
| `--write` | Atomically rewrite changed files. It refuses symlink inputs. |
| `--` | Treat all following arguments as paths, even when they begin with `-`. |

`--check` and `--write` are mutually exclusive, and multiple inputs require one of
those modes. Every input must parse, or `fmt` prints the parser diagnostic,
writes nothing, and exits 2. It aligns operators without
changing tokens and refuses any result that would parse to different
declarations.

## View

```sh
talia view [OPTIONS] <ENTRY>
talia view [OPTIONS] --json <ENTRY>
talia view [OPTIONS] --out <FILE> <ENTRY>
talia view --graph [--scenario S] [--property P] [--max-states N] [--json] <ENTRY>
```

Without `--out`, `view` prints a text description of the model. It includes state machines, a
card for each action, the flow of messages between actions and the state each property reads.
Each `when` or `else` branch has its own edge showing the changes it makes.

The types of the state variables determine which machines appear.

- A state whose type is an enum, or a map whose values are an enum, is a machine of its variants (kind `enum`).
- Without an enum state or map of enums, `view` draws sum types and maps of
  sum types first, then Boolean states and maps of Booleans. Each group follows
  declaration order.

A `tags` machine groups all values of a constructor into one node. For example,
`Option` has nodes `Some` and `None`. A `bool` machine has nodes `False` and `True`.
A single-constructor record has no machine, even if a field holds an option.

The guards determine where an edge starts. The write determines where it ends.

| Source code | What the diagram shows |
| --- | --- |
| `s == None` or `s == Some(c)` | The matching constructor as source |
| `s != None` | Every other constructor as source |
| `flag` or `!flag` | The corresponding Boolean source |
| Other guards, including `match` and `s != Some(c)` | Source `any` |
| Constructor or Boolean write, such as `holder' = Some(c)` | The constructor (`Some`) or Boolean literal as target |
| `if` or `match` in a write | One target per arm |
| Variable, call or expression such as `!flag` in a write | A computed target |

You can combine recognized guards with `&&` and `||`.

For maps, the guard must describe the key being written. Compare the edges
inferred from the same guard.

```text
require s[a] == X

s'[a] = Y       X ──────▶ Y
s'[b] = Y     any ──────▶ Y
```

The viewer can match keys by name, by constant value or by identical
expressions built from those names and values. It recognizes constants,
bound names and parameters, even across a call to another action.

A guard on one key cannot supply a source for a whole-map write. For an enum
machine, a guard on every key can do so, as in `all k in D { s[k] == X }`.

The same key rule applies to values in all machine kinds. Writing `s'[a] = s[a]`
keeps the value, while `s'[a] = s[b]` gives a computed value.

- A `next` block directly in `step` has its own path. Both the diagram and
  `talia check --graph` label those edges `step`.
- Every path that writes the variable has an edge. If `view` can't interpret a
  guard or value, it shows `any` or a computed target. The diagram comes from
  source code, so an edge can be unreachable at runtime.

Text and HTML explain this distinction for `tags` and `bool` machines.
If no action writes one of these machines, both formats show its name on a
single line. Use `--full` to include the machine in text. The `--json` output
always lists every machine.

How to read the drawing: `Δ` marks the writes of a step (the delta). In
`any ──timeout──┬─[guard]─▶ target`, the action `timeout` leaves any value of the machine, and `┬`
splits it into one edge for each `when`/`else` branch, with the guard in brackets.

```text
State machines
  phase: Phase    initial Waiting
    any ──timeout──┬─[retries < max_retries]─▶ Idle or unchanged    Δ phase' = Idle  if pending' == 0
                   └─[else]──────────────────▶ Failed               Δ phase' = Failed

Actions
  phase2b(acceptor)
  ├─ takes    Accept(ballot, value) from messages
  ├─ requires ballot >= max_ballot[acceptor]
  ├─ Δ        max_ballot'[acceptor]       = ballot
  │           max_voted_ballot'[acceptor] = ballot
  │           max_value'[acceptor]        = value
  │           messages'                   adds Accepted(acceptor, ballot, value)
  └─ reads    max_ballot, messages

  timeout
  ├─ [retries < max_retries]
  │  └─ Δ        retries' = retries + 1
  │              pending' = pending - 1
  │              phase'   = Idle  if pending' == 0
  │              rounds'  = rounds + 1  via finish_round
  ├─ [else]
  │  └─ Δ        phase' = Failed
  └─ reads    pending, phase, retries, rounds

Message flow
  through messages
    phase1a ─Prepare→ phase1b ─Promise→ phase2a ─Accept→ phase2b ─Accepted→
```

- On a state machine, an edge shows only what happens to that machine's
  variable: `Δ phase' = Failed`. The target is the written constant, or the
  written expression when it is short (`▶ value`), otherwise `(computed)`.
- With `--full`, a state-machine edge shows the whole delta of its `next`
  block instead:

  ```text
      any ──timeout──┬─[retries < max_retries]─▶ Idle or unchanged    Δ retries' pending'
                     │                                                Δ phase' = Idle  if pending' == 0
                     │                                                Δ rounds'  via finish_round
                     └─[else]──────────────────▶ Failed               Δ phase'
  ```
- An action card starts with `choose` bindings. A pattern appears as
  `Ctor(fields) from set` and a simple binding as `x in set`. The card then
  lists each `require`, the writes marked `Δ` and aligned on `=`, and the
  state the action reads.

  Each `when` or `else` guard has its own branch. For set additions the card
  shortens `s' = s union {e}` to `s' adds e`.

  - A row longer than 100 columns wraps a constructor, record or call one
    argument per line, with `)` on its own line.
  - At most 6 arguments show, then `… N more`.

  ```text
  │           messages'             adds Promise(
  │                                   acceptor,
  │                                   ballot,
  │                                   max_voted_ballot: max_voted_ballot[acceptor],
  │                                   max_value: max_value[acceptor],
  │                                 )
  ```

  `view` cuts any other expression that does not fit with `…`, and the full text stays
  in the source.
- `via name` marks writes made by the update `name`.
- `x' = v  if c` is an `if` inside `next`.
- A map state is drawn once, with its keys listed, because every key follows
  the same machine.
- If every transition computes a value without naming a destination state, the action card already
  shows everything the machine would show (`any ──action──▶ value`). The text view prints one line
  instead (`max_value: any → value only, hidden; --full shows it`).
  `--full` draws it.
- Message flow comes from constructor patterns in binders (`choose Accept(..) in
  messages` reads `Accept`) and constructors written into state (`messages' =
  messages union {Accepted(..)}` sends `Accepted`). An action that reads a
  message it also sends is not drawn as an arrow to itself. A message that no
  action reads says which properties read it (`Accepted is read only by
  properties Agreement, Inv`), or that nothing does.

With `--json`, `view` prints one [`talia-view-v1`](report-format.md#talia-view-v1-json) object:
the same model as the text, as data. Each machine has a `kind`: `enum`, `tags` or `bool`. The JSON lists every
machine. It has no cap.

With `--out`, `view` writes a self-contained HTML state diagram, or an action
data-flow view when no state machine can be inferred. The page embeds the
`talia-view-v1` object in `<script type=application/json id=talia-view>`.

| Flag | Meaning |
| --- | --- |
| `--out <file.html>` | The HTML destination. `view` creates parent directories. Without it, text goes to standard output. |
| `--scenario <NAME>` | Resolve parameter-dependent map keys from one scenario. Without it, those maps use a generic per-key lane. Required with `--graph` when the model has more than one scenario. |
| `--watch` | Poll the inputs and regenerate the output after a change. Needs `--out`. Parse/check failures become an HTML error view while watching. |
| `--full` | Text output only: state-machine edges show the whole delta of the edge, not only the writes to that machine's variable, and machines that only take computed values are drawn. Rejected with `--out`. |
| `--json` | Print one `talia-view-v1` JSON object instead of the text view. Rejected with `--out`, `--watch` and `--full`. |
| `--graph` | Explore the reachable states of one scenario with the native engine and include them in the text view or the `graph` field of `--json`. Rejected with `--out`, `--watch`, and `--full`. |
| `--property <NAME>` | With `--graph`: highlight only this `invariant` or `reach` property. Repeat to select a union. |
| `--max-states <N>` | With `--graph`: stop with an error above this many distinct states (default 200). |
| `--` | Treat the following entry path literally when it begins with `-`. Put `--out`, `--scenario` and `--watch` before this marker. |

### State graph

Use `view --graph` with small parameter values to explore one scenario on the
native engine. The graph appears in the text view or, with `--json`, in the
`graph` field of [`talia-view-v1`](report-format.md#graph).

Nodes show state values in Talia syntax. Edges show actions and their arguments.
By default the viewer checks every applicable property. Pass `--property` to
select which ones to mark.

| Mark | Where to look |
| --- | --- |
| Initial state | Starting nodes |
| State invariant violation | Each node where the invariant fails |
| `reach` witness | Each node satisfying the goal |
| Step invariant violation | Each changing edge that breaks the rule |
| `deadlock` | A node with no successor |

If the model has several scenarios, select one with `--scenario`. The default
limit is 200 distinct states. Set `--max-states N` to change it. If the graph
exceeds the limit, the command prints no partial graph and reports the count
it reached.

```text
state graph exceeds --max-states 200: at least 201 states are reachable in main
```

The graph lists concrete states without applying `symmetric`, `view` or
constraints. Compare its count with a complete, unreduced `talia check --engine native`
on the same scenario. A reduced check counts orbits or classes instead.

HTML does not display the graph. You cannot combine `--graph` with `--out`,
`--watch` or `--full`.

In this example the graph marks the initial state and the state that violates
the invariant.

```text
State graph, scenario main: 2 states, 2 labelled transitions (2 distinct state pairs)
  invariant not_solved: marks violating states
  s0: big = 0, small = 0    [initial]
      ──fill_small──▶ s1
  s1: big = 0, small = 3    [violates not_solved]
      ──empty_small──▶ s0
```

## Serve

```sh
talia serve [OPTIONS] <ENTRY>
```

`serve` starts the workbench on `127.0.0.1`, or on the address that `--host`
names. Its full checks use the native engine unless `--engine tlc` runs them on TLC,
but previews on save always use the native engine. `--port <N>` selects a
port from 1 through 65535, with the default 4870. The server listens on one address
only, reloads every transitive imported file, and also accepts MCP JSON-RPC 2.0
requests at `POST /mcp` so an agent can attach to an already-running workbench.
Use `--` before an entry path beginning with `-`.

| Flag | Meaning |
| --- | --- |
| `--port <N>` | Local HTTP port, default 4870. When the port is in use, Talia tries the next nine ports. |
| `--host <ADDR>` | The address to listen on, default `127.0.0.1`: one address of this machine, or `localhost`. The workbench has no login. See [Listening on another address](#listening-on-another-address). |
| `--engine native\|tlc` | Engine for full checks. |
| `--experimental tla-import` | Accepted, but `serve` reads only a `.tal` file. With a `.tla` entry, `serve` stops with exit 2 and prints the `talia import --experimental tla-import` command that writes the `.tal` file. With a `.tal` entry, this flag is an error. |
| `--timeout <SECONDS>` | Time limit of a full check that the page starts, default 60. |
| `--memory-limit <MB>` | Memory budget in MB of each native full check, as `talia check --memory-limit` takes it. |
| `--report <FILE>` | Open the page with the result in `FILE`, with no new search. `FILE` is the output of `talia check --json` (optionally with `--graph` or `--graph-dir`) for the same model. `serve` checks the report's `sources` record against the loaded files. See [Kept results and saved reports](#kept-results-and-saved-reports). |

### Listening on another address

`--host` chooses the one address that the workbench listens on. Keep the loopback default unless
another machine must reach the page, because the workbench has no login.

Which addresses `--host` accepts:

- An IPv4 or IPv6 address of this machine (IPv6 with or without brackets), or `localhost`
  (`127.0.0.1`).
- An IPv4-mapped IPv6 address is taken as its IPv4 address: `::ffff:127.0.0.1` is `127.0.0.1`.
- A host name stops with exit 2, because it can stand for several addresses.
- So does an address that means every interface (`0.0.0.0`, `::`, `::ffff:0.0.0.0`): such a
  server cannot tell its own `Host` from a name of an attacker, so give the address of one
  interface.
- The limited broadcast address `255.255.255.255` and a multicast address stop with exit 2 too.

On an address that is not loopback, `serve` prints on standard error that the workbench has no
login. Any host that can reach the address can:

- read the model and the results of its checks;
- run checks with the CPU and memory of this machine;
- make them write their working files to disk: the native spill folders in the Talia cache, or with
  `--engine tlc` temporary files.

What bounds those checks:

- `--timeout` bounds the time of each check.
- For a native check `--memory-limit` bounds its memory. A TLC check runs Java with a fixed 384 MB
  heap and 128 MB of direct memory, whatever `--memory-limit` says.
- The disk of a native check is bounded only by the allowance of the Talia cache (see
  [Budgets of the engines](check-options.md#budgets-of-the-engines)).

The printed address is the bound one, IPv6 in brackets. A bind error names the address, and says
when the address does not belong to this machine. A tunnel or a reverse proxy in front of such an
address is refused, so behind a tunnel, keep the loopback default. The
[workbench guide](../learn/use-the-workbench.mdx#open-the-workbench-from-another-machine) gives the
way with an SSH tunnel.

### Kept results and saved reports

While the source stays unchanged, the server reuses completed results when you repeat a check,
reload the page or change whether to accept an unverified view. It skips caching runs interrupted by
a budget, timeout, signal or tool error.

Completed `talia check` runs (unless `--no-save`, `--simulate`, `--unverified-view` or an interrupt
applies, and up to 4 MiB per report) also save their `talia-check-v1` report in a bounded local LRU
cache (`TALIA_RUN_CACHE_DIR`, `$XDG_CACHE_HOME/talia/runs`, or `~/.cache/talia/runs`; 32 entries and
16 MiB total). When you run `talia serve model.tal` without `--report`, `serve` loads the matching
cached report if every source file matches, and falls back to a fresh server if the model changed.

If a model is too large to check locally, run the check on a machine with enough time and memory and
open the saved report locally.

```sh
talia check model.tal --json --graph > result.json
talia serve model.tal --report result.json
```

How `--report` works:

- `FILE` is the output of `talia check --json` (with `--graph` or `--graph-dir` if you want the
  state grid) for the same model, for example from a build server. The page opens with this result.
- Every successful `talia check --json` report includes a `sources` record with each input file's
  full text by default (use `--no-source-text` to record SHA-256 hashes instead, unless combining
  with `--certify`, which requires source text). Keep this in mind before sharing a saved report.
- `serve` compares the report's ordered `sources` record against the loaded model files and refuses
  a missing or mismatched record (returning `422` on the API). If the model changed, regenerate the
  report with `talia check --json ...` and reopen it.
- The page shows the file while the source matches what the server started with. After a save, the
  page switches to the preview for the updated model.

For a model with several scenarios, make one file for one scenario, with
`--scenario NAME`. A check of several scenarios joins their graphs into one, and
`serve` leaves that graph out, so the page then shows the checks and their traces,
but no state grid.

Graph size limits depend on the view:

- Inline `--graph` output in a check report is capped at 3,000,000 bytes of JSON (above that,
  `graph_omitted` is `"too_many_states"`. Use `--graph-dir` for larger graphs that feed the state
  grid, using a fresh folder per retained report so a later run does not overwrite an earlier graph).
- The workbench **State graph** sheet caps `POST /api/graph` responses at 200,000 bytes, and the
  **Refinement** sheet switches from full states to counts above 200,000 bytes and omits counts
  above 1,000,000 bytes. Both routes work on live kept native runs and return `omitted: "report_file"`
  for `--report` files (while the state grid reads embedded `--graph` or `--graph-dir` data).

## MCP

```sh
talia mcp [OPTIONS] [ENTRY]
```

`talia mcp` lets an agent inspect models and run checks over the Model Context Protocol. To
start with a specific model, pass a `.tal` entry file. Otherwise the session starts empty and
the agent loads a model with the `open` tool. An already-running `talia serve` process exposes
the same MCP tools over Streamable HTTP at `POST /mcp` (for example `http://127.0.0.1:4870/mcp`)
with the same `Host` and `Origin` checks.

Each JSON-RPC 2.0 message occupies one line. The server reads standard input until it closes and
reserves standard output for protocol messages. Everything else goes to stderr, including the
address of the session's workbench. The workbench listens on `127.0.0.1` by default. Use
`--host` to select another address.

The agent starts the session. If your client supports `mcpServers`, omit the entry path to reuse
one configuration across models.

```json
{
  "mcpServers": {
    "talia": { "command": "talia", "args": ["mcp"] }
  }
}
```

| Flag | Meaning |
| --- | --- |
| `--port <N>` | Local HTTP port of the workbench page of the session, default 4870. When the port is in use, Talia tries the next nine ports. |
| `--host <ADDR>` | The address of the workbench page, default `127.0.0.1`, with the address rules of `talia serve --host`. The `page` tool gives the bound address. See the notes below. |
| `--engine native\|tlc` | Engine for checks. The default is `native`. |
| `--memory-limit <MB>` | Memory budget in MB of each native check, as `talia check --memory-limit` takes it. |
| `--root <DIR>` | The folder under which `open` takes files. The default is the folder of the entry, or the current folder when no entry is given. |

Notes on `--host`:

- `mcp` has no `--timeout`, so a check that the page starts has a fixed limit of 60 seconds.
- If you bind to a non-loopback address, stderr warns that anyone who can reach the workbench can
  make their page the one the agent sees.

The tools:

| Tool | What it does |
| --- | --- |
| `model` | The index of the model: files, scenarios, checks, state variables, actions and diagram states, each with its file and line. |
| `check` | Runs the checks and gives the `talia-check-v1` report. Arguments `scenario`, `property` and `timeout_seconds` (default 60). Native checks also take `exact`, `max_states` (positive integer, unlimited by default) and `deterministic` (Boolean, default `false`). The state budget covers all selected searches. A budget stop sets `stopped` to `"the state budget"`. With `deterministic: true`, state numbers and traces repeat unless the clock stops the search. |
| `page` | The address of the workbench page. |
| `views`, `show_view`, `arrange_views`, `focus_view`, `tidy_views`, `hide_view`, `control_view` | Read, add, arrange and drive the views on the page that the person used last. |
| `open` | Opens a `.tal` file as the model of the session, in place of the model open now, and gives its index. The page reloads to show it. |
| `select_trace` | Puts the counterexample trace of one job of the last `check` on the page (`job`, and `scenario` when the check runs in several). |
| `focus_step` | Moves the page to one step of that trace (`step`, 0 for the initial state). |

`model`, `check`, `select_trace` and `focus_step` called with no model open
answer that the agent must call `open` first.

The agent's `open` request uses the existing port. After following symbolic links,
Talia accepts only a regular `.tal` file of at most 4 MiB inside `--root`.
If the path fails a check, Talia names the rule without quoting file contents.

If the model fails to parse or check, the agent receives diagnostics and the
session keeps its previous model.

The root restriction applies to the entry file. Imports through `use` follow
the same rules as `talia check`. They must stay inside the model's project
root or a locked package. The nearest `talia.toml` sets the project root.
Without a manifest, Talia uses the entry file's directory.

Run `check` again after editing the model or calling `open`. `select_trace` uses the latest report
for the current model in this session.
It refuses a job that the report does not have and a job without a
counterexample trace. `focus_step` needs a trace from `select_trace` and refuses
a step outside it.

## LSP

```sh
talia lsp
```

The `lsp` command speaks the Language Server Protocol over standard input and
output. It takes no flags or positional arguments.

On open, change and save, the server reports parse, type and name-resolution
errors with exact source spans. For duplicate declarations it points to the
first declaration too.

Hover shows types and signatures for states, constants, parameters, `let`
bindings, binders, functions, constructors and fields. Go to definition works
across files for the same names. The server also lists document symbols,
supplies semantic highlighting tokens and can rename a symbol across the
project to match the naming rules.

The exit codes of `lsp`:

| Exit | When |
| --- | --- |
| 0 | After `shutdown` and `exit`. |
| 1 | A message that is JSON but not a request or a notification (for example `[1,2,3]`), or the end of the input without `exit`. |
| 2 | An invalid LSP header, a non-JSON message body, a startup failure or an I/O error. |

## Environment variables

| Variable | Used by | Meaning |
| --- | --- | --- |
| `TALIA_JAVA` | `check`, `doctor`, `serve` | Java executable path or command name. When set, it overrides Java discovery and must report Java 11 or newer. |
| `TALIA_TLC_JAR` | `check`, `doctor`, `serve` | Exact TLC jar path. When unset, Talia uses the jar in the `setup` cache. The jar must have the pinned SHA-256. |
| `TALIA_TLC_PINNED` | `import` (judge) | Path to a pinned TLC 1.8 jar when running the experimental TLA+ import judge. |
| `TALIA_APALACHE` | `check --engine apalache`, `doctor` | Apalache executable path or command name. Without it, Talia searches `PATH` for `apalache-mc`. |
| `TALIA_Z3` | `check --engine symbolic`, `doctor` | Optional beta fallback naming an external `z3` executable instead of the linked Z3 library. See [known limits](known-limits.md#symbolic-engine-z3). |
| `XDG_CACHE_HOME` | `setup`, jar discovery, native spill | On Unix, Talia creates temporary spill directories for the native state table under the `talia` subdirectory of this cache root. |
| `HOME` | `setup`, `upgrade`, jar discovery, native spill | Unix fallback used for `~/.cache/talia`, `~/.local/opt/talia`, and `~/.local/bin`. Native state-table spill directories are temporary children under `~/.cache/talia`. |
| `TALIA_INSTALL_ROOT` | `upgrade` | Absolute path to the parent install directory (default `$HOME/.local/opt/talia`). |
| `TALIA_BIN_DIR` | `upgrade` | Absolute path to the directory holding the `talia` symlink (default `$HOME/.local/bin`). |
| `TALIA_RELEASE_BASE_URL` | `upgrade` | `https://` or `file://` mirror containing `v<version>/` release directories (default `https://github.com/CLAIRBRIDGE/talia/releases/download`). |
| `TALIA_LATEST_RELEASE_URL` | `upgrade` | `https://` or `file://` JSON endpoint returning `tag_name` for the latest stable release (default `https://api.github.com/repos/CLAIRBRIDGE/talia/releases/latest`). |
| `LOCALAPPDATA` | `setup`, jar discovery, native spill | On Windows, Talia creates temporary spill directories for the native state table under this cache root's `talia` subdirectory. The beta excludes Windows. |
| `PATH` | Tool discovery and downloads | Finds `java`, `apalache-mc`, `lean`, and `curl` on Unix. Talia also searches `PATH` for command names supplied in tool variables. The Windows branch of `setup` invokes PowerShell (Windows is not part of this beta). |
| `PATHEXT` | Tool discovery on Windows (not part of this beta) | The file extensions that Talia tries for an executable name when it searches `PATH`. |
| `NO_COLOR` | `check` | A non-empty value turns off color under `--color auto`. |
| `TERM` | `check` | The value `dumb` turns off color under `--color auto`. |
| `XDG_RUNTIME_DIR` | `check --engine apalache` on Linux | Runtime folder of the systemd user manager that runs Apalache under its memory limit. When it is not set, Talia uses `/run/user/<uid>` if that folder exists. |
| `TALIA_TLA_LIBRARY` | `import`, `check --experimental tla-import` with a `.tla` entry | For experimental TLA+ imports, Talia looks for modules in the spec directory first, then in this directory, then in the bundled libraries. |
| `TALIA_LEAN` | `doctor`, `compile --certify-translation`, `check --certify-translation` | Lean executable used for certification. It must report version 4.24.0. Ordinary compilation and checking do not invoke it. |
| `TALIA_REF_BIN` | `doctor`, `check --certify` | Override the `talia-ref` executable beside `talia`. Talia resolves a bare filename in the working directory without searching `PATH`. The executable must report `talia-ref-trace 2` for `--version`. |
| `TALIA_REQUIRE_CLEAN_EXIT` | `check` | For tests. With the value `1`, a child process or a temporary folder that is left at exit is an error, exit 2. Without it, each one is a `leftover: ...` line on stderr and the exit code does not change. |

Talia reserves a 256 MiB Java thread stack for TLC and Apalache. The Python
validation scripts that launch Java tools directly use the same `-Xss256m`
default, from `tool-stack.conf`.

## JSON output

All versioned JSON formats are documented in [JSON formats](report-format.md):

- [`talia-check-v1`](report-format.md#talia-check-v1-json) (`talia check --json`)
- [`talia-bound-v1`](report-format.md#static-bound-talia-bound-v1) (static state-space bound)
- [`talia-view-v1`](report-format.md#talia-view-v1-json) (`talia view --json`)
- [`talia-serve-v1`](report-format.md#talia-serve-v1-json) (`talia serve` HTTP/SSE protocol)
