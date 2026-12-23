# Testing Talia

To see which tests your changes need, run this from the repository root.

```sh
bun scripts/testing/select_tests.ts \
  --changed main
```

The command prints the test plan without building Talia. Replace `main` with the
branch you started from, or pass `A..B` to compare two commits.

[Run tests](#running-tests-by-area) / [Try CI locally](#trying-ci-locally) /
[Compare results](#comparing-checker-results) / [Add a regression](#adding-a-regression)

[Test files](#test-files) / [Generated tests](#generated-tests) / [TLC](#tlc-contracts-and-integration) / [Compiler](#compiler-checks)

## Build prerequisites

Install Rust, Cargo, cargo-nextest, Bun 1.4.3, Python 3, CMake 3.26 or newer, a C++20 compiler
and either Make or Ninja. Fetch the pinned Z3 source and install Just.

```sh
git submodule update --init
cargo install just --version 1.43.0 --locked
```

For Workbench, install Node.js 20 or later and [the pinned browser](../serve-ui/README.md#run-the-workbench-tests).

## Running tests by area

| Task | Command |
| --- | --- |
| Run the tests for your changes | `just test-changed main` |
| Include tool tests before merging | `just test-join main` |
| Run one area | `just test-unit native` |
| Run one Python module | `just test-unit python:test_jugs_graph` |
| Check the selection rules | `just test-selector` |
| Test CI scripts and workflow decisions | `just test-ci-scripts` |
| Check the whole tree | `just check` |

Run `just check` separately. The selector only prints the command. To preview the extra tests before a merge, use `--join`.

```sh
bun scripts/testing/select_tests.ts \
  --changed main --join
```

To run one Rust file, give Cargo the module path. For example, the tests in
`tests/it/native/explore.rs` have names that start with `native::explore::`.

```sh
cargo test --locked --test it native::explore::
```

<details>
<summary>How changed files select tests</summary>

The first matching rule in `tests/test-units.conf` selects the initial units.
The selector reads `tests/test-units.private.conf` next if it exists. A pattern
starting with `+` adds units even if the first rule says `none`. If no rule matches,
the selector stops and names the file.

The selector adds `format` for each `.tal` file the formatter visits. Both skip
`tests/generated/corpus/`. Each Python unit selects one file for
`python3 -B -m unittest discover`.

A rule marked `join:UNIT` applies only with `--join`. The merge check also runs
the tool tests for each selected area and sets `TALIA_REQUIRE_TOOLS=1`, so a
missing tool fails the run.

| Change | Extra checks before a merge |
| --- | --- |
| `src/check*` | Trace and TLA+ input tests that use external tools |
| `src/explore/` or `src/memory` | Tests that compare the native engine with TLC |
| `src/backend/` or `src/emit.rs` | Tests that run the emitted TLA+ through TLC or Apalache |

If only `--join` selects `tla_input:tool_tlc`, the selector skips the Examples
census. A change to `src/tla_input` or a full run includes it. The selector tests
check that every name in `JOIN_SKIP` still names a test.

</details>

<details>
<summary>Storage, layout and documentation tests</summary>

Use `just test-unit native_storage` for the disk, spill and value collection tests,
the CLI stop tests and the clock tests that nextest runs alone. The `native`,
`cli` and `certificate` areas include this unit unless the rule specifies
`-native_storage`.

The selector defines smaller groups in `NAMED_UNITS` in `scripts/testing/select_tests.ts`.

| Unit | What it checks |
| --- | --- |
| `view_layout` | Diagram layout and the server route. The full profile adds Lean layout checks. |
| `view_cli` | Calls to `talia view` in CLI tests, module tests and corpus replay |
| `cli_page_readers` | The exit codes and `--deterministic` row in the CLI reference |
| `tutorial_models` | Models in the tutorial, checked with the native engine, Lean, Z3 and Apalache |

Changes to the layout engine also select `wasm`, `serve_ui` and `site_check`.
To inspect any group before running it, pass its name to
`bun scripts/testing/select_tests.ts --unit`.

</details>

<details>
<summary>Test profiles and release binaries</summary>

The selector uses Cargo's `test-fast` profile and enables `test-hooks` for Rust
tests. For timings, pass `--cargo-profile release` to `scripts/testing/select_tests.ts`.
Set `TALIA_CPUS` to restrict the CPUs available to the selector and Just.

| Command | What runs |
| --- | --- |
| `just test-default` | Tests on the release build with default features |
| `just test-hooks-only` | Tests that only exist with hooks enabled |
| `just test-release` | The full nextest profile with hooks enabled |
| `just check-release-hooks` | A check that the release binary contains no test hook names |

Cargo writes both builds to the same path if you use the same profile.
The hook tests use `release-hooks` to keep `target/release/talia` available for
`just fuzz-diff` and the other fuzz tests.

On macOS, `memory_charge_pin` runs with test hooks. It gives the hash table
704 MiB to plan a sweep and checks that the rebuild fits. The process keeps
the usual macOS resident memory threshold because RSS includes reusable
pages. The test must complete a sweep and reach 1,400,000 states. Linux
runs the same model with the release binary and a 250 MiB limit.

The `test_hook!` macro in `src/test_hook.rs` returns `None` without the feature.
`just check` rejects new uses of `TALIA_TEST_*` outside the macro.

If you have the separate storage runner, set `RUNNERS` to its directory, `BUILD`
to a scratch directory and `OUT` to a new directory. Run `just test-storage`
from a clean checkout. Its `$BUILD/target/release/talia` has hooks enabled.

</details>

<details>
<summary>External tools and Lean memory limits</summary>

Nextest's `default` profile skips tool tests. The `full` profile includes them.
For example, `just test-unit symbolic:tool_z3` selects the Z3 tests for one area.
Set `TALIA_REQUIRE_TOOLS=1` to fail if a tool is missing.

```sh
cargo nextest run --release --profile full -E 'test(/::tool_/)'
```

Leave `TALIA_Z3` unset to use the linked Z3 library. Tests of the child process
use `TALIA_TEST_Z3_FALLBACK` to find a separate Z3 5.1.0 executable.

The `emitter_rules` unit needs Lean, Java and the pinned TLC jar. Set
`TALIA_LEAN`, `TALIA_JAVA` and `TALIA_TLC_JAR` if discovery fails.

The `lean_talia` unit builds the library, checks its axioms and runs the fairness
and view checks. It also builds a clean copy with Lake. The variants share the
first build. Compiling one heavy variant can take about 20 GiB.

| Variable | What it controls |
| --- | --- |
| `TALIA_LEAN_MEMORY_GIB` | Memory budget, in GiB. Defaults to available memory. |
| `TALIA_LEAN_HEAVY_SLOTS` | Number of heavy variants that can compile at once |
| `TALIA_LEAN_JOBS` | Number of other groups that can run at once |

</details>

<details>
<summary>Reuse a local Z3 build</summary>

After a source build, replace `HASH` with the suffix of the `z3-sys` build
directory and `DIR` with the cache directory.

```sh
python3 scripts/z3/z3_cmake.py --save-from \
  target/release/build/z3-sys-HASH DIR
export TALIA_PREBUILT_Z3_DIR=DIR
```

The build checks the vendor revision, CMake inputs, compilers and archive checksum.
If any differ it rebuilds Z3. The `dist` profile and release archives always build
Z3 from source.

</details>

## Trying CI locally

See [Choosing a workflow](../docs/development/testing-and-releases.md#choosing-a-workflow)
for the differences between CI, Release qualification and Release.

Run `just test-ci-scripts` to type-check and lint the TypeScript, then test routing, job selection,
artifact handoffs and cache restores. Bun installs the locked test dependencies
in `scripts/`. Unit tests live beside the scripts they cover. The integration tests in
`tests/workflows/` read the workflow files and exercise their job conditions and step outputs. The tests use temporary Git repositories and fake credentials.

The [release tests](../scripts/release/) package small fixtures, verify signed receipts
and check Linux compatibility. The [deployment tests](workflows/site_deploy.test.ts)
run the workflow steps with local files standing in for GitHub releases.

Run `just lint-workflows` with actionlint 1.7.12 and ShellCheck 0.11.0 on your PATH.
The check rejects an invalid expression and an unquoted variable before checking the workflows
and composite actions. CI runs the same check before planning. On Linux x64 you can run
`bun scripts/ci/lint_workflows.ts --install` to use the same checksum-verified temporary tools as CI.
Run `just test-ci` to include workflow linting, script checks and the Python tests for Z3 caching.

The Release qualification planner verifies the runner policy and diagnostic parser
before running in an isolated directory. After reviewing changes, update their SHA-256 digests in
`.github/workflows/gate.yml` using `shasum -a 256 scripts/ci/runners.ts scripts/testing/gate_failures.ts`.
Release checks the provider and private VM permissions before checking out the tag.

To preview a specific change, install `nektos/act` and run this in a trusted checkout.

```sh
just ci-local HEAD~1
```

This runs the script tests, then executes the classifier and prints the tests selected by the
last commit. It works without Docker or a GitHub token.

Use `just ci-local-test HEAD~1` to build the `ci-release` CLI and run the
selector locally with the existing Cargo target. This second step also sees
uncommitted changes. Omit the revision for the full default Rust suite.
Hosted runner setup, artifact transfer and native ARM and macOS still need CI.

For a manual CI run, set `base` to the full lowercase SHA of an earlier ancestor
to select changed areas. An empty base runs the default Rust suite and skips Workbench. With the
GitHub provider and an empty base, `parallel` assigns ordinary tests to two hash
partitions. Each selected test with `threads-required = "num-test-threads"` in
[the Nextest configuration](../.config/nextest.toml) gets a separate job. The
job uses the exact binary ID and test name and has a 30-minute timeout. CI
keeps the existing inline isolation on private VMs, on pull requests from
forks or untrusted users, and on platform smoke checks backed by a receipt.

When CI selects [Workbench](../serve-ui/README.md#run-the-workbench-tests), the Linux
builder checks the recorded fixtures with its CLI and shares its WASM file by
artifact ID. The Workbench job runs type checks, all Bun units and Playwright pages
in parallel with the selected Rust jobs. CI requires both sets of results.
A valid signed receipt keeps the existing platform checks. On private runs
other than fork pull requests, a failing Workbench job can save up to ten
screenshots and traces totaling 32 MiB for one day.

On isolated hosted runners, CI can split a default-only selection of at least
1,024 ordinary tests into two Nextest hash partitions. When tools are selected,
the default tests stay together. Starting at 256 ordinary tool tests, CI tries
two disjoint groups of equal size, keeping the Lean reference in one group.
A Lean majority, a name that cannot be filtered exactly or an oversized filter
keeps the original job. Each split JVM group uses 16 cores on Blacksmith.
The planner checks that every selected test appears exactly once. Exclusive
tests keep their own jobs. With all 42 exclusive tests, two tool groups, one
default group, symbolic seeds and report checks, CI can have 47 replay jobs.
The build summary lists the actual jobs and the download volume before upload
compression. Each Nextest job downloads the same one-day runtime archive by
artifact ID. Seeds and reports use a separate bundle of prepared executables.
Each scheduled row ID binds the count, filter, partition and payload digest.
A changed selection or archive fails before replay. The checkout must match
the build path because the test binaries contain absolute paths to fixtures
and the CLI.

## Release qualification

Start [Release qualification](../.github/workflows/gate.yml) manually. Choose
`non-local` for both ARM64 platforms or select one platform.

- Leave `qualify` off to investigate failures. This mode excludes Lean. You can
  also select `all` to include Linux x64. Even an unfiltered diagnostic cannot
  produce a release report.
- In `CLAIRBRIDGE/talia`, select the protected branch
  with the frozen source. Set `qualify=true` for ARM64 and leave both
  `filter` and `focus` empty. Each platform runs the full Nextest suite with
  Lean, the hook checks and the `release-supplement` conformance profile.
  That profile omits only the Nextest run. Review the results alongside the
  [local Linux x64 report](../docs/reference/release-procedure.md#making-a-receipt)
  before signing.

The workflow plans each platform separately. Release tests can run while the
hook build compares test inventories. The hook profile runs the added tests
and the build identity check. In diagnostic mode the optional filter applies to both profiles.
If only one profile matches, only its matrix runs. An empty combined selection
fails. At 1,600 ordinary release tests, isolated runners can replay the same
archive in two hash partitions. The long TLC comparison starts early in its group.
The hooks profile and exact diagnostics keep their original groups. With all
42 exclusive cases, a platform can have 45 replay jobs plus two builds and one
result job. The single private Linux x64 VM keeps the
exclusive tests inside the two ordinary profiles. Its hosted ARM jobs still
use separate rows. Blacksmith uses 4 vCPUs on Linux and 6 on macOS for each
individual case. Builders keep 32 vCPUs on Linux and 12 on macOS.

To diagnose specific failures, set `focus` to a JSON document like this one.
Select the same platforms in the workflow. For automated diagnostics set `filter` to `none()` as a guard.
If the exact cases are missing, the planner rejects that input before starting any native jobs.

```json
{"version":1,"tests":[{"platform":"linux-arm64","lane":"release","binary":"talia::it","name":"cli::build_identity::the_binary_under_test_has_the_features_of_this_test_build"}]}
```

Provide the exact platform, profile (`release` or `hooks`), binary ID and
full Rust test name from each failed row. Use at most 256 cases. Missing cases, duplicates,
unselected platforms and attempts to select Lean fail validation. Only profiles with selected
tests get replay jobs. A hooks diagnostic still builds the release inventory for comparison.
A passing diagnostic covers only these cases. Interrupted or unstarted tests remain unverified.

Each builder reports its own Z3 installation. On Blacksmith, when the run uses
the trusted protected branch of a private repository outside forks,
a release builder that compiled Z3 from source can pass the library and
headers to its hooks builder. It uploads a one-day artifact. The hooks job
checks the artifact from that run and attempt against the repository,
commit, platform and release builder's digest, then checks the CMake key.
A mismatch fails the job. During that transfer the hooks builder skips
the public download and persistent Cargo caches.

Otherwise, qualification downloads the reviewed library from `z3.talia.run`
without credentials. If the library is unavailable or incompatible, the job
builds Z3 from source. Runs inside forks always build from source.

Set the repository variable `TALIA_EXCLUSIVE_MAX_PARALLEL` to 1 through 16
to limit simultaneous jobs in each matrix. The default is 8. This limit
applies separately to each platform and profile. A cap of 1 disables automatic
partitions. Explicit parallel CI keeps its two partitions. The selected tests
stay the same.

## Fast checks

From the repository root:

```sh
cargo nextest run --release --locked
python3 -B -m unittest discover -s tests/python
```

Choose a profile to save logs and input hashes. Each run needs a fresh output directory.

```sh
python3 scripts/conformance/check_conformance.py \
  --profile fast --out artifacts/fast
python3 scripts/conformance/check_conformance.py \
  --profile expanded --out artifacts/expanded
python3 scripts/conformance/check_conformance.py \
  --profile release --out artifacts/release
```

| Profile | What it runs |
| --- | --- |
| `fast` | Rust tests under nextest's `full` profile, Bun and Python tests, public source checks and the compiler corpus |
| `expanded` | The fast checks plus Java, TLC and Apalache |
| `release` | The expanded checks plus Lean proofs, binary validation, backend comparisons and fault injection on this host |
| `release-supplement` | All stages of `release` except the full Nextest run, which qualification schedules separately |

Pass `--list` to see the stages without running them.

## Comparing checker results

Run the [`expanded` profile](#fast-checks) from the repository root. In
`artifacts/expanded/profile.json`, check `passed` and `unrun` first. The
runner stops at the first failed stage. A later comparison may never have run.

Open the two reports under `artifacts/expanded/`.

- `native-differential/results.json` compares Talia and TLC on each property.
  It also compares state counts when both searches finish and count states
  the same way. Both engines apply the model’s fairness conditions. The
  comparison uses `--no-assumption-check` to skip the extra runs that remove
  one condition at a time to explain a verdict. The CLI and liveness tests
  check these explanations separately. See `skipped_port_entries` and
  `tlc_cannot_check` for gaps.
- `symbolic-differential/results.json` compares Z3 and Apalache up to the
  number of steps in `bound`. For a witness or counterexample, the shortest
  traces must have the same length. Each bundle lists unsupported checks
  under `unsupported`.

In both reports, `comparable_count` counts comparisons, including disagreements.
Check `passed`, then look in each bundle for `differences` and `inconclusive`.
Either makes the comparison fail. A pass covers only the properties and bounds
the tools checked.

Use the `release` profile to check that the tests catch injected compiler faults.

For a specific revision, look for a [release receipt](../docs/reference/release-procedure.md#making-a-receipt)
in `.github/provenance.json`. Verify that its source tree matches the revision.
The receipt records the SHA-256 hash of the local Linux x86-64 `profile.json`
and links to both ARM64 workflow runs.
Only [release qualification](#release-qualification) runs with `qualify=true`
count toward the ARM64 checks. Diagnostic runs do not.

<details>
<summary>Review a change to code covered by a self-model</summary>

`bun scripts/ci/check_spec_markers.ts` compares the step markers in the Rust with the self-models in
`tests/self/`. It also compares each function in the "Modeled Rust functions" list of a model's `NOTES.md` with
the body that was reviewed against the model. Each line records the SHA-256 of the normalized function body
(comments, white space, the marker macros and code under the `spec-trace` feature's `cfg` do not count):

```text
- `src/explore/worker_pool.rs` `PoolShared::lock` sha256:<64 hex digits>
- `src/explore/worker_store.rs` `Search::store` sha256:<64 hex digits> reviewed: <reason>
```

A function whose body changed since its review is reported as `DRIFT`. The check reads no git history, so it
runs in a copy of the tree. After a reviewer has read the changed body against the model, they record it with
the line that `--print-hash` prints, and they write the reason after "reviewed:":

```sh
bun scripts/ci/check_spec_markers.ts --print-hash \
  src/explore/worker_store.rs Search::store
```

There is no mode that records all functions at once: a recorded hash says that a person read that body.

</details>

## Test files

<details>
<summary>Where to find fixtures and tests</summary>

| Location | Purpose |
| --- | --- |
| `it/parser/parser.rs` | Documented syntax, layout, precedence, association, and parser boundaries |
| `it/parser/grammar.rs` | The grammar reference, precedence table, reserved words and library signatures against the Pest grammar, checker, editor syntax and formatter |
| `it/format.rs` | Canonical repository files, idempotence, parsed-meaning preservation and refusal of unparseable input |
| `generated/` | Generated tests: rewrite tests, crash fuzzing, engine agreement on generated models and run-time errors (`generated/errors/`, the obligation table); `#[ignore]`, run by hand on a Linux machine. `generated/corpus/` holds one minimized case per finding signature, replayed as a regression test |
| `it/check/compiler.rs` | Inference, name resolution, scenario input rejection |
| `it/check/actions.rs` | Atomic-update emission and invalid action shapes |
| `it/check/specs.rs` | Trace notation, expectations, isolated checking jobs |
| `it/check/diagnostics.rs` | Source locations, names, and filename escaping |
| `it/check/temporal.rs` | Logical normalization, temporal data diagnostics, capture and shared-helper analysis |
| `it/backend_tla/backend.rs` | Resolved IR types/origins, shared interfaces and target incoming-state invariants |
| `compiler/fixtures/valid/` | Small complete models accepted by the compiler |
| `compiler/fixtures/grammar/` | Complete source inputs for accepted syntax and intentionally rejected layout/forms |
| `compiler/fixtures/invalid/` | One intentional compile-time mistake per model |
| `fixtures/contracts/` | Complete models checked by TLC; `cases.json` states expected outcomes |
| `fixtures/integration/simple-read-first.tal` | Deliberate faulty integration model, checked against an independent TLA+ reference |
| `test_checker_results.py` | Checker classification and source mapping |
| `test_jugs_graph.py` | Integer graph mapping, missing-edge/initial-state detection, trace validity and shortestness |
| `test_semantic_oracle.py` | Hand-written expected graphs for the finite update oracle |
| `test_choice_oracle.py` | Independent guarded/finite choice relation, including empty domains |
| `test_public_sources.py` | Upstream commit/raw-byte provenance and corruption controls |
| `test_backend_parity.py` | Expected legacy ordering errors cannot be satisfied by timeouts or unrelated failures |
| `test_conformance_profiles.py` | Planned profile options checked against the real tool CLIs |
| `test_handshake_graph.py` | Strict public handshake state mapping and value-type controls |
| `../proofs/` | Abstract Lean proofs and bounded observed-graph conformance |

</details>

<details>
<summary>Rust test modules by area</summary>

All Rust integration tests are one binary, `it` (`tests/it/main.rs`). Cargo
links the whole `talia` crate once per test binary, so one binary keeps the
build short. Each former test file is a module: `tests/it/<area>/<file>.rs`
(or `tests/it/<file>.rs` for an area with one file). Test names are
`<area>::<file>::<test>`. Unit tests in `src/` keep their module path
(`explore::...`).

| Area | Integration modules | Unit tests in `src/` |
| --- | --- | --- |
| `parser` | parser, grammar, parentheses, notin, primes | |
| `format` | format | `format::` |
| `check` | compiler, names, diagnostics, temporal, fixed_keys, specs, derived, step_invariants, asserts, enabled, actions, budget_bound | `check::`, `plan::`, `legacy::`, `hash::`, `source_edits::`, `artifact::` |
| `backend_tla` | backend, arithmetic, collections, map_sum, temporal_steps, repeated_work_tla, repeated_work_goldens, performance_translation, cost_tools, cost_warnings, job_e_costs, dag_regressions | `backend::` |
| `symbolic` | symbolic, symbolic_liveness, map_sum_symbolic | `symbolic::` |
| `apalache` | apalache, apalache_power_sharing | |
| `native` | explore, liveness, native_liveness_soundness, native_parity, repeated_work_runtime, symmetry, spec_clauses, memory_safety, deep_expressions | `explore::`, `memory::` |
| `cli` | check, clap_cli, eval_cli, robust_cli, json_golden, tooling, certification | `tooling::` |
| `modules` | modules, modules_cli, modules_snapshot, instances, git_dependencies | `modules::`, `dependencies::`, `community::` |
| `view`, `lsp`, `serve`, `wasm`, `docs` | one file each | `view::`, `lsp::`, `serve::` |
| `generated` | tests/generated | |
| `certificate` | Lean reference, safety traces and engine reports. Set `TALIA_REF_BIN` for the Lean tests. | |
| `trace` | | `trace::` |

A test that uses TLC (Java), Apalache, Z3 or Lean is in a child module of its
file: `tool_tlc`, `tool_apalache`, `tool_z3` or `tool_lean` (a test that needs
several tools is in the first of tlc, apalache, z3, lean). The files are
`tests/it/<area>/<file>/tool_<name>.rs`. The `default` nextest profile
(`.config/nextest.toml`) leaves them out; the `full` profile includes them.

</details>

## Adding a regression

1. Add the smallest readable `.tal` fixture that demonstrates the rule. Include
   its spec so it runs directly. A brief comment should explain a deliberate fault.
2. Put a frontend diagnostic assertion in the relevant Rust test file, or
   add expected checker outcomes to the TLC contract manifest. Add its CLI
   acceptance/diagnostic obligation to `compiler/cases.json`.
3. For a translation bug, preserve evidence of failure before the fix and verify
   behavior through TLC. Do not rely solely on generated-text matching.
4. Update the contract coverage table if the test closes a documented gap.

A test that writes files writes them in `support::test_folder(area)` (under
`CARGO_TARGET_TMPDIR`, with the name of the test in the path), or puts
`support::test_name()` in its `temp_dir()` path. Tests run at the same time,
each as its own process under nextest and as threads of one process under
`cargo test`; two tests that write one path can make one read an empty file.
`scripts/ci/check_test_folders.sh` (in `just check`) refuses `CARGO_TARGET_TMPDIR`
in `tests/it` outside `tests/support`.

Generated test families and mutation controls are deliberate exceptions to
hand-authored fixture files. Their scope and transformations must be explicit;
they must never edit production compiler files or mistake tool crashes for
successful bug detection.

## Symbolic checks

Use the seed tests to check whether Z3 changes its answer across runs. The census compares Z3 with the native checker.

<details>
<summary>Symbolic solver seeds</summary>

From the repository root, run:

```sh
bun scripts/testing/select_tests.ts --unit symbolic_seeds --run
```

Changes to the symbolic engine, its build inputs or a model in
`tests/symbolic-seeds/models.tsv` select this test. It builds Talia and the
pinned Z3 in release mode. The default CI run skips it.

1. Save each model's SMT-LIB queries at seed 0.
2. Replay the queries at seeds 0 through 19. Each seed gets a fresh Z3 context.
3. Compare each answer with seed 0. A different answer fails the test.
   If a query exceeds 30 seconds, the runner retries it in isolation.
   A second timeout fails the test unless the exception file allows it.

The 28-minute limit includes the build and the replay. If the runner stops,
the last message identifies the build step or the query and seed.

| File | What to check |
| --- | --- |
| `models.tsv` | Why each model belongs in the suite |
| `capture-errors.tsv` | Which jobs should fail while Talia saves the queries |
| `exceptions.tsv` | Which seeds may give no answer for a particular query |

Remove an exception when every seed answers. The test fails if a stale exception
remains. A query that takes over a second and over 100 times its fastest run
appears in the timing report without failing the test.

</details>

<details>
<summary>Run the Z3 census</summary>

`scripts/z3/z3_census.py` checks every model of the repository on native and on
Z3 and compares the jobs (the census of 2026-11-13: 1,226 files, 3,355 jobs, no
wrong verdict in a repository model). Run it after each change of
`src/symbolic/`, on the binary before and after the change, and read each job
whose class or answer changed (`diff`):

```sh
python3 scripts/z3/z3_census.py all --out target/z3-census-before \
  --talia before/talia
python3 scripts/z3/z3_census.py all --out target/z3-census-after \
  --against target/z3-census-before
python3 scripts/z3/z3_census.py native z3 classify --filter \
  tests/fixtures/contracts/ --out target/z3-small
```

Each run has a time limit (`--native-timeout`, `--z3-timeout`) and a memory
limit (`--memory-limit`). The length of Z3 for a model is the longest native
trace plus 1 (a lasso of k native steps needs k + 1 on Z3), from 2 to
`--max-length`. A phase stops starting models at `--deadline` minutes and goes
on where it stopped when it runs again.

The classes are in the help of the
script: the WRONG classes 1, 1r, 2 and 3; the decided ones D (Z3 reports no
deadlock), V (native under a view that is not safe) and
S (an error of another job of the shared native search,
after `recheck` runs the job alone); 4 text or place, 5 refusal, 6 timeout or
unknown, 7 agree, L, N and R. A job of a WRONG class after `recheck` is a fault
of an engine.

</details>

## Generated tests

The tests in `tests/generated/` build small models from a seed. The generator
chooses values that satisfy their types. The separate [run-time error tests](#run-time-error-tests)
deliberately break those rules.

Only `printer.rs` needs to know the syntax of Talia. The generator, rewrites
and minimizer work on the model before the printer turns it into source text.

<details>
<summary>Generated models and corpus replay</summary>

`rewrite_forms_agree`

Every form of a model (renamed; generic or concrete fns; fns inlined or extracted; types in a module; split with `use *`, `use { names }` or qualified names; state in an imported file; a plain `inst`; `inst ... maps` with `refines`) is accepted when the base form is, with the same native outcomes, state counts and trace lengths.

`rewrite_repository_models`

The same for the single-file repository models, rewritten as text: renamed, types in a module, types/constants/fns in a library file.

`crash_fuzz`

Parse, check, both lowerings (TLC/native and Apalache), the native explorer's tables, the view and `fmt` never panic, overflow, hang or report an internal error, on generated and repository models, their token and line mutations, and random token streams. `fmt` output parses and is idempotent. Cases run in a worker process.

`engines_agree`

Native and TLC agree on outcomes, state counts of complete explorations and safety trace lengths; Z3 and Apalache report the bounded outcome the native result implies at `--length`.

`generated_models_are_deterministic_and_parse`

Not ignored: a few seeds print the same text twice and every form parses.

`corpus_native_cases`

Not ignored: every case in `generated/corpus/` that needs no external engine still has its status: an `open` case still fails with its signature, a `fixed` case does not.

`corpus`

All corpus cases, the engine cases included (skipped without their tool unless `TALIA_REQUIRE_TOOLS=1`).

</details>

### Instance tests

The generator in `generated/cells.rs` writes a counter with one to four actions.
The tests compare two ways to instantiate the counter, or run the counter on its
own and use the native verdict as the expected result.

`generated/cell_forms.rs` and `cell_forms2.rs` generate plain, indexed and nested
instances. Some cases copy the state through `maps`. Others shadow a name from
the counter or a built-in function.

<details>
<summary>What each instance test compares</summary>

`instance_twins_agree`

O1: `inst cs[i in D]` gives, job by job, the verdict of the twin by hand, on native, TLC and Z3. The same entry with no name clash gives the same verdicts. O7: a failing job names an index whose twin fails.

`mapped_twins_agree`

O1 under `maps`: the indexed form against one instance per index; one instance over a copy of the cell against the cell alone (Lean `P5_mapped`).

`nested_twins_agree`

O1 for a cell inside an outer module (`a.b`, `a.bs[j]`, `a.c` with `maps`, and the same under `os[i]`) against the same cells as direct instances. The outer module holds the name clashes.

`instance_jobs_follow_the_cell`

O2: with a free entry, `a.P` and `cs.P` have the verdict of P for the cell alone (Lean `T2_inv`, `T3_step`, `T4_reach`, `P1_plain`, `P2_plain`); with a linked entry only "P of the cell alone gives the job" (`G3_of_cell`, `G4_of_cell`, `G5_to_cell`); none when the entry calls outside the step of the cell (`G3_needs_R`); an empty index set holds with the mark `tautology` (`T5_empty`); a property that is always true holds in each form.

`instance_properties_are_not_silent`

O3: each declared property is a job under its shown name, or a warning `not_checked_yet` names it, or a `check` list leaves it out. A property of an instance with `maps` and no `check` list is counted (no job by design).

`instance_engines_agree`

O4: `--engine parity` reports no disagreement on each form, TLC and native give one verdict per job (a job under "TLC cannot check" is counted), Z3 gives the bounded verdict of each safety job.

`shared_run_jobs_keep_their_verdicts`

O5: an always-true property, a violated and a holding `always`, a `reach` and a step invariant in one spec, in a random order: each job has the verdict of the run with `--property NAME` alone, on native and TLC.

`instance_frame_by_construction`

O6: step invariants that hold on each step of the cell hold as `a.P` and `cs.P` and in each read; the unframed reading written in the entry fails (Lean `P3_plain_framed`, `P3_plain_unframed_fails`, `T3_unframed_fails`).

`instance_reports_name_real_things`

O7: the text report and the JSON report hold no hidden name (`__`, `$local_`), each place is whole and names a file of the project.

`temporal_read_of_a_stuck_instance`

O9: `always { eventually { P } }` reads a step invariant P of an instance as "the instance changed, and P" (Lean `TemporalRead.angle_needs_change`): with two plain instances, `a` stepped for ever and `b` never, `b.T` fails for each P and `a.T` holds for `P = n' != n`.

`constraint_with_fairness_records`

O8: a record, no verdict. With `constraint` and `fair`, each temporal job that holds while the probe `eventually { n >= 99 }` holds too (no fair behaviour inside the constraint) is written to `records.txt`.

`binder_writings_agree`

The same step formula must give the same verdict whether the primed value
appears inline, in a `let`, in a one-element quantifier domain or in an `if`
condition. The test varies negation, the order of `always` and `eventually`,
and whether the formula refers to the step invariant `up` by name.

The Lean rule `BF.pol_bind_act` applies because each part reads a bound name
or `up`. See `D22_scope_is_not_inline` for the restriction on state predicates.
The generated cases include an instance that never moves.

`use_writings_agree`

A2: the module `mid` in one file, and `mid.tal` as `use base *`, `use base { names }` or `use base` over `base.tal`. The entry is the same text. Each job `a.P`, `cs.P` has one verdict in both writings, and the two runs have the same jobs. The cell has no `param`; one seed in four keeps the `step` of the cell.

`assert_twins_agree`

A3: `assert ok { n <= B }` in an action against the invariant `ok_tw` of the cell that says "where the action can be called, `n <= B`" (an assert reads the state before the step), under two plain instances, an indexed instance and a nested one. Free entry: one verdict. Linked entry: a failing assert gives a failing twin. O3: no assert is silent; a form that is refused while the cell alone has a report is a finding.

`indexed_reach_has_index_results`

A4: a cell with four `reach` properties. `cs.r` against the twin by hand; `index_results` of the job has one entry per index, each with the verdict of the plain instance of that index; the job is a Witness when each entry is, else it names an index whose entry is Unreachable. A job with no `index_results` is right only when each index has the same bounded miss or stop (Z3: BoundedUnreachable at each index).

`reference_agrees`

Build the Lean reference with `cd proofs && lake build talia-ref` and set
`TALIA_REF_BIN` to the absolute path of `proofs/.lake/build/bin/talia-ref`.
Without the executable the harness counts each seed as untested.

The reference evaluates instance jobs without rewriting them. For every model
it decides, Talia must produce a report.

- The native engine and TLC must return the reference verdict. The native engine
  must also reach the same number of states.
- Each counterexample or witness from Z3 must agree with the reference.
- Every job must exist in the reference. If an indexed instance fails, the
  reference must also report a failure at that index.

The report groups refusals by reason.

</details>

<details>
<summary>Lean reference and instance replay</summary>

The models in `generated/reference/` cover checker and reference regressions.
`expected.txt` gives the verdicts derived by hand. `wrong.txt` records the verdicts
the tests guard against. `known.txt` lists open faults and refusals of an entire
model (job `*`).

```sh
python3 tests/generated/reference/check.py REF_BIN TALIA_BIN
```

The script compares Talia, the Lean reference and the expected verdicts.
It also compares the reference with the flattened project from `talia-ref --flat`.
If Lean refuses a model, the report gives the reason.

The last four lines show which properties the proofs cover.

- Stage S1 checks the hypotheses of `s1_jobs`, including the `depthS1` bound.
  Use `talia-ref --stage` to inspect a particular entry.
- Stage S2 checks temporal properties under `s2_state_jobs` and `depthS2`.
  The report groups properties outside the proof by the condition they fail.

`instance_corpus` replays `generated/corpus/instances/`: a case names its test,
its seed and its signature, `files.txt` pins the text that the seed gave, and
`minimized/` holds the minimized model for a reader. An `open` case must still
show its signature; a `fixed` case must not. `TALIA_GEN_PIN=<test>:<seed>:<folder>`
writes `files.txt` for a new case.

`TALIA_GEN_BIN=/path/to/talia` runs these tests against another talia binary
(an older build): this is how an oracle is checked against a fault that is
fixed. The minimizer (`generated/cell_min.rs`) works on the cell and the entry
shape, so a minimized model keeps its files: it removes indexes, name clashes,
links, properties, actions and the optional parts of the cell. A finding is
written to `target/tmp/generated/<test>/` with the files of each form in a
folder of its own and the exact commands.

</details>

<details>
<summary>Run generators and replay a seed</summary>

Run on a machine with many cores, not on a laptop:

```sh
scripts/testing/generated_tests.sh 0..200 600            # all five tests
# the fifteen instance tests
scripts/testing/generated_tests.sh 0..200 1200 instances
scripts/testing/generated_tests.sh 0..50 300 engines_agree
# replay the findings corpus
scripts/testing/generated_tests.sh 0 0 corpus
TALIA_GEN_SEEDS=0..500 cargo test --release --test it \
  generated::rewrite_forms_agree -- --ignored --nocapture
```

Each finding prints its test, seed, form and signature, and writes the model
files to `target/tmp/generated/<test>/<n>-seed<S>-<form>/` with `finding.txt`
(signature, command, reproduction). After the run the first finding of every
signature is delta-minimized (declarations, statements and sub-expressions
removed while the signature stays) into `minimized/`. To reproduce one seed,
rerun with `TALIA_GEN_SEEDS=<S>`; `TALIA_GEN_FORMS=<form>` keeps one form.

| Variable | Default | Meaning |
| --- | --- | --- |
| `TALIA_GEN_SEEDS` | `0..20` | Seeds `a..b`, `a..=b` or `n` (model indices for `rewrite_repository_models`) |
| `TALIA_GEN_BUDGET` | `600` | Seconds before a test stops taking new seeds |
| `TALIA_GEN_JOBS` | cores (6 for engines) | Seeds run in parallel |
| `TALIA_GEN_OUT` | `target/tmp/generated` | Where failing models are written |
| `TALIA_GEN_MINIMIZE`, `TALIA_GEN_MINIMIZE_SECS` | `1`, `120` | Minimize the first finding of each signature, and the time per finding |
| `TALIA_GEN_TIMEOUT` | `60` | `--timeout` per check |
| `TALIA_GEN_RUN_LIMIT` | `300` | Seconds before one engine run is stopped and counted as not compared |
| `TALIA_GEN_ENGINES` | `tlc,symbolic,apalache` | Engines compared with native |
| `TALIA_GEN_LENGTH` | `3` | `--length` for Z3 and Apalache |
| `TALIA_GEN_APALACHE_EVERY` | `1` | Run Apalache on every n-th seed |
| `TALIA_GEN_MUTANTS` | `20` | Mutants per input in `crash_fuzz` |
| `TALIA_GEN_FORMS` | all | Comma-separated form names to keep |
| `TALIA_GEN_SEED_FILTER` | none | Substring filter on repository model paths |
| `TALIA_GEN_CORPUS` | none | Substring filter on corpus case ids (`corpus`, `corpus_native_cases`) |
| `TALIA_GEN_BIN` | the binary of the build | The talia binary that the instance tests and the engine runs start |
| `TALIA_REF_BIN` | none | The Lean reference `talia-ref` that `reference_agrees` and `certificate::reference::tool_lean` run; with `TALIA_REQUIRE_TOOLS=1` a missing program fails these tests. `export TALIA_REF_BIN=$(bash scripts/lean/build_talia_ref.sh)` builds it (about a minute) |
| `TALIA_CERT_ENGINE_MODELS` | the five fixtures of the test | A file with one model per line for `certificate::reference::tool_lean::engines::the_traces_of_each_engine_are_checked`, in place of its fixtures (a sweep) |

A form that repeats a problem of its base form (the same crash, or any `fmt`
refusal) is counted, not reported again. Findings are recorded, not fixed
here. Each signature of the full run has a case in
`generated/corpus/` with its failure mode.

</details>

### Run-time error tests

Each row of `generated/errors/table.txt` pairs a native error with a model that
triggers it. The row gives the source location in `src/explore`, the job to check
and the result each engine should return.

`generated/error_forms.rs` can put the same expression in a branch that runs,
hide it behind a false guard or replace it with a legal expression. Seed `s`
selects row `s % rows`. The first eight rounds fix the inputs and guards.
Later rounds choose them at random.

A cell marked `R !F T` records a known fault. The engine returns `T` where the
test expects `R`. When the engine returns `R`, remove the mark for fault `F`.
The next run will then catch a regression.

<details>
<summary>Error cases and expected outcomes</summary>

The model generator never writes a value that fails at run time, so it never
reaches an error site of an engine. These tests do. On 2026-11-13 six faults of
the Z3 engine were found by hand-written models (three false holds: a record
copy, the `requires` of a recursive function, a `decreases` measure; three
false errors: a bad constant in a range bound, a `choose` over a set that the
encoder cannot list, an overflow behind `||`). Each of these tests finds them.

`error_table::tool_tlc::runtime_errors_have_their_answer_on_each_engine`

In the full profile. Each row: native, TLC and Z3 (`--length 3`) give the answer of the row's cell for its job: the same text and place as native, or the decided difference.

`error_table::tool_apalache::runtime_errors_on_apalache`

Ignored. The same for Apalache.

`error_forms_compile`

In the normal suite. Each planned seed and 64 more print a model that parses and checks.

`error_forms_agree`

This test runs only when requested. It checks one property at a time with
`--property`. The native engine must report the expected error when the
expression runs. The unreachable and legal forms must pass.

TLC, Apalache and Z3 must agree on the error message and location. For overflow,
Z3 and Apalache use mathematical integers, so the property holds. TLC skips
that row. The report lists refusals, timeouts and resource stops separately.

The table omits unreachable errors. A `case` must be exhaustive, and
`functions.to_list` checks its precondition before it can see a negative length.
The table also omits resource limits on `set` and `list.bounded`.

Check `known` in `error_run.rs` for the cases where Z3, TLC or Apalache still
reports a different message or source location.

</details>

```sh
# the planned seeds
scripts/testing/generated_tests.sh planned 600 error_forms_agree
# more seeds
scripts/testing/generated_tests.sh 0..2000 1200 error_forms_agree
scripts/testing/generated_tests.sh 0 0 runtime_errors_on_apalache
TALIA_GEN_ENGINES=symbolic TALIA_GEN_BIN=old/talia cargo test \
  --release --test it generated::error_forms_agree -- --ignored \
  --nocapture
```

Set `TALIA_GEN_BIN` to compare an older binary. If it accepts a case that
should fail, the report says "missed error" and prints the form, seed and command.
Use `TALIA_GEN_SEEDS=<seed>` to replay that case.

## TLC contracts and integration

These commands require the pinned TLC jar. Always use fresh output directories:

```sh
python3 scripts/conformance/validate_contracts.py --out \
  artifacts/contracts-run
python3 scripts/conformance/validate_contracts.py --case indexed_old_key \
  --case choice_updates \
  --out artifacts/choice-run
python3 scripts/conformance/validate_simple.py --out artifacts/simple-run
python3 scripts/conformance/validate_jugs.py --out artifacts/jugs-run
python3 scripts/conformance/validate_handshake.py --out \
  artifacts/handshake-run
```

<details>
<summary>Contract outcomes and graph comparisons</summary>

`cases.json` records actual outcomes, including intentional rejection controls.
Each emitted job must meet its own expectation, and an expected fault must name
the diagnostic in that job's TLC error output.

The missing-key step invariant
uses BFS because pinned TLC's DFID omits the assertion text for this action
property fault. A temporal 2253 report alone is not a verdict: the runner
rechecks the same generated property with a true state-reading guard.
An invalid-domain fixture may correctly produce `Error` or a structural
`Counterexample`; the harness separately reports whether that was the intended
result. These controls do not change the user's `expect` clause semantics.

The Jugs runner uses the normal public model, a call-form equivalent fixture, and
a faulty-pour fixture with a shared execution spec. It checks full graphs against
independent references and validates the shortest witnesses and fault trace.

The handshake runner checks a documented Boolean-payload specialization of public
TwoPhase, with a separately authored lost-guard fault. It compares complete graphs
and invariant/reach/temporal outcomes, without claiming the upstream refinement proof.

The Simple runner compiles the public model and a separately authored faulty
fixture with the shared scenario file. It compares full graphs against independent
TLA+ references. Review the fault fixture as source when the model changes; do not
silently patch it with string replacements.

</details>

<details>
<summary>Generated cases and Lean</summary>

```sh
python3 scripts/conformance/validate_semantics.py --out \
  artifacts/semantics-run
python3 scripts/lean/check_lean.py --out artifacts/lean-proof-run
python3 scripts/lean/check_lean_fairness.py
python3 scripts/lean/check_lean_conformance.py artifacts/semantics-run \
  --out artifacts/lean-graphs-run
```

The generator is intentionally limited: 25 Boolean update plans, four initial
`x/y` combinations, an omitted `z = True`, and two equivalent swap forms. Generated
`.tal` files and actual TLC graphs are retained in the output directory. Three
deliberately wrong emitted artifacts must be detected. This is exhaustive for
that finite family, not for the whole language.

Lean first proves the abstract update rule, then checks observed graph values for
that family. The graph checker recompiles the recorded source files to ensure the
current compiler still emits the exact checked artifacts. It verifies module and
configuration hashes, and retains its generated Lean certificate and logs.

See [proof setup and limits](../proofs/README.md). TLC needs a local RMI socket for breadth-first search. Temporal checks require breadth-first search.

The additional choice family runs with:

```sh
python3 scripts/conformance/validate_choices.py --out artifacts/choice-graphs
```

It compares 96 complete graphs for leaf/outer guards, finite domains and duplicate
alternatives, and rejects dropped-guard/lost-alternative mutations. Test configs
disable deadlock reporting to compare empty explicit Next relations. The standalone
empty-choice BFS/DFID difference is a separate paired contract control.

</details>

<details>
<summary>Check the standalone binary</summary>

```sh
python3 scripts/build/build_compiler.py
python3 scripts/conformance/validate_binary.py --out artifacts/binary-run
./dist/talia --version
```

The smoke check relocates the binary and runs it with an empty `PATH` from a spaced
Unicode working directory. It also compiles a CRLF source with a Unicode filename.
It tests validation, compilation, invalid input, output protection and artifact
agreement between native debug and release builds. This checks packaging; independent
TLC references check behavior. TLC needs Java and the pinned jar.

</details>

## TLA+ importer fixtures

Each module in `tests/fixtures/tla-input/` needs a measurement from SANY, the
parser in `tla2tools-1.7.4.jar`. The fixture audits fail if a measurement is missing.
Set `TALIA_TLC_JAR`, `TALIA_TLA_LIBRARY` and `TALIA_TLC_PINNED` first.

```sh
# every unmeasured module -> measured-folders.json
scripts/tlc/measure_tla_fixtures.sh
# the roots of measured-roots.json again (needs TALIA_TLA_EXAMPLES)
scripts/tlc/measure_tla_fixtures.sh roots
```

<details>
<summary>TLA+ Examples census inputs and tool versions</summary>

Set `TALIA_TLA_EXAMPLES` to the Examples checkout root (preferred) or directly
to its `specifications` directory (legacy). The census, semantic audits and
measurement script all resolve the same directory. Unset or empty leaves the
external corpus out of a local test run. A corpus gate must set the path and
use `TALIA_REQUIRE_TOOLS=1`.

Use the same reference inputs for both census selectors:

| Input | Pin |
| --- | --- |
| Examples checkout | `tlaplus/Examples` at `a997ee6813b7c20951311e3658a8579270d9f306` |
| `TALIA_TLA_LIBRARY` | `.tla` files from `tlaplus/tlapm` `library/` at `5f5037fdd061be5df4a1bd1291cb22d3f43b8f31`, plus the repository's `libraries/tla/community/{Folds,Functions}.tla` |
| `TALIA_TLC_JAR` | TLC 1.7.4, SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88` |
| `TALIA_TLC_PINNED`, first entry | TLC `v1.8.0` release (`tlaplus/tlaplus` tag `v1.8.0`), SHA-256 `b6cd3c359d6b9f5ee8af6699fb8e0e87606cbbff644954fbe79fd8f4b68da6f7` |
| `TALIA_TLC_PINNED`, second entry | `CommunityModules-deps-202610131629.jar`, SHA-256 `36f1431d58b24a9e98614d2e56eed9b4cfd3a089c3f2b986f78572632ed2831d` |

Use absolute paths for Java, the jars and the library. The community source
directory alone does not contain `TLAPS.tla` or the other proof modules.

The released TLC uses library text and its own jar; do not put the
CommunityModules override jar on its runtime classpath. The pinned 1.8 build
uses both jars. Both census selectors check live TLAPS resolution through the
actual judge, and check that the pinned Java override runs. A tool/input
failure is a gate failure, even when it provides no valid TLC verdict to
compare. Only comparisons against a valid TLC verdict enter the parity
tally.

For parallel filtered runs, give each run its own `TALIA_TLA_CENSUS_OUT`
directory instead of sharing `target/tlaimport`.

</details>

<details>
<summary>How the fixture measurements work</summary>

The script runs SANY in each module's directory and writes temporary files to
`target/tla-measure/`. It reads the library from `TALIA_TLA_LIBRARY`, the TLC
jar from `TALIA_TLC_JAR` and the community modules from the remaining entries
of `TALIA_TLC_PINNED` after the first.

Regenerate `semantic/measured-roots.json` and `semantic/measured-folders.json`
with the script. The second file covers modules missing from the first.

`scripts/tlc/tla_roots_to_json.py` replaces absolute paths with placeholders or
relative paths. If an absolute path remains, conversion fails. The instance
probes use `<PROBE>` and `<OUT>` in their saved TLC output.

When the importer disagrees with SANY, check the diagnostic from the audit
before changing the importer. Leave the generated measurements intact.

</details>

## Compiler checks

<details>
<summary>Grammar and checker changes</summary>

Use [grammar/talia.pest](../grammar/talia.pest) and
[the semantic rule map](../grammar/semantics.md) to find the relevant parser or
checker phase. Syntax fixtures should show the complete input, with diagnostics
asserted in `parser.rs`. Keep current compatibility quirks explicit; a test
for current behavior does not mean every quirk is a desirable language design.

For a checker refactor, compare both accepted and rejected inputs against a
pre-change capture. Include inferred global types, complete emitted builds, and
exact diagnostics with locations.

</details>

<details>
<summary>CLI corpus</summary>

```sh
python3 scripts/conformance/validate_compiler_corpus.py --out \
  artifacts/compiler-corpus
```

[compiler/cases.json](compiler/cases.json) explicitly lists accepted source bundles
and rejected bundles with required diagnostic fragments. It checks the public
Simple/Jugs bundles, contracts, and grammar/type fixtures through the CLI. A
rejected input must exit with a diagnostic and leave no output directory.

Each row names one CLI entry. Runtime contracts listed in `fixtures/contracts/cases.json`
must also compile. `compiler/contract-compile-cases.txt` lists the other contract
entries that must compile without running another engine check.

The [approvals model](../examples/public/drafts/approvals.tal) exercises helper functions, pattern matching and sets.

</details>

<details>
<summary>Structural backend qualification</summary>

The canonical compiler uses the structural backend. Use `--backend legacy` only
for explicit comparison; unsupported inputs never silently fall back. The release
profile adds `validate_backend_parity.py` and `validate_backend_faults.py`.

Parity checks preserve job/config/symbol interfaces and source origins while
allowing formatting differences. Compiled ISLE and Rust lowering/planner
mutations use isolated source copies and must produce specific behavioral,
planner, provenance or IR failures; incidental build failures do not count.

The [backend guide](../src/backend/README.md) includes actual IR inspection.

</details>
