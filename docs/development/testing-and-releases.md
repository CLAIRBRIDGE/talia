# Testing and releases

Put a regression test where it can reproduce the failure. For example, a diagnostic needs a
source location, while a change in language semantics needs a model that several engines can
check. [`tests/README.md`](../../tests/README.md) describes the full suite.

| Change kind | Where to add tests |
| --- | --- |
| Diagnostics | Matching module under `tests/it/` with assertions on source line and column. |
| Language or engine semantics | Case in [tests/fixtures/contracts/cases.json](../../tests/fixtures/contracts/cases.json) so native, TLC, and symbolic engines run on the same model. |
| Concurrent protocols or storage | Matching self-model under `tests/self/` and its mutation harness in `tests/it/native/*_model.rs`. |

If the change affects a rule or an assumption behind it, see
[When to update a Lean proof](lean-proofs.md). The test selector follows file paths.
It cannot tell whether a theorem still describes the implementation.

## Choosing a workflow

CI checks what changed. **Release qualification** checks how a release build
behaves on a particular platform. For example, if you change how Talia measures
memory, run the affected tests on Linux and macOS before relying on the result.

### CI

[How pull requests work](pull-requests.md) shows how CI chooses a runner and when it can reuse Z3.

CI runs on pull requests and pushes to `main`. It selects checks by changed path. To try
the selection locally, run `just test-changed main`. For a manual CI run, supply
the base commit’s full SHA or leave `base` empty for the default suite.

For engine changes, CI builds the CLI with `ci-release` and runs selected Rust
tests on Linux x64 with `test-fast` and test hooks. It can also select Lean
proofs, certificate tests, report models and symbolic seeds. **CI result**
covers the selected jobs.

### Release qualification

Run this workflow by hand on the revision you want to test. You can start it
without waiting for CI.

- **Diagnose a failure.** Leave `qualify` off. Choose a platform and set a Nextest
  `filter` or [list exact failures in `focus`](../../tests/README.md#release-qualification).
  Leave both empty for all eligible Rust tests. This mode excludes Lean and
  produces no release evidence.
- **Qualify a release.** Choose a protected branch in `CLAIRBRIDGE/talia`.
  Set `qualify` to `true` and leave both filters empty. The default `non-local` runs Linux ARM64 and
  macOS ARM64. You can repeat just one platform on the same source tree.
  Each runs the full release suite including Lean, the tests that hooks add,
  a build identity check and the [conformance supplement](#conformance-profiles-on-one-host).

### Release

A maintainer runs `just qualify-release` on Linux x64 for the same tree,
reviews all three platform reports and signs the
[release receipt](../reference/release-procedure.md#provenance-receipt).
Pushing a `v*` tag starts Release. A maintainer can also run it manually on
the tag. Release verifies the receipt before building the three native packages.
It checks the packaged executables and prepares a draft for
[review and publication](../reference/release-procedure.md#publish).

## Selecting tests for a diff

[scripts/testing/select_tests.ts](../../scripts/testing/select_tests.ts) matches each changed path against
[tests/test-units.conf](../../tests/test-units.conf). The first matching rule selects the
initial test units. Every matching `+` rule adds to that set, which can include Rust tests,
Bun tests beside the TypeScript scripts and in `tests/workflows/`, Python tests under `tests/python/` and checks such as the site build.

Preview the selection before running it. You can run individual units while working on a change,
then use `just test-changed` for the full selection.

```sh
bun scripts/testing/select_tests.ts --changed HEAD
just test-unit ci_scripts
just test-unit parser
just test-changed HEAD
```

- `HEAD` selects uncommitted working-tree changes, including untracked files not ignored by Git.
- A branch base commit covers all commits on your feature branch.
- `A..B` compares two revisions directly.

## Build features and nextest profiles

Cargo profiles control code generation and Cargo features control which code goes into `talia`. The
profiles in `.config/nextest.toml` control which tests run against that binary.

| Cargo profile | Settings vs `release` | Intended use |
| --- | --- | --- |
| `release` | `codegen-units = 16` | Release qualification (`gate.yml`), `just qualify-release`, `just provenance-join` and Release checks. |
| `ci-release` | Inherits `release`, `codegen-units = 16` | Routine CI CLI builds, Clippy, hook checks, WASM parity, site record checks, and platform smoke checks without `test-hooks`. |
| `test-fast` | Inherits `release`, `opt-level = 2`, `codegen-units = 16`, `incremental = true` | Local and CI selected test suites (`just test-changed`, `just test-unit`) with `--features test-hooks`. |
| `release-hooks` | Inherits `release` (`codegen-units = 16`) | Hook-only release qualification (`just test-hooks-only`, `just test-release`, release `symbolic-seeds`). |
| `dist` / `wasm-release` | Inherits `release`, LTO enabled, `codegen-units = 1` | Shipped distribution and browser `talia.wasm` builds. |

Use `ci-release` locally when you want an optimized CLI binary in its own build directory without `test-hooks`. Pass `TALIA_BIN` to reuse that binary in `just wasm-check`
or `just site-check` (leaving `TALIA_BIN` unset keeps the default `release` build in `just wasm-check`
and `test-fast` in `just site-check`):

```sh
cargo build --profile ci-release --locked --bin talia
TALIA_BIN=target/ci-release/talia just wasm-check
```

Selected tests use Cargo's `test-fast` profile with `test-hooks` enabled so tests can force
events such as disk spills. Release and `ci-release` binaries omit those hooks. Choose a command
below to check the release configuration or isolate tests that depend on hooks.

| Command | What it runs |
| --- | --- |
| `cargo nextest run --release --locked` | Release build with the default nextest filter, skipping external tool modules. |
| `just test-default` | Release build without `test-hooks`, running the full nextest profile including tool modules. |
| `just test-hooks-only` | Compares the test lists with and without `test-hooks` and runs only the tests that enabling the feature adds. |

Target a single area with a specific external tool by joining them with a colon. Set
`TALIA_REQUIRE_TOOLS=1` to fail instead of skipping when TLC, Apalache, or Lean is missing locally
(Z3 uses the statically linked library).

```sh
TALIA_REQUIRE_TOOLS=1 just test-unit trace:tool_tlc
just test-unit symbolic:tool_z3
```

## Conformance profiles on one host

Test selection depends on the diff. A conformance profile always runs the same stages and saves
their logs along with a `profile.json` that records input SHA-256 hashes. Preview the commands
with `--list` and use a fresh output directory for the run.

```sh
python3 -B scripts/conformance/check_conformance.py --profile fast --list
just conformance fast artifacts/fast
```

| Profile | What it runs |
| --- | --- |
| `fast` | Full release nextest suite, Bun CI tests, Python tooling tests, public source provenance, and the compiler corpus. |
| `expanded` | Everything in `fast`, plus emitted TLA+ syntax checks, contract suites, and native-vs-TLC and symbolic-vs-Apalache differential runs. |
| `release` | Everything in `expanded`, plus backend parity, compiled backend-fault mutants, Lean proofs, and standalone binary validation. |

A passing profile covers only the host that ran it. Qualification runs the
full Nextest suite separately. It pairs that result with `release-supplement`,
which runs every other stage of `release` in the same order. A supplement alone
cannot qualify a platform.

For a standalone [release dry run](../reference/release-procedure.md#host-qualification-and-packaging),
expect `qualification_complete` to be true. Publication reuses signed test results
and runs the package checks separately.

## Which checks run in CI?

For a page layout or prose edit, CI builds a static preview from the committed recordings.
It checks links, types, the installer and the offline documentation mirror. You can run
`bun run verify:pages` in `site/` after installing dependencies. This preview omits the
interactive engine.

When the engine changes, CI uses the CLI it built for the Linux tests to compare the
committed recordings and example reports. Changes to model blocks, demo data or the
installer also run the full site check with WASM. Release packages a checked site archive
for each tag, and `site-deploy.yml` can also deploy updated docs from protected `main`
while pinning a published stable release's verified `/install` script and `talia.wasm`.

Run `just test-ci` to lint the workflows and exercise routing, receipt verification,
packaging, recovery and cache tests locally. The **CI result** job checks whether
every job selected for the change succeeded.

## Local receipts and CI verification

To avoid repeating long Linux x64 runs on hosted CI, a maintainer can run a qualification tier on a
clean tree and commit a signed `.github/provenance.json` as the final commit. Any later edit to the
covered tree invalidates the receipt.

| Tier | Command and covered checks |
| --- | --- |
| `join` | `just provenance-join BASE` runs `just check`, `just test-join BASE`, `just wasm-check`, and `just check-release-hooks`. |
| `release` | `just qualify-release` runs `just test-default`, `just test-hooks-only`, the storage suite, the conformance supplement, the Lean library check, symbolic seeds and fuzz replay on Linux x64. Set `RUNNERS`, `BUILD` and `OUT` for the required storage run. |

### How CI verifies a receipt

For a pull request, CI takes the verifier and allowed signers from the base commit. For a push,
it uses the commit before the push. A join receipt must name that same comparison commit.
Release verification uses the tip of the default branch.

A valid receipt lets CI skip duplicate Linux tests while retaining Linux build checks. CI
ignores receipts on fork pull requests and manual CI runs. Forks can still
[download the reviewed Z3 library](pull-requests.md#how-prs-reuse-z3). Every release tag needs a valid
release receipt covering all three platforms.

The [release procedure](../reference/release-procedure.md#provenance-receipt) lists the signing
commands and the steps that require maintainer approval.
