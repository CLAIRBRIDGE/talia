# Contributing to Talia

## Before you start coding

If you have a question or want to talk through an idea, join us on [Discord](https://discord.gg/4RF8W5gpVp).

Maintainers can open a pull request without an issue.
See [How pull requests work](docs/development/pull-requests.md) for CI, code review and merge requirements.

External contributors must describe the change in a [GitHub issue](https://github.com/CLAIRBRIDGE/talia/issues)
and wait for a maintainer to agree on the scope before coding. If an issue already exists, comment there.
Link the accepted issue in your pull request. We close external pull requests without an accepted issue.

The repository can require a maintainer's approval before the checks of a pull request from a fork start. With that
setting the checks show as waiting until a maintainer approves the run.

## Before you open the pull request

Build Talia and run the checks for the parts you change.

If you change a language rule, a checker guarantee or an assumption behind an optimization,
read [When to update a Lean proof](docs/development/lean-proofs.md). Explain which theorems
cover your change and how you checked the implementation.

## Build

Install Rust, Cargo, CMake 3.26 or newer, a C++20 compiler, Python 3 and Make or Ninja. Then build
the native program:

```sh
git submodule update --init
cargo build --locked --bin talia
```

After a change to the pinned Z3 revision, run `cargo clean -p z3-sys` for the
profile and target you build, then rebuild so Cargo does not reuse the old library.

The build links Z3 into Talia. The optional TLC, Apalache and Lean checks need their respective tools. See
[installation](docs/reference/install.md) and [the release procedure](docs/reference/release-procedure.md).

## Check your change

Install Just, Bun 1.4.3 and cargo-nextest. Replace `BASE` with the commit your branch starts from.

```sh
cargo install just --version 1.43.0 --locked
just check
bun scripts/testing/select_tests.ts --changed BASE
just test-changed BASE
```

If a path has no rule, add one to `tests/test-units.conf`. Use `just test-unit parser` to run one unit.
For new repository scripts and their tests, use strict TypeScript on Bun. Keep shell steps
short and put decisions in testable functions. See the [scripts guide](scripts/README.md)
for where to put the code and run `just test-ci-scripts` to check it.

Use `just test-unit symbolic:tool_z3` to run the symbolic tests that require Z3.
Tool-specific units use the full nextest profile, but their filters select only the named unit and tool.
Set `TALIA_REQUIRE_TOOLS=1` if a missing tool must fail the run.
CI selects further checks from the files you changed. See
[Choosing a workflow](docs/development/testing-and-releases.md#choosing-a-workflow)
for when to run Release qualification on another platform.

## Comments and commits

Do not add code comments. `scripts/ci/check_comments.ts` fails when a file has more comment lines than its entry in
`scripts/ci/comment-baseline.json`, and the baseline can only go down. Explain a design decision in the pull request
instead. Help text that clap prints from `///` lines under `src/cli` is not counted.

Sign your commits with `git commit -S`. Sign off your own commits when you can attest to them. Do not add AI
attribution lines, session lines, or session links to commits, pull requests, or files. Do not add non-human
`Co-Authored-By` lines.

### Commit format

Use Conventional Commits for commit headers and pull request titles:

```text
<type>(<scope>): <subject>
<type>(<scope>)!: <subject>
```

Keep headers at or under 72 characters, in imperative mood, lowercase, with no trailing period. Omit `(<scope>)` only
for cross-cutting changes.

- **Types:** `feat`, `fix`, `perf`, `refactor`, `test`, `docs`, `skills`, `site`, `build`, `ci`, `chore`.
- **Scopes:**
  - Language and compiler: `parser`, `check`, `modules`, `format`, `emit`, `backend`, `libraries`, `tla-import`
  - Checking and engines: `native`, `storage`, `symbolic`, `trace`, `certify`, `plan`, `bound`
  - Interfaces and tooling: `cli`, `lsp`, `mcp`, `serve`, `serve-ui`, `view`, `wasm`, `deps`, `editor`
  - Verification and proofs: `proofs`, `fuzz`, `conformance`
  - Docs, web and release: `docs`, `skills`, `site`, `release`, `provenance`
- **Breaking changes:** add `!` after the type/scope and a `BREAKING CHANGE:` footer whenever a change breaks a surface
  covered by [docs/reference/compatibility.md](docs/reference/compatibility.md).
- **Special commits:**
  - Provenance receipts (`chore(provenance): join receipt`, `chore(provenance): release receipt`) must be standalone
    final commits touching only `.github/provenance.json`.
  - Release prep (`chore(release): prepare <version>`) updates `Cargo.toml`, `Cargo.lock`, `scripts/install.sh`,
    `CITATION.cff`, `CHANGELOG.md`, and `docs/development/changelog.md` together.
  - Edits under `docs/learn/` or `docs/reference/` must re-sync `skills/talia/references/docs/` with
    `bun scripts/ci/sync_skill_docs.ts` in the same commit or pull request.

### Branches and releases

- Name branches `<type>/<short-slug>` (or `land/<short-slug>` when using `ci.yml` join provenance receipts).
- Versions follow the [compatibility policy](docs/reference/compatibility.md). Talia 0.7 is in beta and uses
  version `0.7.0`.
- Release tags are signed annotated tags named `v<version>` (for example `v0.7.0`). Never move or rewrite a
  published tag.
- Every user-visible `feat`, `fix`, `perf`, or `BREAKING CHANGE` adds a bullet to `CHANGELOG.md` and
  `docs/development/changelog.md`. See [docs/development/contributing.md](docs/development/contributing.md) and
  [docs/reference/release-procedure.md](docs/reference/release-procedure.md) for the full release flow.
