# Contributing

You can ask questions and talk through ideas on [Discord](https://discord.gg/4RF8W5gpVp).

Maintainers can open a pull request without an issue.
See [How pull requests work](pull-requests.md) for CI, code review and merge requirements.

External contributors must describe the change in a [GitHub issue](https://github.com/CLAIRBRIDGE/talia/issues)
and wait for a maintainer to agree on the scope before coding. If an issue already exists, comment there.

Changing what a model means, which answers the checker can return, or what an optimization
assumes? Read [When to update a Lean proof](lean-proofs.md) before you edit the implementation.

## Building from a checkout

Install Git, [mise](https://mise.jdx.dev/), Python 3, CMake 3.26 or newer, a C++20 compiler and
either Make or Ninja.

Review [mise.toml](../../mise.toml) before running `mise trust`. It pins Rust 1.99.1 (including
`rustfmt`, `clippy` and `wasm32-unknown-unknown`), Just 1.43.0 and Bun 1.4.3.

Run the following commands from the repository root to install the pinned tools, fetch the Z3
submodule and build `talia`. The first local build compiles Z3 from source and links it statically.
Incremental builds can reuse the library. In CI, [all incoming PRs use the same reviewed Z3 download](pull-requests.md#how-prs-reuse-z3).

```sh
mise trust
mise install
git submodule update --init vendor/z3
mise exec -- cargo install cargo-nextest --version 0.9.150 --locked
mise exec -- just doctor
mise exec -- cargo build --locked --bin talia
./target/debug/talia --version
```

When the pinned Z3 revision changes, run `cargo clean -p z3-sys` for the profile and target you
are building. This removes the old static library before the next build.

If your tests invoke TLC, Apalache or Lean, follow the
[installation guide](../reference/install.md) to set up those tools locally. The WebAssembly
smoke tests also require Node.

## Checking your change

Start with the test unit for the area you changed, then run the static checks and inspect which
tests your diff selects. Replace `parser` with your unit and `BASE` with the commit your branch
starts from. If your shell hasn't activated `mise`, prefix each command with `mise exec --`.

```sh
just test-unit parser
just check
bun scripts/testing/select_tests.ts --changed BASE
just test-changed BASE
```

`just check` runs rustfmt and Clippy across default and feature-gated targets. It also checks
file sizes, test directory layout, comment baselines and the test-hook guard.

Read the list printed by `select_tests.ts` before running `just test-changed`. If a new file has
no matching rule, add one to [tests/test-units.conf](../../tests/test-units.conf).
[Testing and releases](testing-and-releases.md) covers external tools and release qualification
on a single machine.

For new repository tooling, use strict TypeScript on Bun. Keep unit tests beside the module
and test workflow behavior in `tests/workflows/`. Run `just test-ci-scripts` before opening
the pull request. See the [scripts guide](../../scripts/README.md) for examples.

## Pull request rules

Include the checks you ran in your pull request description, and read
[CONTRIBUTING.md](../../CONTRIBUTING.md) for the full policy.

External contributors must link the accepted issue in the pull request description.

### File length

Source files under `src/` stay at or under 500 lines so modules remain small enough for a person to
read end to end. Files that need more room carry explicit per-file caps in
[scripts/ci/file-size-exceptions.txt](../../scripts/ci/file-size-exceptions.txt).

### Code comments

Use a file-level comment to explain how a module is organized. Reserve inline comments for logic
a reader would struggle to infer from the code, including when a coding agent makes the change.

CI enforces a per-file comment baseline that can only shrink by default. Put design decisions
and their rationale in the pull request description or an architecture decision record (ADR).

### Signed commits and coding agents

We encourage coding agents, but a human contributor takes legal and maintenance responsibility
for the work. Sign every commit with `git commit -S`. Add `Signed-off-by` only when you can
personally attest to the work.

We reject non-human signatures and attribution in commits, pull requests and tracked files. Omit
AI `Co-Authored-By` trailers, generated-by lines and session links.

## Commit and release conventions

### Commit messages

Commit headers and pull request titles follow Conventional Commits:

```text
<type>(<scope>): <subject>
<type>(<scope>)!: <subject>
```

Write the subject in imperative mood, lowercase, with no trailing period, and keep the header
at or under 72 characters. Omit `(<scope>)` only when a change spans unrelated areas. Put
rationale in the body and issue links (`Closes #N`, `Refs #N`) or human `Co-Authored-By:`
trailers in the footer.

| Type | Use for |
| --- | --- |
| `feat` | New language feature, engine capability, CLI command or flag, workbench/MCP/LSP feature, or library addition |
| `fix` | Bug fix in semantics, checker, parser, emitter, CLI, workbench, or tooling |
| `perf` | Speed or memory optimization that keeps verdicts and counts unchanged |
| `refactor` | Internal restructuring with no user-visible or semantic change |
| `test` | Regression tests, self-models (`tests/self/`), contract cases, fuzz corpus, or conformance harnesses |
| `docs` | Documentation (`docs/`, `README.md`, `CONTRIBUTING.md`, synced skill docs mirror) |
| `skills` | Agent skills (`skills/talia*`) workflows, patterns, and bundled models |
| `site` | `talia.run` web app (`site/`) layout, components, and site verification |
| `build` | `Cargo.toml`, `Cargo.lock`, `mise.toml`, `vendor/z3`, `tool-stack.conf`, `justfile`, packaging |
| `ci` | `.github/workflows/`, test selection rules, conformance and release automation |
| `chore` | Releases, provenance receipts, and maintenance that does not change shipped behavior |

Use scopes that match the repository layout:

- **Language and compiler:** `parser`, `check`, `modules`, `format`, `emit`, `backend`, `libraries`, `tla-import`
- **Checking and engines:** `native`, `storage`, `symbolic`, `trace`, `certify`, `plan`, `bound`
- **Interfaces and tooling:** `cli`, `lsp`, `mcp`, `serve`, `serve-ui`, `view`, `wasm`, `deps`, `editor`
- **Verification and proofs:** `proofs`, `fuzz`, `conformance`
- **Docs, web and release:** `docs`, `skills`, `site`, `release`, `provenance`

### Breaking changes

Add `!` after the type or scope and a `BREAKING CHANGE:` footer whenever a commit breaks a
surface covered by the [compatibility policy](../reference/compatibility.md) (`.tal` language,
CLI commands/flags/exit codes, `talia-check-v1`, `talia-serve-v1`, compiler `manifest.json`,
release archives, or platform/tool minimums).

```text
feat(cli)!: drop deprecated --legacy-flag

BREAKING CHANGE: --legacy-flag has been removed; use --engine native instead.
Closes #142
```

Talia is in beta. The language and command line may change before 1.0.
Keep the language syntax and semantics fixed across `0.7.x` patches. Document breaking
changes in the changelog and explain how to migrate. From `1.0.0-rc.1`, only defect fixes
justify breaking changes. From `1.0.0`, breaking changes require a major release (`X.0.0`).

### Special commits and branches

- **Branch names:** use `<type>/<short-slug>` (for example `fix/symbolic-map-quantifier` or
  `perf/native-level-spill`), or `land/<short-slug>` when landing with a `ci.yml` join receipt.
- **Provenance receipts:** commit `chore(provenance): join receipt` or
  `chore(provenance): release receipt` as a standalone final commit touching only
  `.github/provenance.json`. Any later edit to the tree invalidates the signature.
- **Release prep:** commit `chore(release): prepare <version>` to update all version-locked
  files together (`Cargo.toml`, `Cargo.lock`, `scripts/install.sh`, `CITATION.cff`, `CHANGELOG.md`, and
  [changelog.md](changelog.md)).
- **Docs sync:** edits under `docs/learn/` or `docs/reference/` must re-sync the offline skill
  docs mirror with `bun scripts/ci/sync_skill_docs.ts` in the same commit or pull request.

### Releases and tags

Releases follow semantic versioning and use signed annotated tags named `v<version>`.
For Talia 0.7, the version is `0.7.0` and the tag is `v0.7.0`. Never move or rewrite a
published tag.

Keep the following files in sync when preparing `<version>`.

1. `Cargo.toml` (`version = "<version>"`), `Cargo.lock` and `CITATION.cff`
2. `scripts/install.sh` (`TALIA_VERSION:-<version>`)
3. Finalized `## <version>` headings in `CHANGELOG.md` and [changelog.md](changelog.md)

Add a changelog bullet for every user-visible `feat`, `fix`, `perf`, or `BREAKING CHANGE`
under the relevant section (`The language`, `Checking`, `Tools around the checker`, or
`Breaking changes`). Leave internal `refactor`, `test`, and `ci` changes out of the changelog
unless they change a supported platform or pinned tool version.

Standard release sequence (see the [release procedure](../reference/release-procedure.md) for
every approval gate and verification step):

1. Merge `chore(release): prepare <version>` into `main`.
2. Run `just qualify-release` on Linux x64 and **Release qualification** with
   `qualify=true` on both ARM64 platforms for the same merged tree.
3. Review the [three reports](../reference/release-procedure.md#making-a-receipt),
   sign the receipt and land `chore(provenance): release receipt` on `main`.
4. Run `just provenance-verify release --require-platforms` on the commit to tag. Then create and push the
   signed tag (`git tag -s v<version> -m "Talia v<version>"`).
5. Approve the `release` environment, verify draft archives and `SHA256SUMS` on clean hosts,
   publish the draft, approve the `site` environment, and verify `https://talia.run/install`.
