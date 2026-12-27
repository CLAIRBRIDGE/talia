# How pull requests work

**Contributing from a fork?** Agree on the scope in an [issue](https://github.com/CLAIRBRIDGE/talia/issues)
before coding. Link that issue in the pull request. **Maintainers** can open a pull request directly.

Sign each commit with `git commit -S`. In the [PR template](../../.github/PULL_REQUEST_TEMPLATE.md),
describe what changes for users and list the checks you ran. For a change to a checker rule or
optimization, explain [which Lean proofs apply](lean-proofs.md).

## Writing pull request descriptions

Write pull request descriptions for a human reviewer, whether you write them yourself or use a
coding agent. Start with one or two plain-English sentences summarizing what changed for users or
maintainers and why, followed by 2 to 4 short scannable bullets when there are multiple parts.

Keep the description easy to scan. Avoid both file-by-file diff dumps and dense multi-paragraph
walls of prose. Avoid staccato fragments, formulaic openings, and clusters of inline code spans;
include a filename, flag, or symbol only when the reviewer actually needs the exact name. Record
the exact commands and results for the checks you ran under **How you checked it**.

## Follow an engine change

**All incoming PRs download Z3 from `z3.talia.run`.** With Blacksmith configured,
both run the Linux build and tests on Blacksmith.

For a fork PR from an external contributor, a maintainer reviews the diff and selects
**Approve workflows to run**. GitHub holds the entire run until then. A maintainer’s
PR from this repository starts automatically.

<!-- figure:PullRequestFigure -->

Two jobs start on GitHub runners. **classify** reads the changed paths and selects checks. **provenance**
looks for a signed test receipt covering the source. A receipt lets CI skip tests that already passed.
Fork PRs run those tests even when they reuse the prebuilt Z3 library.
Open the run summary to see which checks CI selected. A grey job can be an expected skip.

- **Text only.** An edit to `CONTRIBUTING.md` skips the native build.
- **Documentation.** A prose edit can take the page checks alone. Some pages supply test inputs.
  For example, changing a tutorial model can select tests that read that model.
- **Engine.** Without a receipt, the Linux builder compiles the CLI, checks Wasm and prepares
  the selected tests. When CI splits the suite, each test job downloads the same build.
  The jobs wait for that build, then run in parallel. Some tests get a runner to themselves
  because they measure memory or time.

To run the affected tests locally, use your base branch in place of `main` if it differs.

```sh
just test-changed main
```

To preview the selection without running the tests, use
`bun scripts/testing/select_tests.ts --changed main`.

## How PRs reuse Z3

An approved PR from a fork, a maintainer PR, a push to `main`, and **Release qualification** all use the same
downloads. The build looks up its platform and compiler in
[the list of reviewed Z3 archives](../../scripts/z3/z3-pins.json). It downloads the ZIP
directly from `z3.talia.run` and checks its SHA-256 digest. CMake checks the build options
before it links the library. No R2 key is needed.

If the build has no matching pin, the download fails or the library is incompatible,
CI compiles the pinned Z3 source. Workflows running inside a fork repository skip `z3.talia.run`
for both the source pack and compiled libraries, fetching and compiling Z3 from upstream source.
Opening a PR from that fork runs CI in the upstream repository once approved.

CI and qualification also need Z3’s source tree to check the build options. They read the
`vendor/z3` commit from Git and download the same source pack on all three
platforms. They check the pack’s SHA-256 digest and verify the Git objects
before checkout. If the commit has no reviewed pack or the download fails
verification, the job shallow-fetches just that commit from upstream.

Look for **Z3** in the job summary. Cargo can print `Compiling z3-sys` even when CMake
installs a prebuilt library. The summary tells you whether CMake reused Z3 or built it.

## What blocks a merge

1. **Approval to run.** If GitHub holds a fork workflow for approval, a maintainer reviews
   the proposed code and workflow changes before allowing the jobs to run.
2. **CI result.** Open the first failed job to see the error. Push the fix to the same branch.
   The required check must pass before merge. A repository administrator can bypass it through
   a PR only with a stated reason recorded on the pull request.
3. **Code review.** The normal rule requires one approving review. An administrator can
   bypass that review through a PR.

If the PR edits a workflow, review that diff before you approve the run. GitHub runs the PR’s
copy of the workflow. Check any changes to test selection, signing keys and the receipt verifier.

After merge, CI checks the push against the previous `main`. It tests what landed on the
protected branch. Merging does not publish a release.
[Release qualification](testing-and-releases.md#release-qualification) is a separate run.

## Maintainer settings

In a public repository, open **Settings → Actions → General** and select
**Require approval for all external contributors**. GitHub enforces this before CI starts.
See [GitHub’s fork approval guide](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/approve-runs-from-forks).

Set `TALIA_CI_RUNNER` to `blacksmith` for builds, tests, Workbench and Lean proofs.
Classification, receipt verification, page checks and **CI result** run on GitHub.
With `github` or an unset variable, they run on GitHub. Pull requests never use the
private VM. If the setting is `vm`, PRs use GitHub.

See [Z3 cache setup](../reference/release-procedure.md#optional-z3-cache) for how
maintainers review new libraries and make them available to CI.
