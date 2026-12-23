# How pull requests work

**Contributing from a fork?** Agree on the scope in an [issue](https://github.com/CLAIRBRIDGE/talia/issues)
before coding. Link that issue in the pull request. **Maintainers** can open a pull request directly.

Sign each commit with `git commit -S`. In the [PR template](../../.github/PULL_REQUEST_TEMPLATE.md),
describe what changes for users and list the checks you ran. For a change to a checker rule or
optimization, explain [which Lean proofs apply](lean-proofs.md).

## Follow an engine change

Suppose you edit the native search. The changed files determine which checks run.
The branch and the people involved determine where CI runs them and how it gets Z3.

<!-- figure:PullRequestFigure -->

The **classify** job reads the changed paths and selects checks. In parallel, **provenance**
looks for a signed test receipt covering the source. Fork PRs always run without a receipt.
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

## Why a build compiles Z3

| Run | Linux builder | Where Z3 comes from |
| --- | --- | --- |
| Fork or other contributor PR | GitHub | Pinned source |
| Maintainer PR in this repository | Blacksmith when configured | Actions cache |
| Protected push to `main` | Configured runner | Private R2 |

CI treats a PR as a maintainer PR only when its branch is in this repository, both the author
and the actor are on the maintainer list, and the same actor starts the run or rerun.
Approving a fork run lets it start. It still uses the fork settings.

A trusted build checks the R2 archive and saves only the verified ZIP for later PRs.
PRs receive no R2 keys. The PR checks the archive against the pin for its platform and toolchain.
CMake checks the build settings before it installs the library. If either check fails or the archive is
missing, CI builds Z3 from source. A new pin or cache eviction can trigger a source build
until a trusted build saves the ZIP again.

Look for **Z3** in the job summary. Cargo can print `Compiling z3-sys` even when CMake
installs a prebuilt library. The summary tells you whether CMake reused Z3 or built it.

## What blocks a merge

1. **Approval to run.** If GitHub holds a fork workflow for approval, a maintainer reviews
   the proposed code and workflow changes before allowing the jobs to run.
2. **CI result.** Open the first failed job to see the error. Push the fix to the same branch.
   The required check must pass for the updated PR, including an administrator's PR.
3. **Code review.** The normal rule requires one approving review. An administrator can
   bypass that review through a PR. The CI requirement still applies.

If the PR edits a workflow, review that diff before you approve the run. GitHub runs the PR’s
copy of the workflow. Check any changes to test selection, signing keys and the receipt verifier.

After merge, CI checks the push against the previous `main`. It tests what landed on the
protected branch and can refresh the Z3 cache. Merging does not publish a release.
[Release qualification](testing-and-releases.md#release-qualification) is a separate run.

## Maintainer settings

Set `TALIA_CI_RUNNER` to choose the default runner provider. List numeric GitHub user IDs
in `TALIA_CI_MAINTAINER_IDS`, separated by commas without spaces. If a maintainer PR uses
GitHub unexpectedly, check both IDs and who requested the rerun.

For [Z3 cache setup](../reference/release-procedure.md#optional-z3-cache), point
`TALIA_Z3_TRUSTED_REF` at the protected branch. Only a build that verifies an R2 download
can supply the ZIP. GitHub lets fork workflows read base-branch caches, so treat the
ZIP as public. Keep the R2 credentials in the protected environment.
