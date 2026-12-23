# How pull requests work

**Contributing from a fork?** Agree on the scope in an [issue](https://github.com/CLAIRBRIDGE/talia/issues)
before coding. Link that issue in the pull request. **Maintainers** can open a pull request directly.

Sign each commit with `git commit -S`. In the [PR template](../../.github/PULL_REQUEST_TEMPLATE.md),
describe what changes for users and list the checks you ran. For a change to a checker rule or
optimization, explain [which Lean proofs apply](lean-proofs.md).

## Follow an engine change

Suppose you edit the native search. The changed files determine which checks run.
For a fork PR from an outside contributor, a maintainer first reviews the diff and selects
**Approve workflows to run**. GitHub holds the entire run until then, including classification.
A maintainer opening a PR from this repository skips that step.

<!-- figure:PullRequestFigure -->

Two jobs start on GitHub runners. **classify** reads the changed paths and selects checks. **provenance**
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

## Where builds run

With `TALIA_CI_RUNNER=blacksmith`, both fork and maintainer PRs use Blacksmith for the
Linux build, test jobs, Workbench and Lean proofs. Page checks and the final **CI result**
run on GitHub. Rerunning a job uses the same rules.

## When CI compiles Z3

| Run | First place CI looks for Z3 | If the ZIP is missing or fails verification |
| --- | --- | --- |
| Any pull request | Actions cache on the base branch | Build from pinned source |
| Protected push to `main` | Private R2 bucket | Build from pinned source |

A protected build verifies the R2 download and saves only that ZIP in the Actions cache.
Every PR can reuse it without R2 credentials. CI checks the archive against the pin for
the platform and toolchain. CMake checks that the library matches the build settings.

The first PR after a pin change may compile Z3. The next protected build can populate
the cache for later PRs. Cache eviction can also cause a rebuild.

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

In a public repository, open **Settings → Actions → General** and select
**Require approval for all external contributors**. GitHub enforces this before CI starts.
See [GitHub’s fork approval guide](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/approve-runs-from-forks).

Set `TALIA_CI_RUNNER` to `blacksmith` to use Blacksmith for builds and tests.
With `github` or an unset variable, they run on GitHub. Pull requests never use the
private VM. If the setting is `vm`, PRs use GitHub.

For [Z3 cache setup](../reference/release-procedure.md#optional-z3-cache), point
`TALIA_Z3_TRUSTED_REF` at the protected branch. Only a build that verifies an R2 download
can supply the ZIP. GitHub lets fork workflows read base-branch caches, so treat the
ZIP as public. Keep the R2 credentials in the protected environment.
