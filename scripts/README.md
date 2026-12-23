# Talia scripts

Run `just --list` at the repository root for common tasks. To see which tests a change selects, run
`bun scripts/testing/select_tests.ts --changed BASE`, replacing `BASE` with the branch or commit to compare against.

## Adding a script

Use **strict TypeScript on Bun** for new tools and their tests. Check for an existing module
to extend first. You can fix or retire an existing Python tool without porting it.

1. Put the module in the directory that owns the work. Keep shell and workflow YAML to
   invoking commands. Put decisions such as runner selection in typed functions.
2. Pair the module with a `.test.ts` file, as in [plan.ts](ci/plan.ts) and
   [plan.test.ts](ci/plan.test.ts). Cover both valid inputs and failures. Use
   [tests/workflows](../tests/workflows/) for checks that cross jobs or actions.
3. Check [the selection rules](../tests/test-units.conf). Run `just test-ci-scripts` from
   the repository root for type checking, lint and tests. Bun alone runs the code without
   checking its types.

`just test-ci-scripts` checks for new Python tools in the working tree, including untracked
files. To check the whole branch, run `bun scripts/ci/check_scripts.ts BASE` with the commit
you branched from. Pull requests check the committed changes before starting a build.
The check covers the repository root, `scripts/` directories, `.github/`, `tools/` and
`tests/`. It needs Git history, so a source archive skips this step.

## Where scripts live

| Directory | What lives here |
| --- | --- |
| [build](build/) | Compiler builds, native tool discovery and the WebAssembly smoke test |
| [ci](ci/) | Workflow planning, job results, repository checks, test hook filters, baselines and the offline documentation sync |
| [conformance](conformance/) | [Conformance profiles](conformance/check_conformance.ts), model comparisons and compiler checks |
| [lean](lean/) | The Lean reference build, proofs and dependency checks |
| [release](release/) | Release archives, provenance, platform compatibility and dry runs |
| [testing](testing/) | Test selection, generated tests and constant evaluation comparisons |
| [tlc](tlc/) | TLC setup, graph readers, regression models and TLA+ fixtures |
| [z3](z3/) | The CMake wrapper, prebuilt archives, checksum pins and census tools |
| [third_party](third_party/) | Licenses and rebuild instructions bundled with releases |

[install.sh](install.sh) stays at the top level because the website serves it at `talia.run/install`.

For packaging, see [Host qualification and packaging](../docs/reference/release-procedure.md#host-qualification-and-packaging).
[`zig-requirements.txt`](release/zig-requirements.txt) pins the Linux linker distribution
and its download checksums. The [compatibility check](release/glibc_floor.ts) inspects
the finished executable with `objdump -p`.

## Read a job's resource report

The job summary lists measured steps, including failed steps. Each step also prints one
`Step resources` JSON line with separate user and system CPU seconds. The total covers
only the listed steps. Use the provider's job record for billing and setup time.

Mean cores equal CPU seconds divided by elapsed seconds. CPU percent divides that
result by the logical CPU count. Bun reads the operating system's child counters.
On Linux, these counters include processes that the shell and its children waited for.
Peak resident memory (RSS) is the largest single process peak. Linux RAM left is the
smaller of `MemAvailable` and the unused part of each visible cgroup v2 memory limit.
On macOS the report uses free RAM. Descendant coverage and RSS units remain unverified
there, so the report omits macOS RSS. A requested RSS comparison shows unavailable.
The tool samples RAM and disk space at both ends of the step and every five seconds.
It can miss a short peak. A forced stop can prevent a final report.

The shell runs in a new process group. On cancellation, the tool sends the signal
to the group and gives it one second to stop before it sends SIGKILL. On Linux it
also checks the process tree for separate groups for up to 250 ms before sending
signals. It can miss groups that detach during the scan or hide their process data.

To flag regressions, set the repository variable `TALIA_STEP_BUDGETS` to a JSON object.
Copy the key from the summary heading and append a period and the step name.
For example, a 25 second Clippy budget on a 16 CPU Blacksmith Linux x64 runner
for a pull request would use
`{"fast.pull_request-blacksmith.linux.x64.16.clippy":{"maxSeconds":25}}`.

Choose comparable runs with the same test scope, profile and cache state before setting
budgets. Each entry accepts positive values for `maxSeconds`, `minCpuPercent` (up to
100), `maxRssMiB`, `minRamMiB` and `minDiskMiB`. Leave the variable empty to collect
measurements without comparisons. A missed budget produces a warning. The original
command determines whether the step passes.

To measure a new step after Bun setup, set `shell: bun scripts/ci/measure.ts step-name "{0}"`.
Use this shell for Bash steps that receive no credentials. Put the report step from
`ci.yml` at the end of the job so that failures also produce a summary.
