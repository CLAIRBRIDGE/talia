# Check in CI

Use the exit code from `talia check` to decide whether a CI job passes. Keep the JSON report so
you can tell which property failed or why a search stopped. The `check`, `view` and `eval`
commands all support JSON output.

If a coding agent runs the checks, the [agent setup guide](set-up-your-agent.md) covers skills,
`talia mcp` and `AGENTS.md`.

## Exit codes

| Code | Meaning | What to do |
| --- | --- | --- |
| `0` | Every selected job matched its expectation (or a bounded check found no violation with `matched: null`). | Continue. |
| `1` | A job did not match, `fmt --check` found a difference, or the search stopped at a state budget, time budget, timeout, or memory limit (even when decided jobs matched). | Read the report and check top-level `stopped` in JSON to distinguish a mismatch from a budget/timeout/memory stop. |
| `2` | The model did not load, an argument was wrong, or `--graph-dir` failed to write after checking. | Fix the source, command, or output path. |
| `70` | Internal Talia error (a bug in Talia, not in the model), with a full report. | Report the error output. |
| `101` | Talia couldn't write its error report, or the system denied a memory request and the built-in Z3 solver terminated the process. See [Known limits](../reference/known-limits.md#symbolic-engine-z3). | If memory was short, give the run more memory. If not, report the error output. |
| `130` | Ctrl-C or `SIGTERM` stopped the check. | Run it again. |

The `expect` clauses determine which outcomes count as success. If a spec says `expect Counterexample` and the
property fails, that job matches. The command exits `0` if the other selected jobs also match
and the search completes.

A search that stops early can leave every decided job with a matching result. In that case look
for `stopped` at the top of the JSON report. It appears only on an early stop and gives the
reason.

## Run Talia in CI

This GitHub Actions workflow checks formatting before it runs the tutorial's order model on
each push and pull request.

```yaml
name: Check the model
on: [push, pull_request]

jobs:
  check:
    runs-on: ubuntu-latest
    env:
      TALIA_VERSION: 0.7.0  # pins the release that the installer gets
    steps:
      - uses: actions/checkout@v4
      - name: Install Talia
        run: |
          curl -fsSL https://talia.run/install | sh
          echo "$HOME/.local/bin" >> "$GITHUB_PATH"
      - name: Format
        run: talia fmt --check .  # fails the build if formatting differs
      - name: Check
        run: talia check --timeout 900 orders-run.tal  # 15 minutes per scenario
```

The workflow pins a release with `TALIA_VERSION`. If you prefer to verify the archive yourself,
follow the manual download steps in [installation](../reference/install.md).

### With Docker

If you prefer not to run the install script in CI, run the published multi-architecture container
image (`x86-64` and `ARM64`) with `docker run`:

```yaml
name: Check the model
on: [push, pull_request]

jobs:
  check:
    runs-on: ubuntu-latest
    env:
      TALIA_IMAGE: ghcr.io/clairbridge/talia:0.7.0
    steps:
      - uses: actions/checkout@v4
      - name: Format
        run: docker run --rm -v "$PWD:/work:ro" "$TALIA_IMAGE" fmt --check .
      - name: Check
        run: docker run --rm -v "$PWD:/work:ro" "$TALIA_IMAGE" check --timeout 900 orders-run.tal
```

The image is distroless (no shell, non-root user, `ENTRYPOINT ["/usr/local/bin/talia"]`,
`WORKDIR /work`), so call it with `docker run` rather than a GitHub Actions `container:` block.
It includes the native checker and linked Z3 solver and omits Java, TLC, Apalache and Lean. See
[Docker](../reference/install.md#docker) for details.

Allow enough time for every scenario. On the native engine, `--timeout` applies separately to
each scenario. The default is 60 s, so N scenarios can take N times as long. The workflow
allows 15 minutes per scenario. Use `--max-millis` for a single deadline on the whole command.
A timeout gives exit status `1`.

In a container, set `--memory-limit` more than 25% below the container's memory cap so Talia
has room to stop before the container kills the process.

<!-- figure:MemoryThresholdsFigure -->

With `--memory-limit <MB>`, the native engine starts moving data to disk at 3/4 of the limit.
It stops the run when resident memory exceeds the limit. If memory reaches the hard stop, Talia
ends the process immediately.

To calculate the hard stop, add the larger of 25% of the configured limit or 64 MB. For an 8 GB
container, `--memory-limit 6000` puts the hard stop at 7,500 MB (6,000 plus a quarter of it).
Leave headroom because Talia samples memory every 10 ms and a single allocation can cross the
hard stop between samples. See [Memory limit](../reference/check-options.md#memory-limit) for
the exact thresholds.

Without `--memory-limit`, native checking starts moving its state table to disk
at 3/4 of the machine's RAM (or the Linux cgroup v2 `memory.max` limit when
lower) and stops at 90%. See [memory limit](../reference/check-options.md#memory-limit).

If you use `--engine symbolic` or `--engine apalache`, distinguish a search bound from a
timeout. A search that completes through `--length N` without finding a trace has answered the
question for those `N` steps only. Its exit code depends on the expectation.

| Expectation | Exit code | Meaning |
| --- | --- | --- |
| `expect Holds`, `expect Unreachable` | `0` | No violation within `N` steps. It is not a proof beyond `N` steps. |
| `expect Counterexample`, `expect Witness` (including `reach`) | `1` | A mismatch. |
| Apalache `expect Deadlock` | `1` | A mismatch. |

## Parse JSON output

Save the exit status of `talia check --json` before running `jq`. Without `pipefail`, a
successful `jq` can mask a failed check. Under `set -e`, handle the failure immediately so the
script can still read `report.json`.

The command writes one JSON object. Check `stopped` first. A stopped native run
exits `1` even when every decided job has `matched` set to `true` or `null`.

| In each job | What to check |
| --- | --- |
| `property`, `scenario` | Which check ran |
| `expected`, `actual`, `matched` | How the result compares with the spec |
| `error`, `trace` | The explanation or steps, when available |

```sh
status=0
talia check --json orders-run.tal > report.json || status=$?

if [ -s report.json ]; then
  jq -r '
    (if .stopped then ["STOPPED", .stopped] else empty end),
    (.jobs[]
      | select(.reason != "not selected" and (.matched == false or .actual == "ToolError" or .actual == "Timeout"))
      | [.scenario, .property, .expected, .actual, (.error // "")]
    ) | @tsv
  ' report.json
fi

exit "$status"
```

When a counterexample, witness, or deadlock trace is available, the job carries
`trace` (the step-by-step state changes) alongside `source` (the declaration
location). Missing witnesses, timeouts, and tool errors may have `trace: null`.
New fields may be added within `talia-check-v1`, so ignore fields you do not
recognize. See
[the JSON formats](../reference/report-format.md#talia-check-v1-json) and
[compatibility](../reference/compatibility.md).

## Get the same trace every run

With multiple workers, an invariant counterexample can differ between runs,
although each one is a shortest trace. Pass `--deterministic` to get the same trace and state
numbers on every run and at every worker count. Even with `--deterministic`, results can
vary if `--max-millis`, `--timeout` or Ctrl-C ends a run early.

```sh
talia check --deterministic orders-run.tal
```

## Coding agents

To connect coding agents with `talia mcp`, install the repository skills, or
copy project instructions into `AGENTS.md`, see
[Set up your agent](set-up-your-agent.md).
