#!/usr/bin/env python3
"""Records or verifies serve-ui/fixtures/actuals.recorded.json (one job of each kind) and
serve-ui/fixtures/runs.recorded.json (whole reports, as `talia serve` sends them) from real
`talia check --json` runs.

Usage:
    TALIA_BIN=/path/to/talia python3 serve-ui/fixtures/record-actuals.py
    TALIA_BIN=/path/to/talia python3 serve-ui/fixtures/record-actuals.py --check

Note: the workbench page's neutral mark (`…`, shared by the Checks row and Claims view)
corresponds to jobs with `matched: null` or `NotChecked`/`NotRun` where the terminal prints `•`.
"""
import json
import os
import subprocess
import sys
import tempfile

TALIA = os.environ.get("TALIA_BIN") or os.path.join(
    os.path.dirname(__file__), "..", "..", "target", "test-fast", "talia"
)
OUT = os.path.join(os.path.dirname(__file__), "actuals.recorded.json")
RUNS_OUT = os.path.join(os.path.dirname(__file__), "runs.recorded.json")


def run_check(src, extra_args, env_extra=None, env_remove=()):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "model.tal")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        env = os.environ.copy()
        for name in env_remove:
            env.pop(name, None)
        if env_extra:
            env.update(env_extra)
        r = subprocess.run([TALIA, "check", "--json", *extra_args, p], capture_output=True, text=True, env=env)
        data = json.loads(r.stdout)

        def clean(x):
            if isinstance(x, dict):
                return {
                    k: (
                        os.path.basename(v)
                        if k == "file" and isinstance(v, str)
                        else (0 if k == "elapsed_ms" and isinstance(v, int) else clean(v))
                    )
                    for k, v in x.items()
                }
            if isinstance(x, list):
                return [clean(i) for i in x]
            if isinstance(x, str):
                return x.replace(d + os.sep, "")
            return x

        return clean(data)


BASE_MODEL = """state x: 0..3
init { x = 0 }
action inc {
  require x < 2
  next { x' = x + 1 }
}
step { inc }
invariant ok_inv { x <= 2 }
invariant bad_inv { x < 2 }
reach can_reach { x == 2 }
reach no_reach { x == 3 }
spec main { allow Deadlock }
"""

DEADLOCK_MODEL = """state x: 0..1
init { x = 0 }
action done {
  require x == 0
  next { x' = 1 }
}
step { done }
invariant always_ok { x <= 1 }
spec main {}
"""

EXPECTED_MODEL = """state x: 0..2
init { x = 0 }
action inc {
  require x < 2
  next { x' = x + 1 }
}
step { inc }
invariant fails_expected { x < 2 }
reach unreach_expected { x == 2 && x == 0 }
spec main {
  allow Deadlock
  expect Counterexample for fails_expected
  expect Unreachable for unreach_expected
}
"""

INDUCTIVE_OK_MODEL = """state x: 0..3
init { x = 0 }
action inc {
  require x < 2
  next { x' = x + 1 }
}
step { inc }
invariant ind_ok { x <= 2 }
spec main { allow Deadlock }
"""

NOT_INDUCTIVE_MODEL = """state x: 0..2
state y: 0..1
init {
  x = 0
  y = 1
}
action bump {
  require y == 0
  require x < 2
  next { x' = x + 1 }
}
step { bump }
invariant not_ind { x == 0 }
spec main { allow Deadlock }
"""

EXP_BOUNDED_UNREACH_MODEL = """state x: 0..3
init { x = 0 }
action inc {
  require x < 2
  next { x' = x + 1 }
}
step { inc }
reach no_reach { x == 3 }
spec main {
  allow Deadlock
  expect Unreachable for no_reach
}
"""

BIG_STOP_MODEL = """state a: 0..100
state b: 0..100
init {
  a = 0
  b = 0
}
action step_a {
  require a < 100
  next { a' = a + 1 }
}
action step_b {
  require b < 100
  next { b' = b + 1 }
}
step {
  choose {
    step_a
    step_b
  }
}
invariant bad_early { a < 2 }
invariant huge_ok { a <= 100 }
spec main { allow Deadlock }
"""

TWO_BIG_MODEL = """param cap: Int
state a: 0..500
state b: 0..500
init {
  a = 0
  b = 0
}
action sa {
  require a < cap
  next { a' = a + 1 }
}
action sb {
  require b < cap
  next { b' = b + 1 }
}
step {
  choose {
    sa
    sb
  }
}
invariant ok { a <= cap }
scenario s1 { cap = 500 }
scenario s2 { cap = 400 }
spec main {
  allow Deadlock
  run s1
  run s2
}
"""


STOP_RUN_MODEL = """state a: 0..100
state b: 0..100
init {
  a = 0
  b = 0
}
action step_a {
  require a < 100
  next { a' = a + 1 }
}
action step_b {
  require b < 100
  next { b' = b + 1 }
}
step {
  choose {
    step_a
    step_b
  }
}
invariant bad_early { a < 2 }
invariant huge_ok { a <= 100 }
"""

FINISHED_BEFORE_STOP_MODEL = TWO_BIG_MODEL.replace("cap = 500", "cap = 1")

RANGE_ERROR_MODEL = """state x: 0..1
init { x = 0 }
action up { next { x' = x + 1 } }
step { up }
invariant small { x <= 1 }
reach one { x == 1 }
spec main {}
"""


SERVED_FIELDS = ("format", "graph_omitted", "selection", "stopped", "jobs", "warnings")


def served(report):
    """The fields of a report that `talia serve` sends (src/serve/mod.rs); the memory plan,
    which depends on the memory of the machine, is not among them."""
    return {k: v for k, v in report.items() if k in SERVED_FIELDS}


def recorded_runs():
    """Whole reports: stopped runs with a kept expected result, a kept unexpected one, one
    finished scenario, and nothing decided; a finished run; a run-time error alone."""
    expected = STOP_RUN_MODEL + "spec main {\n  allow Deadlock\n  expect Counterexample for bad_early\n}\n"
    plain = STOP_RUN_MODEL + "spec main { allow Deadlock }\n"
    stop = ["--deterministic", "--max-states", "20"]
    return {
        "StoppedKeptExpected": served(run_check(expected, stop)),
        "StoppedKeptUnexpected": served(run_check(plain, stop)),
        "StoppedOneScenarioFinished": served(run_check(FINISHED_BEFORE_STOP_MODEL, stop)),
        "StoppedNothingDecided": served(run_check(expected, ["--deterministic", "--max-states", "2"])),
        "Finished": served(run_check(BASE_MODEL, ["--deterministic"])),
        "RunTimeErrorAlone": served(run_check(RANGE_ERROR_MODEL, ["--deterministic"])),
    }


def first_difference(committed, recorded):
    """Names the first job, by key, that the file and this run do not agree on, and its first field that differs."""
    for key in sorted(set(committed) | set(recorded)):
        if key not in recorded:
            return f"job {key} is in the file and this run did not give it"
        if key not in committed:
            return f"this run gives job {key} and the file does not have it"
        old, new = committed[key], recorded[key]
        if old != new:
            for field in sorted(set(old) | set(new)):
                if old.get(field) != new.get(field):
                    return (f"job {key} differs in {field}: the file has {json.dumps(old.get(field))[:200]}, "
                            f"this run gives {json.dumps(new.get(field))[:200]}")
    return "the same jobs in another order or layout"


def main():
    if not os.path.isfile(TALIA):
        sys.exit(f"Talia binary not found at {TALIA}; set TALIA_BIN.")
    recorded = {}

    for j in run_check(BASE_MODEL, [])["jobs"]:
        if j["property"] == "ok_inv":
            recorded["Holds"] = j
        elif j["property"] == "bad_inv":
            recorded["Counterexample"] = j
        elif j["property"] == "can_reach":
            recorded["Witness"] = j
        elif j["property"] == "no_reach":
            recorded["Unreachable"] = j

    for j in run_check(EXPECTED_MODEL, [])["jobs"]:
        if j["property"] == "fails_expected":
            recorded["ExpectedCounterexample"] = j
        elif j["property"] == "unreach_expected":
            recorded["ExpectedUnreachable"] = j

    for j in run_check(DEADLOCK_MODEL, [])["jobs"]:
        if j["property"] == "<structural>":
            recorded["Deadlock"] = j

    for j in run_check(BASE_MODEL, ["--engine", "symbolic", "--length", "3"])["jobs"]:
        if j["property"] == "ok_inv":
            recorded["BoundedHolds"] = j
        elif j["property"] == "no_reach":
            recorded["BoundedUnreachable"] = j

    for j in run_check(EXP_BOUNDED_UNREACH_MODEL, ["--engine", "symbolic", "--length", "2"])["jobs"]:
        if j["property"] == "no_reach":
            recorded["ExpectedBoundedUnreachable"] = j

    for j in run_check(INDUCTIVE_OK_MODEL, ["--engine", "symbolic", "--inductive", "ind_ok"])["jobs"]:
        if j["property"] == "ind_ok":
            recorded["InductiveHolds"] = j

    for j in run_check(NOT_INDUCTIVE_MODEL, ["--engine", "symbolic", "--inductive", "not_ind"])["jobs"]:
        if j["property"] == "not_ind":
            recorded["NotInductive"] = j

    for j in run_check(BASE_MODEL, ["--simulate", "5", "--depth", "4", "--seed", "1"])["jobs"]:
        if j["property"] == "ok_inv":
            recorded["NotViolatedInSimulation"] = j

    for j in run_check(BIG_STOP_MODEL, ["--deterministic", "--max-states", "20"])["jobs"]:
        if j["property"] == "bad_early":
            recorded["CounterexampleBeforeStop"] = j
        elif j["property"] == "huge_ok":
            recorded["StoppedNoFinding"] = j

    for j in run_check(TWO_BIG_MODEL, ["--deterministic", "--max-states", "20"])["jobs"]:
        if j.get("actual") == "NotRun":
            recorded["NotRun"] = j
            break

    for j in run_check(
        BASE_MODEL,
        ["--engine", "tlc"],
        env_extra={"PATH": "/nonexistent", "TLA2TOOLS_JAR": "/nonexistent.jar"},
        env_remove=("TALIA_JAVA",),
    )["jobs"]:
        if j.get("actual") == "ToolError":
            recorded["ToolError"] = j
            break

    rendered = json.dumps(recorded, indent=2) + "\n"
    runs = recorded_runs()
    runs_rendered = json.dumps(runs, indent=2) + "\n"
    if "--check" in sys.argv[1:]:
        with open(OUT, encoding="utf-8") as f:
            committed = f.read()
        if committed != rendered:
            sys.exit(
                f"{OUT} is stale: {first_difference(json.loads(committed), recorded)}; regenerate with:\n"
                f"  TALIA_BIN={TALIA} python3 serve-ui/fixtures/record-actuals.py"
            )
        with open(RUNS_OUT, encoding="utf-8") as f:
            committed_runs = json.load(f)
        if committed_runs != runs:
            differs = sorted(k for k in set(committed_runs) | set(runs) if committed_runs.get(k) != runs.get(k))
            sys.exit(
                f"{RUNS_OUT} is stale: the runs {', '.join(differs)} differ; regenerate with:\n"
                f"  TALIA_BIN={TALIA} python3 serve-ui/fixtures/record-actuals.py"
            )
        print(f"actuals.recorded.json is fresh ({len(recorded)} jobs); runs.recorded.json is fresh ({len(runs)} runs)")
        return

    with open(OUT, "w", encoding="utf-8") as f:
        f.write(rendered)
    with open(RUNS_OUT, "w", encoding="utf-8") as f:
        f.write(runs_rendered)
    print(f"Wrote {len(recorded)} recorded jobs to {OUT} and {len(runs)} runs to {RUNS_OUT}")


if __name__ == "__main__":
    main()
