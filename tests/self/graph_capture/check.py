#!/usr/bin/env python3
"""Check capture.tal and its seeded faults with a native Talia binary."""

import json
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

MODEL = Path(__file__).with_name("capture.tal")

# name, scenario, invariant, exact edit
MUTANTS = (
    ("state_captured_twice", "grid", "captured_once_in_id_order",
     "require phase == Store && s == list.length(captured) && level_of(s) == level + 1",
     "require phase == Store && s + 1 >= list.length(captured) && level_of(s) == level + 1"),
    ("edge_before_target_captured", "grid", "target_captured_before_edge",
     "require phase == Deliver && i == list.length(delivered)",
     "require (phase == Deliver || phase == Store) && i == list.length(delivered)"),
    ("edges_before_the_states_of_the_level", "chain", "states_before_level_edges",
     "require phase == Store && list.length(captured) == states_through(level + 1)",
     "require phase == Store"),
    ("edge_out_of_order", "grid", "edges_in_source_t_order",
     "require phase == Deliver && i == list.length(delivered)",
     "require phase == Deliver && i + 1 >= list.length(delivered)"),
)


def check(binary, model, case, *select):
    case.mkdir()
    command = [
        str(binary), "check", str(model), "--engine", "native",
        "--workers", "1", "--exact", "--timeout", "60", "--json", *select,
    ]
    with (case / "report.json").open("w") as report, (case / "stderr").open("w") as error:
        result = subprocess.run(
            command, cwd=case, env={**os.environ, "TMPDIR": str(case)},
            stdout=report, stderr=error, timeout=70, check=False,
        )
    (case / "exit").write_text(f"{result.returncode}\n")
    return result.returncode, json.loads((case / "report.json").read_text())["jobs"]


def main():
    if len(sys.argv) != 3:
        sys.exit(f"usage: {sys.argv[0]} TALIA NEW_OUTPUT_DIRECTORY")
    binary, out = (Path(arg).resolve() for arg in sys.argv[1:])
    out.mkdir()
    text = MODEL.read_text()
    rc, jobs = check(binary, MODEL.resolve(), out / "control")
    totals = Counter(job["actual"] for job in jobs)
    if (
        rc != 0 or totals != {"Holds": 14, "Witness": 2}
        or not all(j["matched"] and j["error"] is None for j in jobs)
    ):
        sys.exit(f"control mismatch: exit {rc}, {dict(totals)}; see {out / 'control'}")
    print(f"control: {totals['Holds']} Holds, {totals['Witness']} Witness", flush=True)
    for name, scenario, prop, old, new in MUTANTS:
        if text.count(old) != 1:
            sys.exit(f"{name}: expected exactly one edit site")
        model = out / f"{name}.tal"
        model.write_text(text.replace(old, new))
        rc, jobs = check(
            binary, model, out / name, "--scenario", scenario, "--property", prop, "--stop-at-first",
        )
        matching = [
            j for j in jobs if j["scenario"] == scenario and j["property"] == prop
            and j["actual"] == "Counterexample" and j["trace"] and j["error"] is None
        ]
        if rc != 1 or len(matching) != 1:
            sys.exit(f"{name}: wanted a traced Counterexample for {prop}; see {out / name}")
        print(f"{name}: {prop} Counterexample", flush=True)


if __name__ == "__main__":
    main()
