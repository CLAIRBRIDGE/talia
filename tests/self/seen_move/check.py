#!/usr/bin/env python3
"""Check move.tal and its seeded faults with a native Talia binary."""

import json
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

MODEL = Path(__file__).with_name("move.tal")

# name, scenario, invariant, exact edit
MUTANTS = (
    ("early_sweep", "move_fit", "parked_through_sweep",
     "require phase == Joining && parked == workers\n  # At",
     "require phase == Joining\n  # At"),
    ("no_parked_compare_charge", "retain_short", "reserve_covers_owners",
     "+ worker_charge() + level_charge(round) + compare_charge(round) + late_batch_charge(round)",
     "+ worker_charge() + level_charge(round) + late_batch_charge(round)\n"
     "    + (if round == 2 { 0 } else { compare_charge(round) })"),
    ("no_listed_metadata_charge", "release_short", "reserve_covers_owners",
     "+ list.length(listed)", "+ (if round == 2 { 0 } else { list.length(listed) })"),
    ("reject_equal", "move_fit", "exact_fit_admitted",
     "when charged_current() + extra > limit", "when charged_current() + extra >= limit"),
    ("admit_one_short", "move_short", "reserve_covers_owners",
     "when charged_current() + extra > limit", "when charged_current() + extra > limit + 1"),
    ("forget_reserve_release", "move_fit", "reservation_released",
     "cached'   = keep\n    reserved' = 0", "cached'   = keep"),
    ("ignore_move_count", "bad_count", "bad_move_does_not_write",
     "when !disk_on && set.size(pins) != set.size(rows)", "when False"),
    ("turn_disk_on_before_listing", "move_fit", "disk_switch_follows_move",
     "next { phase' = Writing\n        reserved'           = extra",
     "next { phase' = Writing\n        disk_on' = True\n        reserved'           = extra"),
    ("count_omits_pins", "retain_fit", "good_count_not_refused",
     "when listed_count + set.size(pins) != set.size(rows)",
     "when listed_count != set.size(rows)"),
    ("sweep_at_threshold", "retain_fit", "recent_trigger_is_strict",
     "set.size(pins union cached) > cap - headroom",
     "set.size(pins union cached) >= cap - headroom"),
    ("unbounded_leaf", "move_fit", "bounded_leaf",
     "when set.size(members) > chunk_limit", "when False"),
    ("drop_zero", "move_fit", "private_batch_complete",
     "scratch' = if 0 in pins { [0] } else { [] }", "scratch' = []"),
    ("split_run_at_each_entry", "move_fit", "private_batch_complete",
     "let same = if empty_writer() { False } else { part(writer[0]) == part(fp) }",
     "let same = False"),
    ("unsorted_run", "move_fit", "runs_are_sorted_and_partitioned",
     "writer'  = if same { list.append(writer, fp) } else { [fp] }",
     "writer'  = if same { [fp] + writer } else { [fp] }"),
    ("write_cached_again", "retain_fit", "private_batch_complete",
     "let members = {fp in pins |", "let members = {fp in pins union cached |"),
    ("keep_full_cap", "retain_fit", "rebuilt_recent",
     "min(cap // 2, set.size(eligible))", "min(cap, set.size(eligible))"),
    ("release_keeps_cache", "release_fit", "rebuilt_recent",
     "let eligible = if retaining(round) && cache_on { pins union cached } else { {} }",
     "let eligible = if (retaining(round) && cache_on) || round == 2 { pins union cached } else { {} }"),
    ("publish_before_list_capacity", "retain_fit", "only_committed_visible",
     "failed_to_list'      = list_failed",
     "failed_to_list'      = list_failed\n"
     "    listed' = if list_failed && round == 2 { list.append(listed, private[0]) } else { listed }"),
    ("unlist_after_rebuild_failure", "retain_fit", "only_committed_visible",
     "listed_at_stop'      = phase == Listed",
     "listed_at_stop'      = phase == Listed\n"
     "    listed' = if phase == Listed && round == 2 {\n"
     "      [listed[i] for i in set.to_list(0..list.length(listed) - 3)]\n"
     "    } else { listed }"),
    ("empty_means_complete", "release_fit", "no_false_complete",
     "completed' = cause == NoneYet", "completed' = cause == NoneYet || (round == 2 && listed_at_stop)"),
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
        rc != 0 or totals != {"Holds": 133, "Witness": 26}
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
