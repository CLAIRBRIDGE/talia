#!/usr/bin/env python3
"""Repair 2b, worker side. Writes one changed copy of pool.tal per bug of the early return of a
level and its resumption, with the scenario and the property that must show it. Usage:
early_mutations.py OUT_DIR. OUT_DIR/manifest.tsv has name, scenario, property. The base model
holds all of them (tests/self/parallel_search/trace/permit_checks.sh, MODE=pool). A hang with
no enabled action (`deadlock`) counts as caught, as in the other mutation scripts."""
import pathlib
import sys

MODEL = pathlib.Path("tests/self/worker_pool/pool.tal")
MUTATIONS = {
    # The caller moves while a worker is still in the level: `run` returns before every worker
    # finished.
    "q01_return_before_all_workers_stop": ("early_two", "move_when_no_worker_is_in_the_level", [
        ("  when running > 0 {\n    next { main_pc' = WaitParked }",
         "  when running > 0 && !partial {\n    next { main_pc' = WaitParked }")]),
    # A level that a worker left unfinished is counted as done.
    "q02_unfinished_level_counted_done": ("early_two", "unfinished_level_is_resumed", [
        ("    level'    = if partial { level } else { level + 1 }\n    main_pc'  = if partial { EarlyMove } else { Top }",
         "    level'    = level + 1\n    main_pc'  = if partial { EarlyMove } else { Top }")]),
    # The resumption is not a new generation: the workers that already saw it do not run.
    "q03_resume_is_not_a_new_generation": ("early_two", "wanted_worker_runs", [
        ("    generation'   = generation + 1\n", "    generation'   = if unfinished_level >= 0 { generation } else { generation + 1 }\n")]),
    # The worker that was refused parks inside the run instead of finishing it: the join waits for it.
    "q04_refused_worker_parks_inside_the_run": ("early_two", "run_returns", [
        ("    unfinished_level'  = level\n    pc'[w]             = DropLevel",
         "    unfinished_level'  = level\n    pc'[w]             = Parked")]),
}

def main(out: pathlib.Path) -> None:
    out.mkdir(parents=True, exist_ok=True)
    base = MODEL.read_text()
    rows = []
    for name, (scenario, prop, edits) in MUTATIONS.items():
        text = base
        for old, new in edits:
            if text.count(old) != 1:
                sys.exit(f"{name}: text found {text.count(old)} times: {old[:60]!r}")
            text = text.replace(old, new)
        (out / f"{name}.tal").write_text(text)
        rows.append(f"{name}\t{scenario}\t{prop}")
    (out / "manifest.tsv").write_text("\n".join(rows) + "\n")

if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]))
