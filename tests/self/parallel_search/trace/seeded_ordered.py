#!/usr/bin/env python3
"""Shows that the ordered validator can fail. Each seed changes a good log or the
model, and the validator must report NOT LEGAL at the entry named here. Run from the
repository root.

    seeded_ordered.py GOOD.jsonl TALIA_BINARY OUT_DIRECTORY

GOOD is a log of `tiny_counter.tal` with --deterministic at 4 workers.
"""
import json
import pathlib
import subprocess
import sys

MAP = "tests/self/parallel_search/trace/ordered_map.json"
MODEL = pathlib.Path("tests/self/parallel_search/search.tal")


def validate(log, talia, model=None):
    command = ["python3", "scripts/conformance/validate_spec_trace.py", "--map", MAP, "--log", str(log), "--talia", talia]
    if model:
        command += ["--model", str(model)]
    done = subprocess.run(command, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def where(rows, action, nth=0):
    found = [i for i, row in enumerate(rows) if row["action"] == action]
    return found[nth]


def publish_swapped(rows):
    # Two new states of one level, published in the other order: serial order breaks.
    ids = [i for i, row in enumerate(rows) if row["action"] == "ordered_search_run_id"]
    for a, b in zip(ids, ids[1:]):
        between = {row["action"] for row in rows[a:b]}
        if "ordered_search_run_published" not in between and b - a >= 4:
            first, second = rows[a:b], rows[b : b + (b - a)]
            print(f"  (swap at log rows {a} and {b}: expect the first swapped row to fail)")
            return rows[:a] + second + first + rows[b + (b - a) :]
    raise SystemExit("no two published states in one level")


def assigned_id_changed(rows):
    rows = [dict(r) for r in rows]
    rows[where(rows, "ordered_search_run_id")]["id"] += 9
    return rows


def enqueue_lost(rows):
    index = where(rows, "ordered_search_run_enqueue")
    return rows[:index] + rows[index + 1 :]


def candidates_step_lost(rows):
    index = where(rows, "search_level_candidates")
    return rows[:index] + rows[index + 1 :]


def frontier_size_changed(rows):
    rows = [dict(r) for r in rows]
    rows[where(rows, "search_lifecycle_next_frontier")]["count"] += 1
    return rows


LOG_SEEDS = {
    "publication in another order (serial order)": publish_swapped,
    "wrong assigned ID": assigned_id_changed,
    "lost enqueue entry": enqueue_lost,
    "lost candidates step": candidates_step_lost,
    "wrong next frontier size": frontier_size_changed,
}
MODEL_SEEDS = {
    "publisher stops after one level": (
        "  require phase == 4 && publisher_pc == 0 && s == pub_cursor\n",
        "  require phase == 4 && publisher_pc == 0 && s == pub_cursor && level == 0\n"),
    "expansion block of 1 in the cursor": ("next { cursor' = cursor + block\n", "next { cursor' = cursor + 1\n"),
    "block position repeated": ("next { work'[w] = work[w] + 1\n", "next { work'[w] = work[w]\n"),
    "chunk rule ignored": ("if ordered && wanted > 1 {", "if False {"),
}


def main():
    good, talia, out = pathlib.Path(sys.argv[1]), sys.argv[2], pathlib.Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    lines = [json.loads(line) for line in good.read_text().splitlines()]
    missed = 0
    code, text = validate(good, talia)
    print(f"unchanged log and model: exit {code}: {text.splitlines()[0]}")
    missed += code != 0
    for number, (name, seed) in enumerate(LOG_SEEDS.items()):
        print(f"log seed: {name}")
        path = out / f"log{number}.jsonl"
        path.write_text("".join(json.dumps(row) + "\n" for row in lines[:1] + seed(lines[1:])))
        code, text = validate(path, talia)
        print(f"  exit {code}\n  " + "\n  ".join(l for l in text.splitlines() if l.startswith(("NOT", "UNDEC", "LEGAL", ">>")))[:400])
        missed += code != 1
    for number, (name, (old, new)) in enumerate(MODEL_SEEDS.items()):
        source = MODEL.read_text()
        if source.count(old) != 1:
            raise SystemExit(f"seed text occurs {source.count(old)} times: {old!r}")
        path = out / f"model{number}.tal"
        path.write_text(source.replace(old, new))
        code, text = validate(good, talia, path)
        print(f"model seed: {name}: exit {code}\n  " + "\n  ".join(l for l in text.splitlines() if l.startswith(("NOT", "UNDEC", "LEGAL", ">>")))[:400])
        missed += code != 1
    print(f"seeds not caught: {missed}")
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
