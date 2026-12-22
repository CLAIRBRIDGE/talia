#!/usr/bin/env python3
"""Shows that the validator can fail. Each seed changes a good log or the model, and
the validator must report NOT LEGAL. Run from the repository root.

    seeded.py GOOD.jsonl TALIA_BINARY OUT_DIRECTORY
"""
import json
import pathlib
import subprocess
import sys

MAP = "tests/self/worker_pool/trace/pool_map.json"
MODEL = pathlib.Path("tests/self/worker_pool/pool.tal")


def validate(log, talia, model=None):
    command = ["python3", "scripts/conformance/validate_spec_trace.py", "--map", MAP, "--log", str(log), "--talia", talia]
    if model:
        command += ["--model", str(model)]
    done = subprocess.run(command, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def index_of(rows, action, thread=None):
    for i, row in enumerate(rows):
        if row["action"] == action and (thread is None or row["thread"] == thread):
            return i
    raise SystemExit(f"no {action} in the log")


def swap(rows, first):
    rows = list(rows)
    rows[first], rows[first + 1] = rows[first + 1], rows[first]
    return rows


def wrong_running(rows):
    rows = [dict(r) for r in rows]
    rows[index_of(rows, "finish_lock_and_update")]["running"] += 1
    return rows


def wrong_generation(rows):
    rows = [dict(r) for r in rows]
    rows[index_of(rows, "worker_claim_release")]["seen"] += 5
    return rows


def missing_notify(rows):
    index = index_of(rows, "run_notify")
    return rows[:index] + rows[index + 1 :]


def swapped_lock_order(rows):
    # A worker's lock step moved ahead of the caller's release: mutual exclusion.
    index = index_of(rows, "run_release")
    rows = [dict(r) for r in rows]
    rows.insert(index, {"seq": rows[index]["seq"], "thread": 0, "action": "worker_lock_and_check",
                        "closing": 0, "generation": 1, "seen": 0, "wanted": 2})
    return rows


LOG_SEEDS = {
    "swap publish and release": lambda rows: swap(rows, index_of(rows, "run_lock_and_publish")),
    "wrong running value": wrong_running,
    "wrong seen value": wrong_generation,
    "lost run_notify entry": missing_notify,
    "worker takes a held lock": swapped_lock_order,
}
MODEL_SEEDS = {
    "tightened require in finish_release": (
        "require pc[w] == FinishRelease\n", "require pc[w] == FinishRelease && running > 0\n"),
    "tightened require in run_spawn": (
        "require main_pc == Spawn\n", "require main_pc == Spawn && spawned == 0\n"),
    "wrong arc count in the model": ("arc_refs'     = 2\n", "arc_refs'     = 1\n"),
    "tightened require in worker_lock_and_check": (
        "require pc[w] == Lock && lock == free\n", "require pc[w] == Lock && lock == free && seen[w] == 0\n"),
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
        path = out / f"log{number}.jsonl"
        path.write_text("".join(json.dumps(row) + "\n" for row in lines[:1] + seed(lines[1:])))
        code, text = validate(path, talia)
        print(f"log seed: {name}: exit {code}\n  " + "\n  ".join(text.splitlines()[:7]))
        missed += code != 1
    for number, (name, (old, new)) in enumerate(MODEL_SEEDS.items()):
        source = MODEL.read_text()
        if source.count(old) != 1:
            raise SystemExit(f"seed text occurs {source.count(old)} times: {old!r}")
        path = out / f"model{number}.tal"
        path.write_text(source.replace(old, new))
        code, text = validate(good, talia, path)
        print(f"model seed: {name}: exit {code}\n  " + "\n  ".join(text.splitlines()[:7]))
        missed += code != 1
    print(f"seeds not caught: {missed}")
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
