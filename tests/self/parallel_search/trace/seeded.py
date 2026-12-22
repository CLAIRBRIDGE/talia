#!/usr/bin/env python3
"""Shows that the search validator can fail. Each seed changes a good log or the
model, and the validator must report NOT LEGAL. Run from the repository root.

    seeded.py GOOD.jsonl TALIA_BINARY OUT_DIRECTORY
"""
import json
import pathlib
import subprocess
import sys

MAP = "tests/self/parallel_search/trace/search_map.json"
MODEL = pathlib.Path("tests/self/parallel_search/search.tal")


def validate(log, talia, model=None):
    command = ["python3", "scripts/conformance/validate_spec_trace.py", "--map", MAP, "--log", str(log), "--talia", talia]
    if model:
        command += ["--model", str(model)]
    done = subprocess.run(command, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def where(rows, action, **fields):
    for i, row in enumerate(rows):
        if row["action"] == action and all(row.get(k) == v for k, v in fields.items()):
            return i
    raise SystemExit(f"no {action} {fields} in the log")


def changed(rows, at, **fields):
    rows = [dict(r) for r in rows]
    rows[at].update(fields)
    return rows


def dropped(rows, index):
    return rows[:index] + rows[index + 1 :]


def moved_unlock(rows):
    # The unlock before the shard lookup: a lookup that no lock protects.
    rows = list(rows)
    lock = where(rows, "claim_entry_until")
    unlock = where(rows, "claim_fingerprint_until_unlock")
    rows.insert(lock, rows.pop(unlock))
    return rows


def double_reserve(rows):
    # A second winner for a state that is already reserved.
    rows = [dict(r) for r in rows]
    lost = where(rows, "seen_entry_reserve", won=0)
    rows[lost]["won"] = 1
    return rows


LOG_SEEDS = {
    "reserve without a claim": lambda rows: dropped(rows, where(rows, "claim_fingerprint_until_unlock")),
    "unlock before the lookup": moved_unlock,
    "second winner of a reserve": double_reserve,
    "wrong assigned ID": lambda rows: changed(
        rows, where(rows, "worker_store_store_fetch_add"), id=rows[where(rows, "worker_store_store_fetch_add")]["id"] + 7),
    "wrong next frontier size": lambda rows: changed(
        rows, where(rows, "search_lifecycle_next_frontier"), count=99),
    "wrong cursor": lambda rows: changed(rows, where(rows, "worker_search_run_fetch"), index=9),
}
MODEL_SEEDS = {
    "tightened require in seen_entry_reserve": (
        "  require phase == 1 && pc[w] == 6\n", "  require phase == 1 && pc[w] == 6 && claim[target[w]] == -2\n"),
    "tightened require in worker_search_run_fetch": (
        "  require phase == 1 && pc[w] == 0\n", "  require phase == 1 && pc[w] == 0 && cursor == 0\n"),
    "tightened barrier: one level only": (
        "  require phase == 1 && all w in workers { pc[w] == 15 }\n",
        "  require phase == 1 && level == 0 && all w in workers { pc[w] == 15 }\n"),
    "no shard lock release": ("  next { locks'[fingerprint[target[w]]] = -1\n", "  next {\n"),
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
        marked = [l for l in text.splitlines() if l.startswith(("NOT LEGAL", "UNDECIDED", ">>", "LEGAL"))]
        print(f"log seed: {name}: exit {code}\n  " + "\n  ".join(marked)[:400])
        missed += code != 1
    for number, (name, (old, new)) in enumerate(MODEL_SEEDS.items()):
        source = MODEL.read_text()
        if source.count(old) != 1:
            raise SystemExit(f"seed text occurs {source.count(old)} times: {old!r}")
        path = out / f"model{number}.tal"
        path.write_text(source.replace(old, new))
        code, text = validate(good, talia, path)
        marked = [l for l in text.splitlines() if l.startswith(("NOT LEGAL", "UNDECIDED", ">>", "LEGAL"))]
        print(f"model seed: {name}: exit {code}\n  " + "\n  ".join(marked)[:400])
        missed += code != 1
    print(f"seeds not caught: {missed}")
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
