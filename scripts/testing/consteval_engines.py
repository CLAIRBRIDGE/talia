#!/usr/bin/env python3
"""Run the generated models of the constant evaluator comparison
through TLC and the Z3 engine, and compare with the native values.

Each model OUT/tlc/batch_N.tal (OUT/z3/batch_N.tal for the Z3 engine) has one invariant `vI { cI == <native value> }`
per constant, so a job that does not hold names a constant whose value on that
engine differs from the native value. For each such constant a second model
stores the constant in a state variable, so that the engine's trace shows its
value. When an engine refuses a whole model because of one constant (the Z3
engine has no `String` lists, for example), that constant is listed as refused
and removed, and the model runs again.

Usage: consteval_engines.py OUT TALIA
Writes OUT/engines.txt and prints it.
"""

import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ENGINES = {
    "tlc": ["--engine", "tlc", "--workers", "1", "--memory-limit", "4096"],
    "z3": ["--engine", "symbolic", "--length", "1"],
}


def run(talia, engine, model, json_output=True):
    command = [talia, "check", *ENGINES[engine], "--timeout", "600"]
    if json_output:
        command.append("--json")
    command.append(str(model))
    result = subprocess.run(command, capture_output=True, text=True, timeout=1800)
    return result.stdout + ("" if json_output else result.stderr)


def jobs(text):
    """property -> (actual, error) of one talia-check-v1 report, or None."""
    try:
        report = json.loads(text)
    except ValueError:
        return None
    return {
        job.get("property"): (job.get("actual"), job.get("error") or job.get("reason") or "")
        for job in report.get("jobs", [])
    }


def split(text):
    """(prelude, {name: const block}, tail, {name: invariant line})."""
    tail_at = text.index("\nstate tick: Int")
    starts = [m.start() for m in re.finditer(r"(?m)^const c\d+:", text[:tail_at])]
    prelude = text[: starts[0]] if starts else text[:tail_at]
    blocks = {}
    for index, start in enumerate(starts):
        end = starts[index + 1] if index + 1 < len(starts) else tail_at
        block = text[start:end]
        blocks[re.match(r"const (c\d+):", block).group(1)] = block
    tail, invariants = [], {}
    for line in text[tail_at:].splitlines():
        found = re.match(r"invariant v(\d+) ", line)
        if found:
            invariants["c" + found.group(1)] = line
        else:
            tail.append(line)
    return prelude, blocks, "\n".join(tail) + "\n", invariants


def join(prelude, blocks, tail, invariants):
    return prelude + "".join(blocks.values()) + tail + "\n".join(invariants.values()) + "\n"


def culprit(error, text, blocks):
    """The constant that a whole-model error names, by name or by line."""
    for name in re.findall(r"\b(c\d+)\b", error):
        if name in blocks:
            return name
    found = re.search(r"\.tal:(\d+):", error)
    if found:
        line = int(found.group(1))
        offset = sum(len(row) + 1 for row in text.splitlines()[: line - 1])
        for name, block in blocks.items():
            start = text.find(block)
            if start <= offset < start + len(block):
                return name
    return None


def engine_value(talia, engine, prelude, block, ty, name, folder):
    """The engine's value of one constant, read from a trace."""
    model = (
        prelude
        + block
        + f"\nstate probe: {ty}\n\ninit {{ probe = {name} }}\n\nstep {{ next {{}} }}\n\n"
        # Not a constant `False`: for that, Talia rebuilds the trace with the
        # native evaluator, and the trace would show the native value.
        + "invariant shown { probe != probe }\n\nspec main { allow Deadlock }\n"
    )
    path = folder / f"probe_{engine}_{name}.tal"
    path.write_text(model)
    output = run(talia, engine, path, json_output=False)
    # The text trace prints the state as `probe: <value>`.
    lines = [
        line.strip()[len("probe:") :].strip()
        for line in output.splitlines()
        if line.strip().startswith("probe:")
    ]
    return lines[0] if lines else output[-300:]


def main(out, talia):
    out = Path(out)
    lines = []
    totals = {engine: Counter() for engine in ENGINES}
    differences, refused = [], []
    batches = [
        (engine, tsv) for engine in ENGINES for tsv in sorted((out / engine).glob("batch_*.tsv"))
    ]
    for engine, tsv in batches:
        rows = {
            "c" + row[0][1:]: row
            for row in (line.split("\t") for line in tsv.read_text().splitlines() if line)
        }
        original = tsv.with_suffix(".tal").read_text()
        prelude, blocks, tail, invariants = split(original)
        for _ in range(len(blocks) + 1):
            text = join(prelude, blocks, tail, invariants)
            path = tsv.with_name(f"{tsv.stem}.{engine}.tal")
            path.write_text(text)
            results = jobs(run(talia, engine, path))
            if results is None:
                break
            checks = [results.get(f"v{name[1:]}", ("missing", "")) for name in blocks]
            errors = {error for actual, error in checks if actual == "ToolError"}
            if not checks or not all(a == "ToolError" for a, _ in checks) or len(errors) != 1:
                break
            name = culprit(errors.pop(), text, blocks)
            if name is None:
                break
            refused.append(f"{engine} {tsv.stem} {name} (whole model): {rows[name][2]}\n  {checks[0][1][:300]}")
            totals[engine]["refused (whole model)"] += 1
            del blocks[name]
            invariants.pop(name, None)
        if results is None:
            totals[engine]["no report"] += len(blocks)
            continue
        for name in blocks:
            _, forms, expression, native, ty = rows[name]
            actual, error = results.get(f"v{name[1:]}", ("missing", ""))
            if actual == "ToolError" and "not supported" in error:
                actual = "refused"
                refused.append(f"{engine} {tsv.stem} {name}: {expression}\n  {error[:300]}")
            totals[engine][actual] += 1
            if actual not in ("Holds", "BoundedHolds", "refused"):
                value = engine_value(talia, engine, prelude, blocks[name], ty, name, out / engine)
                differences.append(
                    f"{engine} {tsv.stem} {name} {actual}: {ty} = {expression}\n"
                    f"  native: {native}\n  {engine}: {value}\n  forms: {forms}\n  {error[:300]}"
                )
    for engine, counts in totals.items():
        lines.append(f"{engine}: {sum(counts.values())} constants: {dict(counts)}")
    lines.append(f"differences: {len(differences)}")
    lines.extend(differences)
    lines.append(f"refused: {len(refused)}")
    lines.extend(refused)
    text = "\n".join(lines) + "\n"
    (out / "engines.txt").write_text(text)
    print(text)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
