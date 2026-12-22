#!/usr/bin/env python3
"""Compare pinned TLC regression ports on native, emitted TLC, and originals.

Run correctness checks after building.
`list` and `report` do not execute models. `run` is deliberately single-use per
output directory: an existing run-started.json prevents accidental reruns.

The historical-suite expectation can be only "error"; expected static errors
also need a diagnostic pattern, so a missing binary or Java cannot count as a
passing negative test. Unknown upstream state counts stay null in the manifest;
when an original completes, its stored count is also compared. Documented
failure-frontier differences require exact counts for each engine and retain
the verdict and violated-property comparisons. No golden files are learned
from Talia. Differences are findings, never an engine-code fix.
"""

import argparse
from contextlib import nullcontext
import fcntl
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

if __package__:
    from .tlc_inventory import CLASSES
else:
    from tlc_inventory import CLASSES

# Process and TLC-output helpers (moved here from the deleted ports_parity scripts).
ACTIVE = set()

DISTINCT = re.compile(r"([0-9][0-9,]*) distinct states found")


def stop_children(signum, frame):
    """On SIGTERM or SIGINT stop the process group of every run this script started."""
    for process in list(ACTIVE):
        below = descendants(process.pid)
        for kill in (lambda: os.killpg(process.pid, signal.SIGKILL), *(
                (lambda pid=pid: os.kill(pid, signal.SIGKILL)) for pid in below)):
            try:
                kill()
            except ProcessLookupError:
                pass
    os._exit(128 + signum)



def descendants(pid):
    """PIDs of the processes below pid, from /proc (Linux)."""
    children = {}
    for entry in Path("/proc").iterdir():
        if entry.name.isdigit():
            try:
                fields = (entry / "stat").read_text().rsplit(")", 1)[1].split()
            except OSError:
                continue
            children.setdefault(int(fields[1]), []).append(int(entry.name))
    found, stack = [], [pid]
    while stack:
        for child in children.get(stack.pop(), []):
            found.append(child)
            stack.append(child)
    return found


def stop(process):
    """SIGINT first (talia stops its TLC child on it), then SIGTERM and SIGKILL, then any
    leftover descendant: talia starts TLC in its own process group."""
    below = descendants(process.pid)
    for sig, grace in ((signal.SIGINT, 30), (signal.SIGTERM, 15), (signal.SIGKILL, 5)):
        try:
            os.killpg(process.pid, sig)
        except ProcessLookupError:
            pass
        try:
            return_code = process.wait(timeout=grace)
            break
        except subprocess.TimeoutExpired:
            continue
    else:
        return_code = process.wait()
    for pid in below:
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    return return_code



def execute(command, cwd, timeout, stdout_path, stderr_path, env=None):
    """Run one command in its own process group; stop it and its descendants on timeout."""
    start = time.monotonic()
    with open(stdout_path, "w", encoding="utf-8") as out, open(stderr_path, "w", encoding="utf-8") as err:
        process = subprocess.Popen(
            [str(part) for part in command], cwd=cwd, env=env, stdout=out, stderr=err,
            stdin=subprocess.DEVNULL, start_new_session=True,
        )
        ACTIVE.add(process)
        timed_out = False
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            code = stop(process)
        ACTIVE.discard(process)
    return {"rc": code, "wall": round(time.monotonic() - start, 1), "timed_out": timed_out}


def java_wrapper(args):
    """A TALIA_JAVA that runs TLC with --tlc-workers and caps -Xmx at --tlc-xmx."""
    cap = args.tlc_xmx.lower()
    cap_mb = int(cap[:-1]) * (1024 if cap.endswith("g") else 1)
    path = args.out / "tlc-java.sh"
    args.out.mkdir(parents=True, exist_ok=True)
    path.write_text(f"""#!/bin/bash
# Written by scripts/tlc/tlc_regression.py: TLC with -workers {args.tlc_workers} and -Xmx at most {cap_mb}m.
out=(); previous=""
for argument in "$@"; do
  if [ "$previous" = "-workers" ]; then argument={args.tlc_workers}; fi
  case "$argument" in
    -Xmx*m) size=${{argument#-Xmx}}; size=${{size%m}}; [ "$size" -gt {cap_mb} ] && argument=-Xmx{cap_mb}m ;;
  esac
  out+=("$argument"); previous="$argument"
done
exec {args.java} "${{out[@]}}"
""", encoding="utf-8")
    path.chmod(0o755)
    return path


def read(path):
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except FileNotFoundError:
        return None


def upstream_run(results, model, engine):
    meta = read(results / engine / f"{model['id']}.json")
    if meta is None:
        return {"verdict": "not run"}
    meta = json.loads(meta)
    out = (read(results / engine / f"{model['id']}.out") or "") + (read(results / engine / f"{model['id']}.err") or "")
    counts = DISTINCT.findall(out)
    states = int(counts[-1].replace(",", "")) if counts else None
    result = {"rc": meta["rc"], "wall": meta["wall"], "states": states}
    if meta["timed_out"]:
        result.update(verdict="timeout", detail=f"no result in {meta['wall_limit']} s")
        return result
    rc = meta["rc"]
    if rc == 10 and "Evaluating assumption" in out:
        result.update(verdict="error", detail=first_error(out) or "an ASSUME could not be evaluated")
        return result
    if rc == 0:
        result["verdict"] = "holds"
    elif rc == 11 or "Deadlock reached" in out:
        result["verdict"] = "deadlock"
    elif rc == 13 or "Temporal properties were violated" in out:
        result["verdict"] = "temporal"
    elif match := re.search(r"Invariant (\S+?) is violated", out):
        result.update(verdict="invariant", property=match.group(1))
    elif match := re.search(r"Action property (\S+?) is violated", out):
        result.update(verdict="action property", property=match.group(1))
    elif rc == 10 or "Assumption line" in out:
        match = re.search(r"Assumption (line .*?) is (false|violated)", out)
        result.update(verdict="assumption", detail=match.group(1) if match else "")
    elif "The first argument of Assert evaluated to FALSE" in out:
        result.update(verdict="assert", detail=first_error(out))
    elif rc == 12:
        result.update(verdict="safety", detail=first_error(out))
    else:
        result.update(verdict="error", detail=first_error(out) or f"exit {rc}")
    return result


def first_error(text):
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    skip = ("This was probably caused", "See the User Output", "Finished in", "Error: TLC threw an unexpected exception")
    picked = []
    for index, line in enumerate(lines):
        if line.startswith("Error:") or line.startswith("The exception was") or line.startswith(": ") \
                or "Exception" in line or line.startswith("***") or "line " in line and " col " in line:
            if not line.startswith(skip):
                picked.append(line)
        if len(picked) >= 3:
            break
    return " ".join(picked)[:400] or None


ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "perf/results/tlc-tests"


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")


def read_json(path):
    return json.loads(path.read_text())


def load_ports(ports, commit):
    models = []
    for path in sorted(ports.glob("*/*/port.json")):
        meta = read_json(path)
        if meta.get("format") != 1 or meta.get("upstream_commit") != commit:
            raise ValueError(f"invalid format or unpinned port: {path}")
        for index, model in enumerate(meta["models"]):
            expected = model.get("expected")
            if not expected or not expected.get("source") or not expected.get("verdict"):
                raise ValueError(f"missing sourced expectation: {path} model {index}")
            if expected.get("distinct_states") != model.get("manifest_distinct_states"):
                raise ValueError(f"inconsistent state expectation: {path} model {index}")
            engine_counts = expected.get("engine_distinct_states")
            if engine_counts is not None and (
                not isinstance(engine_counts, dict)
                or expected["verdict"] not in ("error", "deadlock", "invariant", "counterexample")
                or not expected.get("count_difference_reason")
                or set(engine_counts) != {"native", "tlc", "upstream"}
                or any(type(count) is not int or count < 0 for count in engine_counts.values())
            ):
                raise ValueError(f"invalid documented failure counts: {path} model {index}")
            entry = path.parent / model.get("entry", meta["sources"][0])
            if not entry.is_file():
                raise ValueError(f"missing port source: {entry}")
            for key in ("upstream_module", "upstream_config"):
                rel = Path(model[key])
                if rel.is_absolute() or ".." in rel.parts:
                    raise ValueError(f"invalid upstream path: {rel}")
            ident = "__".join(path.parent.relative_to(ports).parts)
            if len(meta["models"]) > 1:
                ident += "__" + model["scenario"]
            models.append({**model, "id": ident, "entry": str(entry.resolve()),
                           "port_path": str(path.parent.relative_to(ROOT)),
                           "upstream_commit": commit,
                           "upstream_args": model.get("upstream_args", []),
                           "comparison_property": model.get("comparison_property", meta.get("comparison_property")),
                           "property_renames": meta.get("property_renames", {}),
                           "tlc_group": meta.get("tlc_group", "1.7.4"),
                           "tlc_group_reason": meta.get("tlc_group_reason"),
                           "sources": [str((path.parent / item).resolve()) for item in meta["sources"]],
                           "source_sha256": {item: hashlib.sha256((path.parent / item).read_bytes()).hexdigest() for item in meta["sources"]}})
    # Success-suite tests, error-suite tests, then Java-associated test-model cases.
    def priority(model):
        path = model["upstream_module"]
        return (0 if path.startswith("general/tests/test") else
                1 if path.startswith("general/tests/etest") else 2,
                model.get("java_test", ""), model["id"])
    models.sort(key=priority)
    ids = [m["id"] for m in models]
    if len(set(ids)) != len(ids):
        raise ValueError("duplicate model ids")
    return models


def diagnostics(out, engine, ident):
    directory = out / engine
    return "\n".join((directory / f"{ident}.{suffix}").read_text(errors="replace")
                     for suffix in ("out", "err") if (directory / f"{ident}.{suffix}").exists())


def property_kind(model, job):
    if job.get("kind") == "assert":
        return "assert"
    name = re.escape(job["property"].split(".")[-1])
    for source in model["sources"]:
        match = re.search(rf"^\s*(invariant|temporal|reach)\s+{name}\b", Path(source).read_text(), re.M)
        if match:
            return match[1]
    return "structural"


def parse_talia(out, model, engine):
    meta_path = out / engine / f"{model['id']}.json"
    if not meta_path.exists():
        return {"verdict": "not run", "states": None}
    meta = read_json(meta_path)
    text = diagnostics(out, engine, model["id"])
    java_output = out / engine / f"{model['id']}.java.out"
    generated = re.findall(r"([0-9][0-9,]*) states generated", java_output.read_text(errors="replace")) if java_output.exists() else []
    result = {"rc": meta["rc"], "wall": meta["wall"], "states": None, "jobs": [], "generated": int(generated[-1].replace(",", "")) if generated else None}
    try:
        report = read_json(out / engine / f"{model['id']}.out")
    except (ValueError, OSError):
        report = None
    if isinstance(report, dict) and report.get("format") == "talia-check-v1":
        jobs = [j for j in report.get("jobs", []) if j.get("engine") == engine
                and j.get("reason") != "not selected"]
        result["jobs"] = [{k: j.get(k) for k in
                           ("property", "actual", "expected", "states", "transitions", "error", "reason", "incomplete")}
                          for j in jobs]
        selected_names = {model.get("property_renames", {}).get(name, name)
                          for name in (model.get("comparison_property") or "").split(",") if name}
        counted_jobs = [j for j in jobs if j["property"].split(".")[-1] in selected_names] if selected_names else jobs
        counted_jobs = counted_jobs or jobs
        failures = [j for j in counted_jobs if j.get("actual") in ("Counterexample", "Deadlock")]
        counted_jobs = failures or counted_jobs
        counts = [j["states"] for j in counted_jobs if isinstance(j.get("states"), int)]
        result["state_count_properties"] = [j["property"] for j in counted_jobs]
        result["structural_states"] = next((j.get("states") for j in jobs if j["property"] == "<structural>"), None)
        incomplete = [j["incomplete"] for j in jobs if j.get("incomplete")]
        if counts:
            result["states"] = max(counts)
        transitions = [j["transitions"] for j in jobs if isinstance(j.get("transitions"), int)]
        result["transitions"] = max(transitions) if transitions else None
        if incomplete:
            result["states"] = max(j["states"] for j in incomplete)
            result.update(verdict="cutoff", incomplete=incomplete)
        elif any(j.get("actual") == "Timeout" for j in jobs):
            result["verdict"] = "cutoff"
        elif any(j.get("actual") == "ToolError" for j in jobs):
            result.update(verdict="error", detail="; ".join(j.get("error") or "ToolError" for j in jobs if j.get("actual") == "ToolError"))
        elif not jobs or any(j.get("actual") in ("NotChecked", "NotRun", "Unsupported") for j in jobs):
            result.update(verdict="error", detail="no complete selected jobs")
        elif any(j.get("actual") == "Deadlock" for j in jobs):
            result["verdict"] = "deadlock"
        elif bad := [j for j in jobs if j.get("actual") == "Counterexample"]:
            kinds = {property_kind(model, j) for j in bad}
            result["verdict"] = "temporal" if "temporal" in kinds else "assert" if "assert" in kinds else "invariant"
            result["violated_properties"] = sorted(j["property"] for j in bad)
        elif all(j.get("actual") in ("Holds", "Witness", "Unreachable") for j in jobs):
            result["verdict"] = "holds"
        else:
            result.update(verdict="error", detail="unrecognized job outcomes")
        result["warnings"] = report.get("warnings", [])
        if model["expected"].get("check_job_expectations", True):
            result["job_expectation_mismatches"] = [
                f"{j['property']}: expected {j.get('expected')}, got {j.get('actual')}"
                for j in jobs if j.get("property") != "<structural>"
                and j.get("actual") in ("Holds", "Counterexample", "Deadlock", "Witness", "Unreachable")
                and j.get("expected") != j.get("actual")
            ]
    else:
        result.update(verdict="error", detail=" ".join(text.strip().splitlines()[:4])[:700])
    if meta["timed_out"]:
        result["verdict"] = "cutoff"
    expected = model["expected"]
    # This is the only path that turns a compiler diagnostic into an expected error.
    if (result["verdict"] == "error" and expected.get("phase") == "static"
            and meta["rc"] not in (0, 126, 127, -9)
            and re.search(expected["error_pattern"], text, re.I)
            and not re.search(r"command not found|cannot execute|No such file.*(?:talia|java)|panicked at", text, re.I)):
        result["expected_static_error"] = True
    return result


def original_command(args, model, work):
    directory = args.upstream / Path(model["upstream_module"]).parent
    copy = work / "spec"
    shutil.copytree(directory, copy)
    module = copy / Path(model["upstream_module"]).name
    config = copy / Path(model["upstream_config"]).name
    command = [args.java, f"-Xmx{args.tlc_xmx}", "-XX:+UseParallelGC", "-cp", os.pathsep.join(str(p) for p in (args.jar, args.community_jar) if p),
               "tlc2.TLC", module.name, "-config", config.name, "-workers", str(args.workers),
               "-seed", "1", "-fp", "0",
               "-cleanup", "-metadir", str(work / "states"), *model["upstream_args"]]
    if "-lncheck" not in model["upstream_args"]:
        # ModelCheckerTestCase sets livenessThreshold to Double.MAX_VALUE;
        # match its complete-graph assertions.
        command += ["-lncheck", "final"]
    return command, copy


def run_command(args, model, engine, cutoff_ms):
    destination = args.out / engine
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=f"{engine}-{model['id']}-", dir=args.out / "tmp") as tmp:
        work = Path(tmp)
        env = os.environ.copy()
        env["TMPDIR"] = str(work)
        seconds = cutoff_ms / 1000
        if engine == "upstream":
            command, cwd = original_command(args, model, work)
            wall_limit = seconds
        else:
            command = [str(args.talia), "check", model["entry"], "--scenario", model["scenario"],
                       "--engine", engine, "--json", "--timeout", str(math.ceil(seconds)),
                       "--memory-limit", str(args.memory_limit_mb), "--no-assumption-check"]
            if engine == "native":
                command += ["--workers", str(args.workers), "--max-millis", str(cutoff_ms)]
                # The budget stops exploration; allow it to serialize states reached.
                wall_limit = seconds + 10
            else:
                (destination / f"{model['id']}.java.out").unlink(missing_ok=True)
                # --max-millis is native-only. A whole-call limit also covers TLC's
                # multiple property jobs; never use a timeout shorter than the cutoff.
                env["TLC_REGRESSION_JAVA_OUTPUT"] = str(destination / f"{model['id']}.java.out")
                env["TALIA_JAVA"] = str(args.java_wrapper)
                # Ports in the "1.8.0" group run on that TLC when it is given;
                # they are reported apart from the pinned-1.7.4 results.
                jar = args.port_jar_180 if model["tlc_group"] == "1.8.0" and args.port_jar_180 else args.port_jar
                env["TALIA_TLC_JAR"] = str(jar)
                wall_limit = seconds
            cwd = work
        # Release the shared run lock after each engine run, including failures.
        with args.lock_file.open("a") if args.lock_file else nullcontext() as gate:
            if gate:
                fcntl.flock(gate, fcntl.LOCK_EX)
            start = time.monotonic()
            result = execute(command, cwd, wall_limit,
                             destination / f"{model['id']}.out", destination / f"{model['id']}.err", env)
            measured_wall = time.monotonic() - start
        result.update(tlc_jar=env.get("TALIA_TLC_JAR") if engine == "tlc" else None)
        result.update(engine=engine, phase="baseline" if engine == "upstream" else "comparison", model=model, command=command, cutoff_ms=cutoff_ms,
                      wall_limit=wall_limit, cwd=str(cwd), measured_wall=measured_wall)
        write_json(destination / f"{model['id']}.json", result)


def expected_match(expected, result):
    wanted, actual = expected["verdict"], result["verdict"]
    if expected.get("phase") == "static":
        return bool(result.get("expected_static_error"))
    if wanted == "error":
        return actual in ("deadlock", "assert", "invariant", "temporal", "assumption")
    if wanted == "counterexample":
        return actual in ("assert", "invariant", "temporal")
    return actual == wanted


def compare(model, native, tlc, original):
    reasons = []
    engine_counts = model["expected"].get("engine_distinct_states", {})
    for label, result in (("native", native), ("tlc", tlc)):
        if result["verdict"] == "error" and not result.get("expected_static_error"):
            reasons.append(f"{label}: {result.get('detail', 'unexpected Talia error')}")
    outcome = "Talia error" if reasons else "agree"
    for label, result in (("native", native), ("tlc", tlc)):
        reasons.extend(f"{label}: {item}" for item in result.get("job_expectation_mismatches", []))
        if not expected_match(model["expected"], result):
            reasons.append(f"{label}: expected {model['expected']['verdict']}, got {result['verdict']}")
        count = engine_counts.get(label, model["expected"].get("distinct_states"))
        if count is not None and result["verdict"] != "cutoff" and result.get("states") != count:
            reasons.append(f"{label}: expected {count} distinct states, got {result.get('states')}")
    if native["verdict"] != tlc["verdict"]:
        reasons.append(f"engines disagree: native={native['verdict']}, tlc={tlc['verdict']}")
    if not engine_counts and native.get("states") != tlc.get("states"):
        reasons.append(f"engines disagree on distinct states: native={native.get('states')}, tlc={tlc.get('states')}")
    if native.get("violated_properties", []) != tlc.get("violated_properties", []):
        reasons.append("engines violate different properties")
    if original is not None:
        wanted = model["expected"]["verdict"]
        original_match = original["verdict"] == wanted
        if wanted == "error":
            original_match = original["verdict"] in ("error", "deadlock", "assert", "invariant", "temporal", "assumption", "safety")
        if wanted == "counterexample":
            original_match = original["verdict"] in ("invariant", "temporal", "assert", "safety", "action property")
        if original.get("infrastructure_error"):
            original_match = False
        if not original_match:
            reasons.append(f"original: expected {wanted}, got {original['verdict']}")
        count = engine_counts.get("upstream", model["expected"].get("distinct_states"))
        if count is not None and original.get("states") != count:
            reasons.append(f"original: expected {count} distinct states, got {original.get('states')}")
        if not engine_counts and original["verdict"] == "error" and original.get("states") is not None:
            for label, result in (("native", native), ("tlc", tlc)):
                if result.get("states") != original["states"]:
                    reasons.append(f"{label}: {result.get('states')} distinct states versus original {original['states']}")
        if original["verdict"] not in ("timeout", "error"):
            for label, result in (("native", native), ("tlc", tlc)):
                if not engine_counts and result["verdict"] != "cutoff" and result.get("states") != original.get("states"):
                    reasons.append(f"{label}: {result.get('states')} distinct states versus original {original.get('states')}")
                if original.get("property") and result["verdict"] in ("invariant", "assert", "temporal"):
                    names = {name.split(".")[-1] for name in result.get("violated_properties", [])}
                    original_name = original["property"].split(".")[-1]
                    original_name = model.get("property_renames", {}).get(original_name, original_name)
                    if original_name not in names:
                        reasons.append(f"{label}: original violates {original['property']}, port violates {sorted(names)}")
                if result["verdict"] != "cutoff" and result["verdict"] != original["verdict"]:
                    reasons.append(f"{label}: failure kind {result['verdict']} versus original {original['verdict']}")
    if reasons and outcome != "Talia error":
        outcome = "differ"
    return outcome, reasons


def original_result(out, model):
    result = upstream_run(out, model, "upstream")
    text = diagnostics(out, "upstream", model["id"])
    # TLC also uses its safety exit status for a temporal safety formula.
    if result["verdict"] not in ("timeout", "not run") and (match := re.search(r"Temporal property (\S+) was violated", text)):
        result.update(verdict="temporal", property=match.group(1))
    counts = re.findall(r"([0-9][0-9,]*) states generated", text)
    result["generated"] = int(counts[-1].replace(",", "")) if counts else None
    return result


def tlc_jar(out, model):
    meta = out / "tlc" / f"{model['id']}.json"
    return read_json(meta).get("tlc_jar") if meta.exists() else None


def report(args, models):
    inventory = read_json(args.classification)
    counts = Counter(row["class"] for row in inventory["cases"])
    entry_counts = Counter(row["class"] for row in inventory["entries"])
    rows = []
    for model in models:
        native = parse_talia(args.out, model, "native")
        tlc = parse_talia(args.out, model, "tlc")
        original = original_result(args.out, model)
        if original["verdict"] == "not run":
            original = None
        elif original["verdict"] == "error":
            text = diagnostics(args.out, "upstream", model["id"])
            if (not re.search(r"TLC2? Version", text) or re.search(
                    r"Could not find or load main class|Invalid or corrupt jarfile|UnsupportedClassVersionError|OutOfMemoryError", text)):
                original["infrastructure_error"] = True
        if native["verdict"] == tlc["verdict"] == "not run":
            outcome, reasons = "not run", (["original TLC baseline incomplete; no 2x comparison cutoff available"]
                                            if original and original["verdict"] == "timeout" else [])
        else:
            outcome, reasons = compare(model, native, tlc, original)
        meta_path = args.out / "native" / f"{model['id']}.json"
        capture = read_json(meta_path) if meta_path.exists() else None
        cutoff_ms = capture["cutoff_ms"] if capture else None
        captured_hashes = capture.get("model", {}).get("source_sha256", model["source_sha256"]) if capture else model["source_sha256"]
        if capture and captured_hashes != model["source_sha256"]:
            outcome = "not run"
            reasons.append("port sources changed after capture; corrected port needs a rerun")
        for result in (native, tlc):
            if result["verdict"] == "cutoff":
                result["detail"] = f"over 2x TLC ({cutoff_ms / 1000:g} s); states reached={result.get('states')}" if cutoff_ms else "not run"
        rows.append({"id": model["id"], "port": model["port_path"], "expected": model["expected"],
                     "source_sha256": captured_hashes,
                     "current_source_sha256": model["source_sha256"],
                     "native": native, "tlc": tlc, "upstream": original,
                     "outcome": outcome, "reasons": reasons, "cutoff_ms": cutoff_ms,
                     "tlc_group": model["tlc_group"], "tlc_group_reason": model["tlc_group_reason"],
                     "port_tlc_jar": tlc_jar(args.out, model)})
    # TLC 1.8.0 group: counted and listed apart from the pinned-1.7.4 results.
    late = [r for r in rows if r["tlc_group"] == "1.8.0"]
    all_rows, rows = rows, [r for r in rows if r["tlc_group"] != "1.8.0"]
    executed = [r for r in rows if r["outcome"] != "not run"]
    outcomes = Counter(r["outcome"] for r in rows)
    late_outcomes = Counter(r["outcome"] for r in late)
    ported = {(m["upstream_module"], m.get("java_test")) for m in models}
    backlog = [r for r in inventory["cases"] if r["class"] == "maps-to-Talia"
               and (r["model"], r["java_test"]) not in ported]
    unresolved = inventory.get("unresolved_mapping_fixtures", [])
    write_json(args.out / "results.json", {"format": 1, "upstream_commit": inventory["upstream_commit"],
               "class_counts": dict(counts), "entry_class_counts": dict(entry_counts), "outcomes": dict(outcomes), "ported_models": len(models),
               "unported_candidates": len(backlog), "unresolved_mapping_fixtures": unresolved,
               "tlc_180_outcomes": dict(late_outcomes), "models": all_rows})
    lines = ["# Talia TLC regression agreement", "", f"Upstream commit: `{inventory['upstream_commit']}` (MIT).", "",
             f"Ports: {len(models)}; executed: {len(executed)}; unrun: {len(rows) - len(executed)}; unported mapping candidates: {len(backlog)}.", "",
             f"Additional mapping fixtures without a recovered standalone Java driver/expectation: {len(unresolved)}. These are separate review work, not tested or silently counted as passing ports.", "",
             f"Classification covers {len(inventory['entries'])} file/container entries, including all 511 top-level test-model entries, and {len(inventory['cases'])} Java/general configurations. Class counts below count configurations; outcome counts count executed ports. Unported mappings remain provisional until translation review. Null state counts mean no assertion was located.", "",
             "| Class | Configurations |", "| --- | ---: |"]
    lines += [f"| {klass} | {counts[klass]} |" for klass in CLASSES]
    lines += ["", "Agreement checks verdicts, violated properties, and exact counts. Explicit failure-count exceptions in a port require exact per-engine counts; they do not waive verdict or trace requirements.", "", "| Outcome | Port configurations |", "| --- | ---: |"]
    lines += [f"| {label} | {outcomes[label]} |" for label in ("agree", "differ", "Talia error", "not run")]
    lines += ["", f"The outcome counts above leave out {len(late)} ports in the TLC 1.8.0 group (section \"TLC 1.8.0 group\" below)."]
    if not executed:
        authorized = (args.out.parent / "authorization.json").exists()
        lines += ["", "No models have been run. " + (
            "Execution was authorized but stopped before any model result; see build/runner logs."
            if authorized else "The required authorization (authorization.json) is absent; this is an implementation inventory, not an agreement claim.")]
    build_path = args.out.parent / "build-checks.json"
    tests_path = args.out.parent / "runner-tests.json"
    if build_path.exists():
        checks = read_json(build_path)
        lines += ["", f"Release build: rc={checks['build_rc']}, warnings={checks['build_warnings']}. Release test compilation: rc={checks['test_build_rc']}, warnings={checks['test_build_warnings']}, executables={checks['compiled_test_executables']}; Rust tests run=0."]
    else:
        lines += ["", "Release build checks: not run."]
    if tests_path.exists():
        checks = read_json(tests_path)
        lines += ["", "Runner contracts: " + ", ".join(f"{key}={value}" for key, value in checks.items()) + "."]
    else:
        lines += ["", "Runner contract tests: not run."]
    lines += ["", "Timing: one worker by default on all engines. Native receives --max-millis=max(60000, 2*TLC-original-ms); emitted TLC uses the same whole-call cutoff because --max-millis is native-only. Original TLC establishes and stores the baseline first; its measurement budget reserves enough of the remaining time box for two runs at twice that baseline and evidence retrieval. If the baseline cannot finish, the port pair remains unrun rather than inventing a 2x cutoff. Native gets 10 seconds of serialization/cleanup grace after its exploration budget.", "",
              "| Port / repro | Outcome | Native verdict / states | TLC verdict / states | Original verdict / states | Native transitions | Port TLC states generated | Original TLC states generated | Finding |",
              "| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |"]
    def cell(result):
        if result is None:
            return "not run"
        return f"{result['verdict']} / {result.get('states')}" + (f"; {result['detail']}" if result["verdict"] == "cutoff" else "")
    def table_line(row, extra=()):
        findings = row["reasons"] + ([row["expected"]["count_difference_reason"]]
            if row["expected"].get("count_difference_reason") else []) + list(extra)
        finding = "; ".join(findings).replace("|", "/").replace("\n", " ")
        return f"| `{row['port']}/model.tal` | {row['outcome']} | {cell(row['native'])} | {cell(row['tlc'])} | {cell(row['upstream'])} | {row['native'].get('transitions')} | {row['tlc'].get('generated')} | {(row['upstream'] or {}).get('generated')} | {finding} |"
    lines += [table_line(row) for row in rows]
    if late:
        lines += ["", "## TLC 1.8.0 group", "",
                  "These ports need TLC 1.8.0: TLC 1.7.4, the version Talia pins, gives a known wrong verdict on them. They run TLC via Talia on the jar given by --port-jar-180 (else on the pinned jar) and are not in the outcome counts above.", "",
                  "| Outcome | Port configurations |", "| --- | ---: |"]
        lines += [f"| {label} | {late_outcomes[label]} |" for label in ("agree", "differ", "Talia error", "not run")]
        lines += ["", "| Port / repro | Outcome | Native verdict / states | TLC verdict / states | Original verdict / states | Native transitions | Port TLC states generated | Original TLC states generated | Finding |",
                  "| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |"]
        lines += [table_line(row, [f"TLC jar: {row['port_tlc_jar'] or 'unrecorded'}", f"group: {row['tlc_group_reason']}"]) for row in late]
    lines += ["", "Reproduce a finding with the command recorded in runs/<engine>/<id>.json. Raw stdout/stderr and per-engine commands are retained next to it. Expected static-error fixtures intentionally do not validate; do not remove them from the suite.", "",
              "Remaining mapping candidates (by upstream path):", ""]
    lines += [f"- `{row['model']}` — `{row['java_test'] or row['config']}` ({row['reason']})" for row in backlog]
    if unresolved:
        lines += ["", "Mapping fixtures still needing a standalone expectation/driver review:", ""]
        lines += [f"- `{path}`" for path in unresolved]
    (args.out.parent / "summary.md").write_text("\n".join(lines) + "\n")
    print(f"Summary: ports={len(models)} run={len(executed)} agree={outcomes['agree']} differ={outcomes['differ']} Talia error={outcomes['Talia error']} unported={len(backlog)}"
          f" tlc-1.8.0 group={len(late)} (agree={late_outcomes['agree']} differ={late_outcomes['differ']})", flush=True)
    return 1 if outcomes["differ"] or outcomes["Talia error"] else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("list", "run", "report"))
    parser.add_argument("--ports", type=Path, default=ROOT / "tests/tlc-regression")
    parser.add_argument("--upstream", type=Path, default=RESULTS / "upstream")
    parser.add_argument("--classification", type=Path, default=RESULTS / "classification.json")
    parser.add_argument("--out", type=Path, default=RESULTS / "runs")
    parser.add_argument("--talia", type=Path, default=ROOT / "target/release/talia")
    parser.add_argument("--jar", type=Path, default=Path(os.environ.get("TALIA_TLC_JAR", ROOT / ".tools/tla2tools-1.7.4.jar")))
    parser.add_argument("--port-jar", type=Path, default=Path(os.environ.get("TALIA_TLC_JAR", ROOT / ".tools/tla2tools-1.7.4.jar")))
    parser.add_argument("--port-jar-180", type=Path, help="TLC 1.8.0 jar for ports with tlc_group 1.8.0")
    parser.add_argument("--community-jar", type=Path)
    parser.add_argument("--resume", action="store_true", help="continue a saved batch on the same machine")
    parser.add_argument("--lock-file", type=Path, help="VM shared gate, acquired for each engine run")
    parser.add_argument("--batch-start", type=int, default=0)
    parser.add_argument("--batch-size", type=int, default=122)
    parser.add_argument("--only", nargs="*")
    parser.add_argument("--java", default=shutil.which("java") or "java")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--memory-limit-mb", type=int, default=8192)
    parser.add_argument("--tlc-xmx", default="6g")
    parser.add_argument("--deadline-utc", help="required for run: time-box deadline with a UTC offset")
    args = parser.parse_args()
    for key in ("ports", "upstream", "classification", "out", "talia", "jar", "port_jar"):
        setattr(args, key, getattr(args, key).resolve())
    if args.community_jar:
        args.community_jar = args.community_jar.resolve()
    if args.port_jar_180:
        args.port_jar_180 = args.port_jar_180.resolve()
    if args.workers <= 0 or args.memory_limit_mb <= 0:
        parser.error("workers and memory budget must be positive")
    deadline = datetime.fromisoformat(args.deadline_utc) if args.deadline_utc else None
    if deadline and deadline.tzinfo is None:
        parser.error("deadline needs a UTC offset")
    if args.command == "run" and (deadline is None or deadline <= datetime.now(timezone.utc)):
        parser.error("run needs a future --deadline-utc to bound original TLC baseline measurements")
    inventory = read_json(args.classification)
    models = load_ports(args.ports, inventory["upstream_commit"])
    if args.command == "list":
        print(json.dumps(models, indent=2))
        return 0
    args.out.mkdir(parents=True, exist_ok=True)
    if args.command == "report":
        return report(args, models)
    if not args.talia.is_file() or not args.jar.is_file():
        parser.error("run requires a built Talia binary and TLC jar")
    started = args.out / "run-started.json"
    with started.open("w" if args.resume else "x") as handle:
        json.dump({"started_utc": datetime.now(timezone.utc).isoformat(),
                   "upstream_commit": inventory["upstream_commit"],
                   "workers": args.workers, "models": len(models)}, handle, indent=2)
    write_json(args.out / "environment.json", {
        "talia_sha256": hashlib.sha256(args.talia.read_bytes()).hexdigest(),
        "tlc_jar_sha256": hashlib.sha256(args.jar.read_bytes()).hexdigest(),
        "port_tlc_jar_sha256": hashlib.sha256(args.port_jar.read_bytes()).hexdigest(),
        "workers": args.workers,
        "talia_version": subprocess.run([str(args.talia), "--version"], text=True, capture_output=True).stdout.strip(),
        "java_version": subprocess.run([args.java, "-version"], text=True, capture_output=True).stderr.strip(),
    })
    (args.out / "tmp").mkdir(exist_ok=True)
    # Reuse the ports-parity Java worker/heap wrapper and process cleanup helpers.
    args.tlc_workers = args.workers
    args.java_wrapper = java_wrapper(args)
    wrapper = args.java_wrapper.read_text()
    # Originals use a final liveness check, matching the upstream Java drivers.
    # Periodic port checks can otherwise stop on the same counterexample before
    # the full graph exists, making their distinct-state counts incomparable.
    wrapper = wrapper.replace(f'exec {args.java} "${{out[@]}}"',
        'for argument in "${out[@]}"; do\n'
        '  if [ "$argument" = tlc2.TLC ]; then out+=(-lncheck final); break; fi\n'
        'done\n'
        f'{args.java} "${{out[@]}}" | tee -a "${{TLC_REGRESSION_JAVA_OUTPUT}}"\nexit "${{PIPESTATUS[0]}}"')
    args.java_wrapper.write_text(wrapper)
    signal.signal(signal.SIGTERM, stop_children)
    signal.signal(signal.SIGINT, stop_children)
    print(f"Running {len(models)} ports, three engines where originals are present, workers={args.workers}", flush=True)
    completed = 0
    selected = [m for m in models if args.only is None or m["id"] in args.only]
    selected = selected[args.batch_start:args.batch_start + args.batch_size]
    for model in selected:
        for key in ("upstream_module", "upstream_config"):
            if not (args.upstream / model[key]).is_file():
                raise ValueError(f"missing pinned original: {model[key]}")
    for index, model in enumerate(selected):
        remaining = (deadline - datetime.now(timezone.utc)).total_seconds()
        if remaining < 400:
            print(f"Time box: leaving {len(models) - index} configurations unrun", flush=True)
            break
        cutoff_ms = 60000
        module = args.upstream / model["upstream_module"]
        config = args.upstream / model["upstream_config"]
        if module.is_file() and config.is_file():
            # A baseline taking b seconds leaves room for two checks of 2b each.
            # Reserve 90 seconds for report serialization, retrieval and box stop.
            baseline_ms = min(300000, max(60000, math.floor((remaining - 90) * 1000 / 5)))
            run_command(args, model, "upstream", baseline_ms)
            original = original_result(args.out, model)
            if original["verdict"] == "timeout":
                print(f"{model['id']}: original baseline incomplete; port pair unrun", flush=True)
                continue
            meta = read_json(args.out / "upstream" / f"{model['id']}.json")
            cutoff_ms = max(60000, math.ceil(2000 * meta["measured_wall"]))
        for engine in ("native", "tlc"):
            run_command(args, model, engine, cutoff_ms)
        # One short count per case; detailed evidence stays on disk.
        native = parse_talia(args.out, model, "native")
        tlc = parse_talia(args.out, model, "tlc")
        print(f"{model['id']}: native={native['verdict']}/{native.get('states')} tlc={tlc['verdict']}/{tlc.get('states')}", flush=True)
        completed += 1
    write_json(args.out / "run-finished.json", {"finished_utc": datetime.now(timezone.utc).isoformat(), "models_planned": len(models), "models_completed": completed})
    result = report(args, models)
    return result or (1 if completed != len(selected) else 0)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        print(f"tlc_regression: {error}", file=sys.stderr)
        sys.exit(2)
