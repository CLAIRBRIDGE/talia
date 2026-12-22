#!/usr/bin/env python3
"""Validate Talia ports and compare their TLC state counts with Examples."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.build.tool_settings import JAVA_STACK_ARGUMENT

ROOT = Path(__file__).resolve().parents[2]
COMMIT = "a997ee6813b7c20951311e3658a8579270d9f306"
JAR_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
DISTINCT = re.compile(r"([0-9][0-9,]*) distinct states found")


def run(command, *, cwd=ROOT, env=None, accepted=(0,), timeout=120, stderr=subprocess.STDOUT):
    result = subprocess.run(
        [str(part) for part in command], cwd=cwd, env=env,
        stdout=subprocess.PIPE, stderr=stderr, text=True, timeout=timeout,
    )
    if result.returncode not in accepted:
        raise ValueError(
            f"command exited {result.returncode}: {' '.join(map(str, command))}\n{result.stdout}"
        )
    return result


def confined(root, relative, suffix):
    if Path(relative).is_absolute():
        raise ValueError(f"absolute path in port metadata: {relative}")
    path = (root / relative).resolve()
    if path.parent != root.resolve() or path.suffix != suffix:
        raise ValueError(f"invalid port source path: {relative}")
    return path


def upstream_file(examples, relative, suffix):
    if Path(relative).is_absolute():
        raise ValueError(f"absolute upstream path: {relative}")
    path = (examples / relative).resolve()
    try:
        path.relative_to(examples.resolve())
    except ValueError as error:
        raise ValueError(f"upstream path escapes checkout: {relative}") from error
    if path.suffix != suffix or not path.is_file():
        raise ValueError(f"missing upstream {suffix} file: {relative}")
    return path


def state_count(output):
    matches = DISTINCT.findall(output)
    if not matches:
        raise ValueError("TLC output has no distinct-state count")
    return int(matches[-1].replace(",", ""))


def original_count(meta, examples, java, jar, destination, library=None):
    module = upstream_file(examples, meta["upstream_module"], ".tla")
    config = upstream_file(examples, meta["upstream_config"], ".cfg")
    destination.mkdir()
    command = [
        java, JAVA_STACK_ARGUMENT, "-Xmx1024m", "-XX:+UseParallelGC",
        f"-Djava.io.tmpdir={destination}",
        *([f"-DTLA-Library={library}"] if library else []),
        "-cp", str(jar), "tlc2.TLC", "-workers", "1", "-seed", "1", "-fp", "0",
        "-metadir", str(destination / "states"), "-config", str(config), str(module),
    ]
    result = run(command, cwd=destination, accepted=(0, 11, 12, 13))
    return state_count(result.stdout)


def generated_count(report, property_name):
    matches = [
        job for job in report.get("jobs", [])
        if job.get("engine") == "tlc" and job.get("property") == property_name
    ]
    if len(matches) != 1 or not isinstance(matches[0].get("states"), int):
        raise ValueError(f"expected one TLC state count for property {property_name!r}")
    return matches[0]["states"]


def update_markdown(results):
    path = ROOT / "docs/coverage/tla-examples.md"
    text = path.read_text(encoding="utf-8")
    start = "<!-- PORTS:START -->"
    end = "<!-- PORTS:END -->"
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError("coverage Markdown has no unique ports section")
    lines = [start]
    for result in results:
        line = (
            f"- `{result['name']}` — ported, live comparison passed "
            f"({result['generated_distinct_states']:,} distinct states)."
        )
        not_covered = result.get("not_covered", [])
        if not_covered:
            line += f" Not covered: {', '.join(not_covered)}."
        lines.append(line)
    lines.append(end)
    before, tail = text.split(start, 1)
    _, after = tail.split(end, 1)
    path.write_text(before + "\n".join(lines) + after, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", type=Path, required=True)
    parser.add_argument("--ports", type=Path, default=ROOT / "examples/public/ports")
    parser.add_argument("--talia", type=Path, default=ROOT / "target/debug/talia")
    parser.add_argument("--jar", type=Path, default=ROOT / ".tools/tla2tools-1.7.4.jar")
    parser.add_argument("--java", default=shutil.which("java") or "java")
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument(
        "--tla-library",
        help="extra TLA+ module path for upstream specs (e.g. tlapm/library for TLAPS)",
    )
    parser.add_argument("--report", type=Path, default=ROOT / "docs/coverage/ports-validation.json")
    args = parser.parse_args()

    examples = args.examples.resolve()
    if not (examples / "manifest-schema.json").is_file():
        parser.error("--examples must point at the pinned tlaplus/Examples checkout")
    if not args.talia.is_file():
        parser.error(f"Talia binary not found: {args.talia}; run cargo build --locked")
    if hashlib.sha256(args.jar.read_bytes()).hexdigest() != JAR_SHA256:
        parser.error("TLC jar is not the pinned 1.7.4 artifact")

    metadata = sorted(args.ports.glob("*/port.json"))
    if not metadata:
        parser.error(f"no ports found under {args.ports}")
    results = []
    with tempfile.TemporaryDirectory(prefix="talia-ports-") as temporary:
        temporary = Path(temporary)
        for metadata_path in metadata:
            port = metadata_path.parent.resolve()
            meta = json.loads(metadata_path.read_text(encoding="utf-8"))
            if meta.get("format") != 1 or meta.get("upstream_commit") != COMMIT:
                raise ValueError(f"unsupported or unpinned metadata: {metadata_path}")
            sources = [confined(port, source, ".tal") for source in meta["sources"]]
            name = port.name
            run([args.talia, "validate", *sources])
            build = temporary / f"{name}-build"
            run([args.talia, "compile", *sources, "--out", build])
            module = build / "Model.tla"
            run([args.java, JAVA_STACK_ARGUMENT, "-cp", args.jar, "tla2sany.SANY", module], cwd=build)

            environment = os.environ.copy()
            environment["TALIA_TLC_JAR"] = str(args.jar.resolve())
            # Exit 1 is accepted only for a result conditional on an unverified view:
            # such a job does not pass, but it still names a verdict and a state count. Any other failure stops.
            checked = run(
                [args.talia, "check", *sources, "--engine", "parity", "--json", "--timeout", args.timeout],
                env=environment, timeout=args.timeout * 4, accepted=(0, 1),
                # The start line about the memory limit is on stderr; the report is all of stdout.
                stderr=subprocess.PIPE,
            )
            report = json.loads(checked.stdout)
            conditional = sorted({
                job["view"]["name"] for job in report.get("jobs", [])
                if (job.get("view") or {}).get("conditional")
            })
            failed = [
                job.get("property") for job in report.get("jobs", [])
                if not job.get("matched")
                and not ((job.get("view") or {}).get("conditional")
                         and job.get("actual") == job.get("expected"))
            ]
            if checked.returncode != 0 and (failed or not conditional):
                raise ValueError(f"{name}: talia check exited {checked.returncode}; failed jobs {failed}")
            expected_outcome = {
                "success": "Holds",
                "safety failure": "Counterexample",
                "liveness failure": "Counterexample",
                "deadlock failure": "Deadlock",
            }.get(meta["manifest_result"])
            authored = [job for job in report.get("jobs", []) if job.get("property") != "<structural>"]
            if expected_outcome and not any(job.get("expected") == expected_outcome for job in authored):
                raise ValueError(
                    f"{name}: no authored expectation represents manifest result {meta['manifest_result']!r}"
                )
            expected = meta.get("manifest_distinct_states")
            property_name = "<structural>"
            if expected is None:
                expected = original_count(
                    meta, examples, args.java, args.jar.resolve(), temporary / f"{name}-upstream",
                    args.tla_library,
                )
                property_name = meta["comparison_property"]
            actual = generated_count(report, property_name)
            if actual != expected:
                raise ValueError(f"{name}: generated {actual} distinct states; upstream has {expected}")
            result = {
                "name": name,
                "upstream_module": meta["upstream_module"],
                "upstream_config": meta["upstream_config"],
                "comparison_property": property_name,
                "generated_distinct_states": actual,
                "upstream_distinct_states": expected,
                "all_expectations_matched": all(job.get("matched") for job in report.get("jobs", [])),
            }
            if conditional:
                result["conditional_on_unverified_view"] = conditional
            if meta.get("not_covered"):
                result["not_covered"] = meta["not_covered"]
            results.append(result)
            print(f"{name}: {actual} distinct states MATCH", flush=True)

    payload = {
        "format": 1,
        "upstream_commit": COMMIT,
        "engine": "parity",
        "ports": results,
    }
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    update_markdown(results)
    print(f"Validated {len(results)} ports; report: {args.report}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, json.JSONDecodeError, subprocess.TimeoutExpired) as error:
        raise SystemExit(f"port validation failed: {error}")
