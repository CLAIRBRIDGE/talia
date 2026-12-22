#!/usr/bin/env python3
"""Compare update-fragment and hand-inlined forms through complete TLC graphs."""

import argparse
import json
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.conformance.check_compiled import ROOT, java_default, run_build, verify_jar
from scripts.build.compiler_driver import compile_sources, prepare
from scripts.conformance.validate_semantics import differences, read_graph


def structural_graph(build: Path, checks: Path, java: str, jar: Path):
    report = run_build(build, checks, java, jar, search="bfs")
    jobs = [job for job in report["jobs"] if job["kind"] == "structural"]
    if len(jobs) != 1 or jobs[0]["actual"] != "Holds" or not jobs[0]["matched"]:
        raise ValueError("expected one successful structural graph job")
    return read_graph(Path(jobs[0]["directory"]) / "graph.dot")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--java", default=java_default())
    parser.add_argument("--jar", type=Path, default=ROOT / ".tools/tla2tools-1.7.4.jar")
    args = parser.parse_args()
    verify_jar(args.jar)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    prepare()
    fixture = ROOT / "tests/fixtures/contracts"
    graphs = {}
    for name in ("fragment_updates", "fragment_updates_inlined"):
        build = compile_sources([fixture / f"{name}.tal"], out / f"{name}-build")
        graphs[name] = structural_graph(build, out / f"{name}-checks", args.java, args.jar)
    diff = differences(graphs["fragment_updates_inlined"], graphs["fragment_updates"])
    report = {
        "passed": not diff,
        "equivalent": not diff,
        "differences": diff,
        "states": len(graphs["fragment_updates"][0]),
        "transitions": len(graphs["fragment_updates"][1]),
        "scope": "Complete explicit Next graphs for one fragment model and its hand-inlined equivalent",
    }
    (out / "fragments.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f'Fragment graph equivalence {"PASS" if report["passed"] else "FAIL"}: {out / "fragments.json"}')
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
