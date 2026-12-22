#!/usr/bin/env python3
"""Run public TLA+ baselines and expected failures. Does not compile Talia."""

import argparse
import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.conformance.check_compiled import classify as classify_tool, java_default, run_tlc, verify_jar
from scripts.conformance.verify_public_sources import verify as verify_sources


ROOT = Path(__file__).resolve().parents[2]
REFERENCE = ROOT / "examples/public/reference"
CASES = [
    ("jugs-safety", "DieHard", "JugsSafety", None),
    ("jugs-reach", "DieHard", "JugsReach", "NotSolved"),
    ("jugs-overflow", "JugsOverflow", "JugsOverflow", "TypeOK"),
    ("ring-2", "Simple", "Ring2", None),
    ("ring-3", "Simple", "Ring3", None),
    ("ring-5", "Simple", "Ring5", None),
    ("ring-read-first", "RingReadFirst", "RingReadFirst", "PCorrect"),
]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def classify(returncode, output, expected_invariant):
    return classify_tool(returncode, output, {
        'kind': 'invariant', 'operator': expected_invariant or '',
        'expected': 'Counterexample' if expected_invariant else 'Holds',
    })[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jar", type=Path, required=True)
    parser.add_argument("--java", default=java_default())
    parser.add_argument("--search", choices=["bfs", "dfid"], default="bfs")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    jar = args.jar.resolve(strict=True)
    verify_jar(jar)
    provenance = verify_sources()
    output_dir = args.out.resolve()
    output_dir.mkdir(parents=True, exist_ok=False)

    report = {
        "started_at": datetime.now(timezone.utc).isoformat(),
        "scope": "Public TLA+ baseline safety checks; no Talia compilation or equivalence claim",
        "search": args.search,
        "jar_sha256": sha256(jar),
        "public_provenance": provenance,
        "inputs": {str(p.relative_to(ROOT)): sha256(p) for p in sorted(REFERENCE.iterdir()) if p.is_file()},
        "cases": [],
    }
    for name, module, config, invariant in CASES:
        run_dir = output_dir / name
        result = run_tlc(REFERENCE / f'{module}.tla', REFERENCE / f'{config}.cfg',
                         run_dir, args.java, jar, search=args.search)
        output, returncode = result['output'], result['returncode']
        expected = not result['timeout'] and classify(returncode, output, invariant)
        status = 'timeout' if result['timeout'] else 'expected_counterexample' if expected and invariant else 'completed' if expected else 'unexpected_result'
        report["cases"].append({
            "name": name, "command": result['command'], "returncode": returncode,
            "expected_invariant": invariant, "status": status,
            "matched_expectation": expected,
            "state_summary": [line for line in output.splitlines() if "states generated" in line],
            "log": f"{name}/tlc.log",
        })
        (output_dir / "results.json").write_text(json.dumps(report, indent=2) + "\n", encoding='utf-8')
        print(f"{name}: {status} (exit {returncode})", flush=True)
    return 0 if all(case["matched_expectation"] for case in report["cases"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
