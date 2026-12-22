#!/usr/bin/env python3
"""Both-sides test of each TLA+ emitter rule: left and right on small values, on TLC.

    check_tla_rules.py --java JAVA --jar tla2tools.jar [--rule NAME]

Each file in tests/tla-rules/ gives a rule. It does not depend on a model.

  definitions  text before Left and Right
  left, right  the bodies of Left(v) and Right(v)
  values       tuple elements: left and right give the same result, with no failure
  failing      values where left and right fail in the same way; `expect` is in the failure
  refused      values where the sides differ: this is why the side condition exists

The values share one TLC run. Each failing or refused value runs both sides in its own run,
because TLA+ cannot catch a failure. A rule costs 1 run, plus 2 runs per such value.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

RULES = os.path.join(os.path.dirname(__file__), "..", "..", "tests", "tla-rules")

SPEC = """---- MODULE Rule ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE unused
{definitions}
Left(v) == {left}
Right(v) == {right}
{assumptions}
Init == unused = 0
Next == unused' = unused
====
"""


def run(java, jar, folder, spec):
    with open(os.path.join(folder, "Rule.tla"), "w") as out:
        out.write(spec)
    with open(os.path.join(folder, "Rule.cfg"), "w") as out:
        out.write("INIT Init\nNEXT Next\n")
    # TLC names its state folder by the second, so 2 runs in one second need 2 folders.
    meta = tempfile.mkdtemp(dir=folder)
    result = subprocess.run(
        [java, "-Xss64m", "-Xmx512m", "-cp", jar, "tlc2.TLC", "-workers", "1", "-deadlock", "-metadir", meta, "Rule"],
        cwd=folder,
        capture_output=True,
        text=True,
        timeout=120,
    )
    return result.returncode, result.stdout + result.stderr


def failure(output):
    """The text of the first failure, with no position in the spec. None when TLC finished."""
    if "Model checking completed. No error has been found." in output:
        return None
    lines = []
    for line in output.splitlines():
        if line.startswith(("TLC2 Version", "Running", "Parsing", "Semantic", "Finished", "Starting")):
            continue
        if re.match(r"^(Warning|@!@!@)", line):
            continue
        if line.startswith(("Attempted", "The first argument", "The second argument", "The argument", "Assumption", "Error:", '"Talia')):
            lines.append(re.sub(r"\bline \d+, col \d+ to line \d+, col \d+.*", "", line))
    return "\n".join(lines) or output[-400:]


def spec(rule, assumptions):
    return SPEC.format(
        definitions=rule.get("definitions", ""),
        left=rule["left"],
        right=rule["right"],
        assumptions=assumptions,
    )


def check(rule, name, java, jar, folder):
    faults = []
    values = rule.get("values", [])
    set_of_values = rule.get("value_set")
    tests = []
    if values:
        items = ", ".join(values)
        tests.append(
            f"ASSUME LET vs == <<{items}>> IN \\A i \\in DOMAIN vs: Left(vs[i]) = Right(vs[i])"
        )
    if set_of_values:
        tests.append(f"ASSUME \\A v \\in {set_of_values}: Left(v) = Right(v)")
    code, output = run(java, jar, folder, spec(rule, "\n".join(tests)))
    if failure(output) is not None:
        faults.append(f"{name}: the values do not agree:\n{failure(output)}")
    count = len(values)
    for case in rule.get("failing", []):
        sides = []
        for side in ("Left", "Right"):
            test = f"ASSUME {side}({case['value']}) = {side}({case['value']})"
            _, output = run(java, jar, folder, spec(rule, test))
            sides.append(failure(output))
        if None in sides or sides[0] != sides[1] or case["expect"] not in sides[0]:
            faults.append(f"{name}: {case['value']}: not the same failure: {sides}")
        count += 1
    for case in rule.get("refused", []):
        sides = []
        for side in ("Left", "Right"):
            # A side that holds and one that fails, or 2 results that differ, both show it.
            test = f"ASSUME {side}({case['value']}) = {side}({case['value']})"
            _, output = run(java, jar, folder, spec(rule, test))
            sides.append(failure(output))
        differ = sides[0] != sides[1]
        if not differ:
            test = f"ASSUME Left({case['value']}) = Right({case['value']})"
            _, output = run(java, jar, folder, spec(rule, test))
            differ = failure(output) is not None
        if not differ:
            faults.append(f"{name}: {case['value']}: the sides agree, so no side condition is shown")
        count += 1
    return count, faults


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--java", required=True)
    parser.add_argument("--jar", required=True)
    parser.add_argument("--rule", help="only the rule file with this name")
    args = parser.parse_args()
    faults = []
    for file in sorted(os.listdir(RULES)):
        name = file.removesuffix(".json")
        if not file.endswith(".json") or args.rule not in (None, name):
            continue
        with open(os.path.join(RULES, file)) as source:
            rules = json.load(source)
        for index, rule in enumerate(rules):
            label = f"{name}/{rule.get('name', index)}"
            with tempfile.TemporaryDirectory() as folder:
                count, found = check(rule, label, args.java, args.jar, folder)
            print(f"{'FAIL' if found else 'ok  '} {label}: {count} cases, {len(found)} faults")
            faults.extend(found)
    for fault in faults:
        print(fault)
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
