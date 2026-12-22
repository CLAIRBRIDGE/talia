#!/usr/bin/env python3
"""List each recursive form in generated TLA+ and compare the list with a stored list.

TLC builds a recursive `LET` again at each call, and it cannot reuse a value under a prime or
under ENABLED. So a new recursive form, or one that moves to such a place, can make a model slow
with no failed test. This check makes the change visible. It runs no TLC.

    check_tla_recursion.py --talia target/release/talia            # emit all ports, then compare
    check_tla_recursion.py --emitted DIR                           # compare emitted entries
    check_tla_recursion.py --talia target/release/talia --update   # write the stored list

Exit 1 when a key is new. A key holds the spec, module, family, origin, holder, mode and context,
with fresh numbers and line numbers removed. A key that moves to another mode or context is a new
key. A key that goes away does not fail: the check prints the command that updates the list.
"""
import argparse
import glob
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[2]
STORED = os.path.join(ROOT, "tests", "golden", "tla-recursion.json")
PORTS = os.path.join(ROOT, "examples", "public", "ports")
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
CFG_TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\\\*[^\n]*|\(\*.*?\*\)|<-' + "|" + TOKEN.pattern + r"|\S", re.S)
HEAD = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)(\[[^\]]*\]|\([^=]*?\))?\s*==")
ORIGIN = re.compile(r"^\\\* (\S+):\d+:\d+")
CFG_SECTIONS = {
    "SPECIFICATION": "step",
    "INIT": "step",
    "NEXT": "step",
    "INVARIANT": "invariant",
    "INVARIANTS": "invariant",
    "PROPERTY": "property",
    "PROPERTIES": "property",
    "CONSTRAINT": "constraint",
    "CONSTRAINTS": "constraint",
    "ACTION_CONSTRAINT": "action_constraint",
    "ACTION_CONSTRAINTS": "action_constraint",
    "VIEW": "view",
    "SYMMETRY": "symmetry",
    "ALIAS": "alias",
    "POSTCONDITION": "postcondition",
}
CFG_CONSTANTS = {"CONSTANT", "CONSTANTS"}
CFG_OTHER = CFG_CONSTANTS | {"CHECK_DEADLOCK"}


def no_number(name):
    return re.sub(r"_?\d+$", "", name)


def no_text(text):
    return re.sub(r'"[^"]*"', '""', text)


def definitions(text):
    """Top-level definitions, each with its text, parameters and source origin."""
    found = {}
    recursive = set()
    current = None
    origin = ""
    for line in text.split("\n"):
        declared = re.match(r"^RECURSIVE\s+(.*)$", line)
        if declared:
            recursive.update(TOKEN.findall(re.sub(r"\([^)]*\)", "", declared.group(1))))
            continue
        comment = ORIGIN.match(line)
        if comment:
            origin = comment.group(1)
            continue
        head = HEAD.match(line)
        if head:
            current = head.group(1)
            parameters = head.group(2) or ""
            found[current] = {
                "text": [line[head.end() :]],
                "parameters": TOKEN.findall(parameters) if parameters.startswith("(") else [],
                "function": parameters.startswith("["),
                "origin": origin,
            }
            origin = ""
        elif current and line.startswith((" ", "\t")):
            found[current]["text"].append(line)
    for item in found.values():
        item["text"] = "\n".join(item["text"])
    return found, recursive


def variables_of(text):
    names = set()
    lines = text.split("\n")
    for index, line in enumerate(lines):
        if re.match(r"^VARIABLES?\b", line):
            names.update(TOKEN.findall(re.sub(r"^VARIABLES?", "", line).split("\\*")[0]))
            for following in lines[index + 1 :]:
                stripped = following.strip()
                if stripped.startswith("\\*"):
                    continue
                if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*\s*,?$", stripped):
                    break
                names.update(TOKEN.findall(stripped))
    return names


def primed_names(found):
    """The definitions that a prime covers, directly or by a call."""
    primed = set()
    for item in found.values():
        text = no_text(item["text"])
        for match in re.finditer(r"\)'", text):
            depth = 0
            start = match.start()
            while start >= 0:
                if text[start] == ")":
                    depth += 1
                elif text[start] == "(":
                    depth -= 1
                    if depth == 0:
                        break
                start -= 1
            if start >= 0:
                primed.update(TOKEN.findall(text[start : match.start()]))
        for match in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)'", text):
            primed.add(match.group(1))
        for match in re.finditer(r"UNCHANGED\s*(\([^)]*\)|[A-Za-z_][A-Za-z0-9_]*)", text):
            primed.update(TOKEN.findall(match.group(1)))
    return primed


def origin_of(item, entry):
    """Where a definition comes from: a library name, the port, or the emitter."""
    origin = item["origin"]
    if not origin:
        return "generated"
    if origin.startswith("talia:"):
        return origin
    return "port" if entry else "model"


def forms_in(item, name, recursive):
    """Each recursive form in a definition, as (family, kind)."""
    forms = []
    text = item["text"]
    for match in re.finditer(r"LET RECURSIVE\s+([A-Za-z_][A-Za-z0-9_]*)\(", text):
        forms.append((no_number(match.group(1)), "let_operator"))
    for match in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\[[A-Za-z_0-9]+ \\in [^\]]*\]\s*==", text):
        inner = match.group(1)
        if re.search(r"\b" + re.escape(inner) + r"\b", text[match.end() : match.end() + 6000]):
            forms.append((no_number(inner), "let_function"))
    if name in recursive:
        forms.append((no_number(name), "top_operator"))
    if item["function"] and re.search(r"\b" + re.escape(name) + r"\s*\[", no_text(text)):
        forms.append((no_number(name), "top_function"))
    return forms


def cfg_roots(path, module):
    roots = {context: set() for context in CFG_SECTIONS.values()}
    roots["override"] = set()
    overrides = {}
    if path is None:
        return roots, overrides
    with open(path, errors="ignore") as cfg:
        tokens = [t for t in CFG_TOKEN.findall(cfg.read()) if not t.startswith(("\\*", "(*"))]
    section = None
    for at, token in enumerate(tokens):
        if token in CFG_SECTIONS or token in CFG_OTHER:
            section = token
        elif section in CFG_SECTIONS and TOKEN.fullmatch(token):
            roots[CFG_SECTIONS[section]].add(token)
        elif section in CFG_CONSTANTS and token == "<-" and at and at + 1 < len(tokens):
            name = tokens[at - 1]
            scope = None
            target = at + 1
            if tokens[target] == "[" and target + 3 < len(tokens) and tokens[target + 2] == "]":
                scope = tokens[target + 1]
                target += 3
            replacement = tokens[target]
            if TOKEN.fullmatch(name) and TOKEN.fullmatch(replacement):
                roots["override"].add(replacement)
                if scope is None or scope == module:
                    overrides[name] = replacement
    return roots, overrides


def scan_module(path, cfg_files, spec, entry):
    with open(path, errors="ignore") as source:
        text = source.read()
    module = os.path.basename(path)[:-4]
    found, recursive = definitions(text)
    variables = variables_of(text)
    calls = {name: set(TOKEN.findall(no_text(item["text"]))) for name, item in found.items()}
    state = {name for name, item in found.items() if set(TOKEN.findall(no_text(item["text"]))) & variables}
    changed = True
    while changed:
        changed = False
        for name in found:
            if name not in state and calls[name] & state:
                state.add(name)
                changed = True

    def reach(roots, overrides):
        names = found.keys() | overrides.keys()
        seen = set()
        reached = set()
        stack = list(roots & names)
        while stack:
            name = stack.pop()
            if name not in seen:
                seen.add(name)
            if name in overrides:
                replacement = overrides[name]
                if replacement in names:
                    stack.append(replacement)
            else:
                reached.add(name)
                stack.extend((calls[name] & names) - seen)
        return reached

    steps = {name for name in found if name.startswith("spec_")}
    primed = primed_names(found)
    enabled = {
        token
        for item in found.values()
        for match in re.finditer(r"\b[WS]F_[^(\n]*\(", item["text"])
        for token in TOKEN.findall(item["text"][match.end() :].split("\n")[0])
    }
    contexts = {}
    for cfg in cfg_files or (None,):
        roots, overrides = cfg_roots(cfg, module)
        roots["step"].update(steps)
        roots["prime"] = primed
        roots["enabled"] = enabled
        for context, names in roots.items():
            contexts.setdefault(context, set()).update(reach(names, overrides))
    rows = []
    for name, item in found.items():
        for family, kind in forms_in(item, name, recursive):
            cached = not item["parameters"] and name not in state and module == "Model"
            where = sorted(context for context, names in contexts.items() if name in names)
            rows.append(
                {
                    "spec": spec,
                    "module": no_number(module),
                    "family": family,
                    "origin": origin_of(item, entry),
                    "holder": no_number(name),
                    "mode": f"{kind}:{'cached' if cached else 'per_call'}",
                    "context": ",".join(where) or "unreached",
                }
            )
    return rows


def scan_entry(folder, spec):
    cfg_files = glob.glob(os.path.join(folder, "*.cfg"))
    rows = []
    for path in sorted(glob.glob(os.path.join(folder, "*.tla"))):
        rows.extend(scan_module(path, cfg_files, spec, entry=True))
    return rows


def entries():
    """Each port source with a spec, as (folder, file). Same choice as the port test."""
    rows = []
    for manifest in sorted(glob.glob(os.path.join(PORTS, "*", "port.json"))):
        folder = os.path.dirname(manifest)
        for source in sorted(glob.glob(os.path.join(folder, "*.tal"))):
            text = open(source, errors="ignore").read()
            if "\nspec " in "\n" + text:
                rows.append((folder, os.path.basename(source)))
    return rows


def reason(run):
    """Why a compile failed: the first line of its output that is no `warning:` and no `help:` line (the error line, with its place cut)."""
    lines = [line.strip() for line in (run.stderr or run.stdout).split("\n") if line.strip()]
    errors = [line for line in lines if not line.startswith(("warning:", "help:"))]
    first = (errors or lines or [""])[0]
    return re.sub(r"^\S*?:\d+:\d+: ", "", first)[:120]


def emit(talia, out):
    """Compile each entry. A compile that fails names itself in the list, so a change shows."""
    talia = os.path.abspath(talia)

    def one(row):
        folder, source = row
        tag = os.path.basename(folder) + "--" + source[: -len(".tal")]
        run = subprocess.run(
            [talia, "compile", "--out", os.path.join(out, tag), source],
            cwd=folder,
            capture_output=True,
            text=True,
            timeout=300,
        )
        return tag, reason(run) if run.returncode else ""

    with ThreadPoolExecutor(4) as pool:
        return dict(pool.map(one, entries()))


def sort_key(row):
    return tuple(row.get(field, "") for field in ("spec", "module", "holder", "family", "mode", "context", "origin"))


def build(emitted, failed):
    rows = []
    for folder in sorted(glob.glob(os.path.join(emitted, "*"))):
        if os.path.isdir(folder) and glob.glob(os.path.join(folder, "*.tla")):
            rows.extend(scan_entry(folder, os.path.basename(folder)))
    unique = {json.dumps(row, sort_keys=True): row for row in rows}
    return {
        "forms": sorted(unique.values(), key=sort_key),
        "not_emitted": {tag: reason for tag, reason in sorted(failed.items()) if reason},
    }


def write(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as out:
        out.write('{\n  "not_emitted": ' + json.dumps(data["not_emitted"], indent=4, sort_keys=True) + ',\n')
        out.write('  "forms": [\n')
        lines = [json.dumps(row, sort_keys=True) for row in data["forms"]]
        out.write(",\n".join("    " + line for line in lines))
        out.write("\n  ]\n}\n")


def compare(stored, current):
    """Return (new, gone) as lists of keys."""
    have = {json.dumps(row, sort_keys=True) for row in stored["forms"]}
    now = {json.dumps(row, sort_keys=True) for row in current["forms"]}
    new = [json.loads(key) for key in sorted(now - have)]
    gone = [json.loads(key) for key in sorted(have - now)]
    return new, gone


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--talia", help="a talia binary: emit all ports with it")
    parser.add_argument("--emitted", help="a folder of emitted entries")
    parser.add_argument("--stored", default=STORED)
    parser.add_argument("--update", action="store_true", help="write the stored list")
    args = parser.parse_args()
    if bool(args.talia) == bool(args.emitted):
        parser.error("give --talia or --emitted")
    failed = {}
    with tempfile.TemporaryDirectory() as scratch:
        emitted = args.emitted or scratch
        if args.talia:
            failed = emit(args.talia, scratch)
        current = build(emitted, failed)
    print(f"{len(current['forms'])} recursive forms, {len(current['not_emitted'])} entries not emitted")
    if args.update:
        write(args.stored, current)
        print(f"wrote {args.stored}")
        return 0
    stored = json.load(open(args.stored))
    new, gone = compare(stored, current)
    moved = []
    for row in new:
        print("NEW  " + json.dumps(row, sort_keys=True))
    if args.talia:
        moved = sorted(set(current["not_emitted"]) ^ set(stored["not_emitted"]))
        for tag in moved:
            print(f"EMIT {tag}: this entry changed between emitted and not emitted")
    changed = []
    if args.talia:
        for tag in sorted(set(current["not_emitted"]) & set(stored["not_emitted"])):
            if current["not_emitted"][tag] != stored["not_emitted"][tag]:
                changed.append(tag)
                print(f"REASON {tag}\n  stored:  {stored['not_emitted'][tag]}\n  current: {current['not_emitted'][tag]}")
    if gone:
        print(f"{len(gone)} stored keys went away. Run: scripts/tlc/check_tla_recursion.py --talia BIN --update")
    if new:
        print("A new key means a new recursive form, or one that moved. Read why before you update the list.")
    if changed:
        print("A changed reason means an entry fails for another cause now. Read why before you update the list.")
    return 1 if new or gone or moved or changed else 0


if __name__ == "__main__":
    sys.exit(main())
