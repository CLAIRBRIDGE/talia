#!/usr/bin/env python3
"""Checks with Talia that a spec-trace log is a legal behavior of a self-model.

    validate_spec_trace.py --map MAP.json --log RUN.jsonl --talia BIN [options]

The script builds one `.tal` file: the model text, with the log as a constant. Each
marked action also requires that the next log entry names it and that the mapped
fields agree, and it advances `log_pos`. An action with no marker stays free, as a
field that the log does not record stays free. `talia check` then looks for a state
where the whole log is consumed. A binary search on the goal position finds the
first entry that no behavior of the model can follow.

Exit status: 0 the log is legal, 1 the log is not legal, 2 the tool could not decide.
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import traceback


class Refused(Exception):
    """The run is outside what this model covers: no verdict."""


def block_end(text, start):
    """Index just after the closing brace of the block that opens at or after start."""
    depth, i, opened = 0, start, False
    while i < len(text):
        ch = text[i]
        if ch == "#":
            i = text.find("\n", i)
            if i < 0:
                break
            continue
        if ch == '"':
            i = text.index('"', i + 1)
        elif ch == "{":
            depth, opened = depth + 1, True
        elif ch == "}":
            depth -= 1
            if opened and depth == 0:
                return i + 1
        i += 1
    raise Refused(f"no closing brace after offset {start}")


def drop_blocks(text, keyword):
    while True:
        match = re.search(rf"^{keyword} \w+.*\{{", text, re.M)
        if not match:
            return text
        text = text[: match.start()] + text[block_end(text, match.start()) :]


def traced_action(name, source, rule, caller_is_worker):
    """The action's text, with the log guard and the log writes added."""
    params = re.match(rf"(?:env )?action {name}(?:\((\w+)\))? \{{", source)
    open_end = params.end()
    thread = params.group(1) or "-1"
    same_thread = f"log_e.thread == {thread}"
    if params.group(1) and rule.get("param_field"):
        # The parameter is a state, not a thread.
        same_thread = f"log_e.{rule['param_field']} == {thread}"
    elif params.group(1) and caller_is_worker:
        # A level with one state runs on the caller, as model worker 0.
        same_thread = f"(log_e.thread == {thread} || (log_e.thread == -1 && {thread} == 0))"
    guards = [
        "  require log_pos < log_len",
        "  let log_e = log[log_pos]",
        f'  require log_e.act == "{name}" && {same_thread}',
    ]
    guards += [f"  require {expr}" for expr in rule.get("pre", [])]
    guards = "\n".join(guards).replace("E.", "log_e.")
    post = " && ".join(f"({expr})" for expr in rule.get("post", [])).replace("E.", "log_e.")
    write = "next {\n    log_pos' = log_pos + 1\n"
    if post:
        write += f"    log_ok' = {post}\n"
    body = re.sub(r"next \{\s*", lambda _: write, source[open_end:])
    return source[:open_end] + "\n" + guards + body


def derive_pool(entries, run, spurious):
    """The plan of level sizes comes from the log, as the model's parameters."""
    sizes = [e["count"] for e in entries if e["action"] == "pick_path"]
    # A stop can end a level between its loop entry and pick_path. The plan needs
    # that level, or the model would leave the loop one step too early.
    entered = sum(e["action"] == "level_loop_top" and e["exit"] == 0 for e in entries)
    stopped_in_level = entered > len(sizes)
    sizes += [1] * (entered - len(sizes))
    may_panic = sorted({e["thread"] for e in entries if e.get("unwinding") == 1})
    values = {
        "sizes": json.dumps(sizes),
        "workers": str(run["workers"]),
        "may_panic": "{" + ", ".join(map(str, may_panic)) + "}",
        "spurious": str(spurious),
        "early_stop": "True" if stopped_in_level else "False",
    }
    return values, entries


def search_claim_ids(entries, entry_lookup):
    """Claim timing is fixed for a search, independently of the lookup algorithm.
    Ordinary lookup may omit insert IDs. A separate assignment then shows late allocation.
    The model checks each assigned ID. With no insertion, neither route allocates an ID.
    """
    inserts = [e for e in entries if e["action"] == "claim_fingerprint_until_insert"]
    if not inserts:
        return False
    ids = [e["id"] for e in inserts if "id" in e]
    if len(ids) != len(inserts):
        if not entry_lookup and not ids and any(e["action"] == "seen_entry_assign" for e in entries):
            return False
        raise Refused("missing insert ID evidence for this search")
    if any(type(value) is not int or value < -1 or value >= 2**32 - 1 for value in ids):
        raise Refused("invalid insert ID")
    if -1 in ids and any(value >= 0 for value in ids):
        raise Refused("inconsistent insert ID timing")
    return ids[0] >= 0


def derive_search(entries, run, spurious):
    """A node is a state's assigned ID. The graph comes from the log: the search
    model's graph is a constant, and the log says what the real successors were."""
    returned = [e for e in entries if e["action"] == "worker_search_run_return"]
    if not returned:
        raise Refused("the log has no worker_search_run_return entry")
    if returned[0]["stopped"]:
        raise Refused("the run stopped early; the search model has no stop")
    node = {e["source"]: e["id"] for e in entries if e["action"] == "worker_search_run_fetch" and e["source"] != -1}
    source, graph = {}, {i: [] for i in node.values()}
    for e in entries:
        if e["action"] == "worker_search_run_fetch":
            source[e["thread"]] = e.get("id", -1)
        elif e["action"] == "worker_search_expand" and not e["exit"]:
            if e["target"] not in node:
                raise Refused(f"state {e['target']} was reached but never expanded")
            graph[source[e["thread"]]].append(node[e["target"]])
    if sorted(node.values()) != list(range(len(node))):
        raise Refused("the assigned IDs are not dense")
    level = [e for e in entries if e["action"] == "search_lifecycle_next_frontier"]
    first = entries.index(level[0]) if level else len(entries)
    initial = [e["id"] for e in entries[:first] if e["action"] == "worker_search_run_fetch" and e["source"] != -1]
    translated = []
    for e in entries:
        e = dict(e)
        for field in ("source", "target"):
            if field in e and e[field] != -1:
                e[field] = node[e[field]]
        translated.append(e)
    values = {
        "last_node": str(len(node) - 1),
        "initial": json.dumps(sorted(initial)),
        "graph": "{" + ", ".join(f"{k}: {json.dumps(v)}" for k, v in sorted(graph.items())) + "}",
        "workers": str(run["workers"]),
        "entry_lookup": "True" if run["entry_lookup"] else "False",
        "claim_id": str(search_claim_ids(entries, run["entry_lookup"])),
    }
    return values, translated


def ordered_batches(entries, workers, width):
    """Only a fetch in the same level after a full batch distinguishes the two routes."""
    if workers < 1 or width < 1:
        raise Refused("invalid ordered worker count or batch size")
    span = workers * width
    modes = set()
    fetched, merged, exhausted = 0, False, set()
    for e in entries:
        if e["action"] == "search_lifecycle_next_frontier":
            fetched, merged, exhausted = 0, False, set()
        elif e["action"] == "worker_store_merge_states":
            chunk = (fetched + workers - 1) // workers
            if not chunk or len(exhausted) != (fetched + chunk - 1) // chunk:
                raise Refused("incomplete fetch evidence or reduced ordered worker pool")
            merged = True
        elif e["action"] == "worker_search_run_fetch":
            thread = e["thread"]
            if e["source"] == -1:
                exhausted.add(thread)
                continue
            if merged or thread in exhausted or fetched == span:
                if fetched != span or len(exhausted) != workers:
                    raise Refused("unsupported ordered batch width or reduced worker pool")
                modes.add(merged)
                fetched, merged, exhausted = 0, False, set()
            fetched += 1
    if len(modes) > 1:
        raise Refused("inconsistent ordered publication schedule")
    return True in modes


def derive_ordered(entries, run, spurious):
    """Build the serial walk from source positions and successor order, independently
    of the IDs the publisher and workers report. A stop checks a prefix only."""
    if not run["dynamic"]:
        raise Refused("the run used --disable-opt dynamic-expansion, which has no markers")
    batches = ordered_batches(entries, run["workers"], run["batch_states"])
    source, edges, initial = {}, {}, {}
    first_level = True
    for e in entries:
        if e["action"] == "search_lifecycle_next_frontier":
            first_level = False
        elif e["action"] == "worker_search_run_fetch" and e["source"] != -1:
            state = e["source"]
            if state in edges:
                raise Refused("repeated ordered source or fingerprint collision")
            edges[state] = []
            source[e["thread"]] = state
            if first_level:
                initial[e["index"]] = state
        elif e["action"] == "worker_search_expand" and not e["exit"]:
            edges[source[e["thread"]]].append(e["target"])
    if not initial or sorted(initial) != list(range(len(initial))):
        raise Refused("missing initial positions in the ordered trace")
    roots = [initial[i] for i in range(len(initial))]
    depth = {state: 0 for state in roots}
    arrival = list(roots)
    for state in arrival:
        if state not in edges:
            if not run["stopped"]:
                raise Refused(f"state {state} was reached but never expanded")
            edges[state] = []
        for target in edges[state]:
            if target not in depth:
                depth[target] = depth[state] + 1
                arrival.append(target)
    if len(arrival) != len(edges):
        raise Refused("the logged graph does not reach every expanded state")
    order = arrival if run["arrival_order"] else sorted(arrival, key=run["states"].__getitem__)
    number = {state: n for n, state in enumerate(order)}
    translated = []
    for e in entries:
        e = dict(e)
        for field in ("source", "target"):
            if field in e and e[field] != -1:
                if e[field] not in number:
                    raise Refused("ordered marker refers to a state outside the graph")
                e[field] = number[e[field]]
        translated.append(e)
    fmt = lambda pairs: "{" + ", ".join(f"{k}: {v}" for k, v in sorted(pairs)) + "}"
    values = {
        "last_node": str(len(arrival) - 1),
        "initial": json.dumps([number[i] for i in roots]),
        "initial_id": fmt((number[state], i if i < len(roots) else -3) for i, state in enumerate(arrival)),
        "depth": fmt((number[i], depth[i]) for i in arrival),
        "graph": fmt((number[i], json.dumps([number[t] for t in edges[i]])) for i in arrival),
        "workers": str(run["workers"]),
        "entry_lookup": "True" if run["entry_lookup"] else "False",
        "publish_batches": str(batches),
    }
    return values, translated


DERIVE = {"pool": derive_pool, "search": derive_search, "ordered": derive_ordered}


def generate(model, rules, entries, run, spurious, goal):
    text = model
    text = drop_blocks(text, "spec")
    text = drop_blocks(text, "scenario")
    values, entries = DERIVE[rules["derive"]](entries, run, spurious)
    for pattern, template in rules.get("constants", {}).items():
        text, count = re.subn(rf"^{pattern}$", lambda _: template.format(**values), text, flags=re.M)
        if count != 1:
            raise Refused(f"constant pattern {pattern!r} matched {count} lines")
    for name, rule in rules["actions"].items():
        match = re.search(rf"^(?:env )?action {name}\b.*\{{", text, re.M)
        if not match:
            raise Refused(f"map names action {name}, which the model does not have")
        end = block_end(text, match.start())
        source = text[match.start() : end]
        traced = traced_action(name, source, rule, rules.get("caller_is_worker", False))
        if rule.get("optional"):
            # The original stays free, for a claim where the code never reached it.
            reduction = rules.get("hidden_require", {}).get(name)
            if reduction:
                head = re.match(r".*\{\n", source).end()
                free = source[:head] + f"  require {reduction}\n" + source[head:]
                text = text[: match.start()] + free + text[end:]
                end = match.start() + len(free)
            copy = re.sub(rf"^action {name}\b", f"action {name}_logged", traced)
            text = text[:end] + "\n" + copy + text[end:]
            text, count = re.subn(rf"^(\s+){name}(\(\w+\))?$", rf"\1{name}\2\n\1{name}_logged\2", text, flags=re.M)
            if count == 0:
                text, count = re.subn(rf"^(\s+choose \w+ in \w+ \{{ ){name}(\(\w+\) \}})$", rf"\1{name}\2\n\1{name}_logged\2", text, flags=re.M)
            if count != 1:
                raise Refused(f"optional action {name} is listed {count} times in a choose")
        else:
            text = text[: match.start()] + traced + text[end:]
    # A hidden action may have a require too: a reduction that keeps every behavior
    # the log can follow (the map says why each one is sound).
    for name, reduction in rules.get("hidden_require", {}).items():
        if name in rules["actions"]:
            continue
        match = re.search(rf"^(?:env )?action {name}\b.*\{{\n", text, re.M)
        if not match:
            raise Refused(f"hidden_require names action {name}, which the model does not have")
        text = text[: match.end()] + f"  require {reduction}\n" + text[match.end() :]
    text = text.replace("init {\n", "init {\n  log_pos = 0\n  log_ok = True\n", 1)
    fields = set()
    for rule in rules["actions"].values():
        for expr in rule.get("pre", []) + rule.get("post", []):
            fields.update(re.findall(r"\bE\.(\w+)", expr))
    fields = sorted(fields)
    def row(e):
        cells = [f'act: "{e["action"]}"', f'thread: {e["thread"]}']
        cells += [f"{k}: {e.get(k, -1)}" for k in fields]
        return "LogEntry(" + ", ".join(cells) + ")"
    columns = ", ".join(["act: String", "thread: Int"] + [f"{k}: Int" for k in fields])
    rows = ",\n  ".join(row(e) for e in entries)
    head = (
        f"# Generated by scripts/conformance/validate_spec_trace.py. Do not edit.\n"
        f"type LogEntry {{\n  LogEntry({columns})\n}}\n"
        f"const log = [\n  {rows}\n]\n"
        f"const log_len = {len(entries)}\n"
        f"const log_goal = {goal}\n"
        f"const log_epoch_base = {run.get('epoch', 0)}\n"
        "state log_pos: Int\nstate log_ok: Bool\n"
        "derived log_alive = log_ok\n"
    )
    scenario = "\n".join(f"  {k} = {v.format(**values)}" for k, v in rules["scenario"].items())
    tail = (
        "\nreach log_followed { log_ok && log_pos >= log_goal }\n"
        "spec trace {\n  check log_followed\n"
        + "".join(f"  check {name}\n" for name in rules.get("check", []))
        + "  constraint log_alive\n  allow Deadlock\n  run from_log\n}\n"
        + f"scenario from_log {{\n{scenario}\n}}\n"
    )
    return head + text + tail


def run_check(args, out, source):
    out.write_text(source)
    command = [args.talia, "check", "--json", "--workers", str(args.check_workers), "--timeout", str(args.timeout), str(out)]
    done = subprocess.run(command, capture_output=True, text=True)
    try:
        report = json.loads(done.stdout)
    except json.JSONDecodeError:
        print(done.stdout[-2000:], done.stderr[-2000:], sep="\n", file=sys.stderr)
        raise SystemExit(2)
    results = {job["property"]: job for job in report["jobs"]}
    if "log_followed" not in results:
        print(json.dumps(report)[:3000], file=sys.stderr)
        raise SystemExit(2)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--map", required=True)
    parser.add_argument("--log", required=True)
    parser.add_argument("--talia", required=True)
    parser.add_argument("--model", help="check against this model text instead of the map's model")
    parser.add_argument("--out", help="the generated .tal file; default: next to the log")
    parser.add_argument("--spurious", type=int, default=2)
    parser.add_argument("--check-workers", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    rules = json.loads(pathlib.Path(args.map).read_text())
    model = pathlib.Path(args.model or rules["model"]).read_text()
    lines = [json.loads(line) for line in pathlib.Path(args.log).read_text().splitlines()]
    if not lines or lines[0]["action"] != "#run":
        raise SystemExit(f"{args.log}: line 1 is not a #run entry")
    run = lines[0]
    if bool(run.get("ordered")) != (rules["derive"] == "ordered") and rules["derive"] != "pool":
        print(f"UNDECIDED {args.log}: this log belongs to the other mode of the search model")
        return 2
    if rules["derive"] == "pool" and run.get("ordered"):
        print(f"UNDECIDED {args.log}: the ordered search does not use the worker pool")
        return 2
    run["states"] = {e["hash"]: e["bytes"] for e in lines if e["action"] == "#state"}
    entries = [e for e in lines[1:] if e["action"] in rules["actions"]]
    if rules["derive"] == "ordered":
        ended = [e for e in entries if e["action"] == "worker_search_run_return"]
        if not ended:
            print(f"UNDECIDED {args.log}: the log has no worker_search_run_return entry")
            return 2
        run["batch_states"] = int(rules["scenario"]["batch_states"])
        run["stopped"] = bool(ended[0]["stopped"])
        if run["stopped"]:
            entries = [e for e in entries if e["action"] != "worker_search_run_return"]
        # The model has one edge step for a destination; the code has one for each
        # candidate. Edge preparation is independent, so the first one stands.
        kept, prepared = [], set()
        for e in entries:
            if e["action"] == "ordered_search_run_published":
                prepared = set()
            if e["action"] == "parallel_publication_edge":
                if e["target"] in prepared:
                    continue
                prepared.add(e["target"])
            kept.append(e)
        entries = kept
    if run["workers"] > 1 and not run["worker_pool"]:
        print(f"UNDECIDED {args.log}: the run used --disable-opt worker-pool, and those threads have no marker of their index")
        return 2
    if not entries:
        print(f"UNDECIDED {args.log}: no entry of this model")
        return 2
    for before, after in zip(lines, lines[1:]):
        if after["seq"] <= before["seq"]:
            print(f"note: sequence numbers do not ascend at seq {after['seq']}")
    out = pathlib.Path(args.out or args.log + ".tal")

    def source(goal):
        return generate(model, rules, entries, run, args.spurious, goal)

    try:
        results = run_check(args, out, source(len(entries)))
    except Refused as reason:
        print(f"UNDECIDED {args.log}: {reason}")
        return 2
    followed = results["log_followed"]["actual"]
    if followed not in ("Witness", "Unreachable"):
        print(f"UNDECIDED {args.log}: {followed}: {results['log_followed']['error']}")
        return 2
    if followed == "Witness":
        wrong = {k: v["actual"] for k, v in results.items() if not v["matched"]}
        states = results["log_followed"]["states"]
        prefix = " (prefix: the run stopped)" if run.get("stopped") else ""
        print(f"LEGAL {args.log}: {len(entries)} entries followed, workers {run['workers']}, {states} states{prefix}")
        if wrong:
            print(f"but model properties failed on this constrained run: {wrong}")
            return 1
        return 0
    low, high = 0, len(entries)
    while high - low > 1:
        goal = (low + high) // 2
        probe = run_check(args, out, source(goal))
        if probe["log_followed"]["actual"] == "Witness":
            low = goal
        else:
            high = goal
    print(f"NOT LEGAL {args.log}: entry {low} of {len(entries)} cannot be followed")
    for index in range(max(0, low - 4), min(len(entries), low + 2)):
        mark = ">>" if index == low else "  "
        print(f"{mark} {index}: {json.dumps(entries[index])}")
    return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception:
        # Exit status 1 means NOT LEGAL: a fault of this script must not look like it.
        traceback.print_exc()
        sys.exit(2)
