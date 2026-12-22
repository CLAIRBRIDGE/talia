#!/usr/bin/env python3
"""Prototype of the view-safety definition, Part C. Not a test, not part of talia.

For a small finite model it reads the graph of the model WITHOUT the view
(`talia check --json --graph --workers 1` on a copy of the file whose only spec has
the view spec's clauses minus `view` and `expect`), and then:

1. strict: is "same view value" a bisimulation on the reachable states? (Two states
   of one view value have the same observations and the same set of
   (step observation, view value of the target).)
2. weak: are any two reachable states of one view value bisimilar? (Coarsest
   partition that respects the observations; Part B's definition.)
3. it replays the search WITH the view on that graph (ordered search, generation
   order, 1 worker: the first candidate of a view value is kept), and
4. runs option C2 on each dropped candidate: compare it with the kept state of its
   view value (observations and the set of (step observation, successor view value)).
   With --depth N it also compares the successors of the dropped state with the kept
   states of their view values, N steps down.

The view, the state atoms and the step atoms of each model are written below in
Python (MODELS): the graph holds state values only. Action arguments are not in the
graph, so a step is labelled by its action name only.

Usage: view_safety.py MODEL_KEY GRAPH_JSON [--depth N]
       view_safety.py --variant TAL_FILE VIEW_SPEC OUT_FILE   (write the no-view copy)
"""
import json
import re
import sys


def variant(path, view_spec, out):
    """Copy a .tal file, drop every spec, add `spec probe` = VIEW_SPEC minus view/expect."""
    text = open(path).read()
    specs = {}
    result = []
    i = 0
    pattern = re.compile(r"^spec ([A-Za-z_][A-Za-z_0-9]*) *\{", re.M)
    while True:
        m = pattern.search(text, i)
        if not m:
            result.append(text[i:])
            break
        result.append(text[i:m.start()])
        depth, j = 0, m.end() - 1
        while True:
            if text[j] == "{":
                depth += 1
            elif text[j] == "}":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        specs[m.group(1)] = text[m.end():j]
        i = j + 1
    body = specs[view_spec]
    if "\n" not in body.strip():
        lines = [body.strip()]
    else:
        lines = [line.strip() for line in body.splitlines() if line.strip()]
    kept = [line for line in lines if not line.startswith(("view ", "expect "))]
    probe = "spec probe {\n" + "".join("  " + line + "\n" for line in kept) + "}\n"
    with open(out, "w") as f:
        f.write("".join(result).rstrip() + "\n\n" + probe)


def load(path):
    data = json.load(open(path))
    graph = data.get("graph")
    if graph is None:
        sys.exit("no graph: " + str(data.get("graph_omitted")))
    names = []
    for p in graph["paths"]:
        name = graph["variables"][p["variable"]]
        for step in p["steps"]:
            name += "[" + json.dumps(step.get("key", step)) + "]"
        names.append(name)
    states = []
    for row in graph["states"]:
        states.append({names[k]: graph["values"][k][v] for k, v in enumerate(row)})
    actions = [a["action"] for a in graph["actions"]]
    flat = graph["edges"]
    edges = [[] for _ in states]
    for k in range(0, len(flat), 3):
        edges[flat[k]].append((flat[k + 1], actions[flat[k + 2]]))
    return states, graph["initial"], edges


def same(x):
    return json.dumps(x, sort_keys=True)


# Each model: view(s), atoms(s) (the state atoms the checks read), step(s, t, action)
# (the step atoms), stopped(s) (a constraint stops s), labels (action names are read:
# fairness or a step atom names an action), enabled (fairness reads the set of enabled
# actions), deadlock (deadlock is checked: no `allow Deadlock`).
def counter(view, atoms, **extra):
    base = dict(view=view, atoms=atoms, step=lambda s, t, a: (), stopped=lambda s: False,
                labels=False, enabled=False, deadlock=False)
    base.update(extra)
    return base


X = lambda s: s["x"]
MODELS = {
    "merge_count.with_parity": counter(lambda s: X(s) % 2,
                                       lambda s: (X(s) != 3, X(s) == 3, X(s) == 1),
                                       labels=True, enabled=True),
    "merge_count.with_cap": counter(lambda s: min(X(s), 2),
                                    lambda s: (X(s) != 3, X(s) == 3, X(s) == 1),
                                    labels=True, enabled=True),
    "c2_miss.with_parity": counter(lambda s: X(s) % 2, lambda s: (X(s) != 3,)),
    "c2_miss.with_cap": counter(lambda s: min(X(s), 2), lambda s: (X(s) != 6,)),
    "tlc_atom_place.with_cap": counter(lambda s: min(X(s), 2), lambda s: (X(s) == 3,),
                                       labels=True, enabled=True),
    "tlc_edge_drop.with_view": counter(X, lambda s: (),
                                       step=lambda s, t, a: (a == "back_a",),
                                       labels=True, enabled=True, deadlock=True),
    "kept_order.main": counter(X, lambda s: (X(s) != 2,)),
    "order_c2_miss.main": counter(X, lambda s: (X(s) != 3,)),
    "kept_race_slow.main": counter(lambda s: (X(s), s["z"]), lambda s: (X(s) != 3,)),
    "fair_enabled.with_view": counter(X, lambda s: (X(s) == 0,), labels=True, enabled=True),
    "view_multi.main": counter(X, lambda s: (X(s) != 2,), deadlock=True),
    "view_hidden.main": counter(X, lambda s: (X(s) <= 2, s["y"] != 2, s["y"] + 1 >= 1),
                                deadlock=True),
    # Structural job only: no state atom; deadlock is checked (no `allow Deadlock`).
    "view_hidden_step.main": counter(X, lambda s: (), deadlock=True),
    "constraints_view.main": counter(lambda s: (s["counter"] % 2, s["counter"] == 0),
                                     lambda s: (s["counter"] < 5, s["counter"] == 4),
                                     deadlock=True),
    "constraints_combined.main": counter(lambda s: s["counter"] >= 0,
                                         lambda s: (s["counter"] == 0,), deadlock=True,
                                         stopped=lambda s: not (s["counter"] < 1)),
    "instance_clauses.main": counter(lambda s: s["c.count"] if "c.count" in s else same(s),
                                     lambda s: (), deadlock=True),
    # Hidden state never changes: only the injectivity test is needed.
    "Github1487.regression_spec": counter(lambda s: (s["i"], s["k"]), lambda s: ()),
    "LazySetPredDiskStateQueue.regression_spec": counter(lambda s: (same(s["w"]), s["i"], s["k"]),
                                                         lambda s: ()),
    "LazySetPredDiskStateQueue__b.regression_spec": counter(lambda s: (same(s["w"]), s["i"], s["k"]),
                                                            lambda s: ()),
    "LazyValueDiskStateQueue.regression_spec": counter(lambda s: (s["i"], s["k"]), lambda s: ()),
}


def analyse(key, path, depth):
    m = MODELS[key]
    states, initial, edges = load(path)
    n = len(states)
    view = [same(m["view"](s)) for s in states]
    stopped = [m["stopped"](s) for s in states]

    def obs(i):
        o = [same(m["atoms"](states[i])), stopped[i]]
        if m["enabled"]:
            o.append(sorted({a for _, a in edges[i]}))
        if m["deadlock"]:
            o.append(not edges[i] and not stopped[i])
        return same(o)

    def label(i, t, a):
        return same([a if m["labels"] else "", m["step"](states[i], states[t], a)])

    def key_of(i):
        return ("stopped", i) if stopped[i] else ("view", view[i])

    def signature(i, block):
        return same([obs(i), sorted({same([label(i, t, a), block(t)]) for t, a in edges[i]})])

    # 1. strict: same view value => same signature with the view value of the target.
    classes = {}
    for i in range(n):
        classes.setdefault(key_of(i), []).append(i)
    strict_fail = None
    for members in classes.values():
        sigs = {signature(i, lambda t: same(key_of(t))) for i in members}
        if len(sigs) > 1 and strict_fail is None:
            strict_fail = members[:2]
    # 2. weak: coarsest bisimulation that respects obs and step labels.
    block = [obs(i) for i in range(n)]
    while True:
        new = [signature(i, lambda t: block[t]) for i in range(n)]
        ids = {}
        new = [ids.setdefault(sig, len(ids)) for sig in new]
        if len(set(new)) == len(set(block)):
            block = new
            break
        block = new
    weak_fail = None
    for members in classes.values():
        if len({block[i] for i in members}) > 1:
            weak_fail = members[:2]
            break
    # 3. replay the search with the view.
    kept, order, dropped = {}, [], {}
    for i in initial:
        k = key_of(i)
        if k not in kept:
            kept[k] = i
            order.append(i)
        elif kept[k] != i:
            dropped.setdefault(i, kept[k])
    transitions = 0
    q = 0
    while q < len(order):
        s = order[q]
        q += 1
        if stopped[s]:
            continue
        for t, _ in edges[s]:
            transitions += 1
            k = key_of(t)
            if k not in kept:
                kept[k] = t
                order.append(t)
            elif kept[k] != t:
                dropped.setdefault(t, kept[k])

    # 4. C2 on each dropped candidate, with look-ahead `depth`.
    def kept_signature(i):
        return signature(i, lambda t: same(key_of(t)))

    c2_fail = None
    expansions = 0
    for t, k in dropped.items():
        frontier, seen = [t], {t}
        for level in range(depth + 1):
            nxt = []
            for u in frontier:
                expansions += 1
                ku = kept.get(key_of(u))
                if ku is None or kept_signature(u) != kept_signature(ku):
                    c2_fail = c2_fail or (t, k, u, ku, level)
                for v, _ in edges[u]:
                    if v not in seen:
                        seen.add(v)
                        nxt.append(v)
            frontier = nxt
    verdict_atoms_full = {same(m["atoms"](states[i])) for i in range(n)}
    verdict_atoms_kept = {same(m["atoms"](states[i])) for i in order}
    show = lambda i: None if i is None else states[i]
    print(json.dumps({
        "model": key,
        "reachable_states_without_view": n,
        "view_values": len(classes),
        "kept_states_replayed": len(order),
        "transitions_from_kept": transitions,
        "dropped_candidates_distinct": len(dropped),
        "c2_depth": depth,
        "c2_extra_expansions": expansions,
        "strict_safe": strict_fail is None,
        "strict_witness": [show(i) for i in strict_fail] if strict_fail else None,
        "weak_safe": weak_fail is None,
        "weak_witness": [show(i) for i in weak_fail] if weak_fail else None,
        "c2_refuses": c2_fail is not None,
        "c2_witness": None if c2_fail is None else {
            "dropped": show(c2_fail[0]), "kept": show(c2_fail[1]),
            "differs_at": show(c2_fail[2]), "its_kept": show(c2_fail[3]),
            "steps_below_dropped": c2_fail[4]},
        "atom_values_missed_by_view": sorted(verdict_atoms_full - verdict_atoms_kept),
        "kept_states": [states[i] for i in order][:12],
    }, sort_keys=True))


if __name__ == "__main__":
    if sys.argv[1] == "--variant":
        variant(sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        d = int(sys.argv[sys.argv.index("--depth") + 1]) if "--depth" in sys.argv else 0
        analyse(sys.argv[1], sys.argv[2], d)
