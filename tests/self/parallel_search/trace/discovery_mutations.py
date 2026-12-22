#!/usr/bin/env python3
"""Tier 1: writes one changed copy of search.tal per bug of the
discovery numbering, with the scenario and the property that must show it. Usage:
discovery_mutations.py OUT_DIR. OUT_DIR/manifest.tsv has name, scenario, property. The base model
holds all of them (permit_checks.sh, MODE=discovery)."""
import pathlib
import sys

MODEL = pathlib.Path("tests/self/parallel_search/search.tal")
MUTATIONS = {
    # The numbers follow the arrival of the first record, not the smallest key: they depend on
    # which worker was first in time (and so on the worker count).
    "d01_numbered_by_arrival": ("discovery_concurrent", "discovery_numbers_are_serial", [
        ("fn rank_key(s: Int) -> Int { cand_key[s] }", "fn rank_key(s: Int) -> Int { cand_time[s] }")]),
    # The confirm pass skips the state whose first record came last in time (a late state): the
    # states after it in key order get a number that is one too small.
    "d02_late_state_not_numbered": ("discovery_concurrent", "discovery_numbers_are_serial", [
        ("fn pend() -> Set(Int) { {s in nodes | claim[s] == -2 && discovery} }",
         "fn pend() -> Set(Int) {\n  let all = {s in nodes | claim[s] == -2 && discovery}\n"
         "  if set.size(all) > 1 { {s in all | cand_time[s] < set.max({cand_time[t] for t in all})} } else { all }\n}")]),
    # The run does not enter the candidate protocol before level 0.
    "d03_no_entry_before_level_zero": ("discovery_two", "candidate_mode_before_level_zero", [
        ("  require phase == 0 && init_cursor == list.length(initial) && !discovery\n",
         "  require phase == 0 && init_cursor == list.length(initial)\n")]),
    # The key kept for a state is its last record in key order, not its first.
    "d04_largest_key_kept": ("discovery_narrow", "discovery_numbers_are_serial", [
        ("key < cand_key[target[w]]\n", "key > cand_key[target[w]]\n")]),
    # The key leaves out the parent position: the transition index alone orders the states.
    "d05_key_without_parent_position": ("discovery_concurrent", "discovery_numbers_are_serial", [
        ("  let key = work[w] * 10 + edge[w]\n", "  let key = edge[w]\n")]),
    # A state that was numbered is numbered again at a later join (at most once more, so that the
    # range of `reservations` is not the first failure).
    "d06_state_numbered_twice": ("discovery_two", "no_double_claim", [
        ("fn pend() -> Set(Int) { {s in nodes | claim[s] == -2 && discovery} }",
         "fn pend() -> Set(Int) { {s in nodes | cand_key[s] >= 0 && reservations[s] < 2 && discovery} }")]),
}

def main(out: pathlib.Path) -> None:
    out.mkdir(parents=True, exist_ok=True)
    base = MODEL.read_text()
    rows = []
    for name, (scenario, prop, edits) in MUTATIONS.items():
        text = base
        for old, new in edits:
            if text.count(old) != 1:
                sys.exit(f"{name}: text found {text.count(old)} times: {old[:60]!r}")
            text = text.replace(old, new)
        (out / f"{name}.tal").write_text(text)
        rows.append(f"{name}\t{scenario}\t{prop}")
    (out / "manifest.tsv").write_text("\n".join(rows) + "\n")

if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]))
