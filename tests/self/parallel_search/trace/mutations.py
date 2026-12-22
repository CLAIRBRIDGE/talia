#!/usr/bin/env python3
"""Writes one changed copy of search.tal per code bug, with the scenario that shows
it. Usage: mutations.py OUT_DIR. Each copy must give a counterexample or a deadlock
when `talia check --scenario SCENARIO` runs on it. m08 and m09 change only how a
worker takes its work; `each_position_once` catches them. m10 changes only which
workers run: no model property can see it (NOTES.md), and the trace validator does."""
import pathlib
import sys

MODEL = pathlib.Path("tests/self/parallel_search/search.tal")
MUTATIONS = {
    "m01_publish_out_of_order": ("ordered_two", [
        ("  require pub_cursor notin candidates || claim[pub_cursor] >= 0\n  next { pub_cursor' = pub_cursor + 1 }",
         "  next { pub_cursor' = if pub_cursor == 4 { 0 } else { pub_cursor + 1 } }"),
    ]),
    "m02_publish_skips_a_candidate": ("ordered_two", [
        ("  require pub_cursor notin candidates || claim[pub_cursor] >= 0\n", ""),
    ]),
    "m03_publish_id_not_advanced": ("ordered_two", [
        ("  next { rows'[pub_cursor] = True\n    next_id'      = next_id + 1\n", "  next { rows'[pub_cursor] = True\n"),
    ]),
    "m04_no_lookup_before_insert": ("ordered_two", [
        ("  require phase == 1 && pc[w] == 4\n", "  require phase == 1 && (pc[w] == 4 || pc[w] == 5)\n"),
    ]),
    "m05_reserve_always_wins": ("direct_two", [
        ("  when claim[target[w]] == -2 {\n", "  when claim[target[w]] != -3 {\n"),
    ]),
    "m06_frontier_not_sorted": ("direct_two", [
        ("if worker_count > 1 && !ordered { by_assigned_id(next_frontier) } else { next_frontier }",
         "next_frontier"),
    ]),
    "m07_next_id_not_advanced": ("direct_two", [
        ("  next { allocated'[w] = next_id\n    next_id'                 = next_id + 1\n", "  next { allocated'[w] = next_id\n"),
    ]),
    "m08_block_position_repeated": ("ordered_three_block", [
        ("next { work'[w] = work[w] + 1\n", "next { work'[w] = work[w]\n"),
    ]),
    "m09_block_ignored_by_cursor": ("ordered_three_block", [
        ("next { cursor' = cursor + block\n", "next { cursor' = cursor + 1\n"),
    ]),
    "m10_chunk_rule_ignored": ("ordered_three", [
        ("if ordered && wanted > 1 {", "if False {"),
    ]),
    "m11_last_batch_dropped": ("ordered_two_batch", [
        ("  require (ordered || disk) && !collect_pending && batch_end < list.length(frontier)\n",
         "  require (ordered || disk) && !collect_pending && batch_end + level_batch(list.length(frontier)) <= list.length(frontier)\n"),
        ("  require !collect_pending && (publish_batches || batch_end >= list.length(frontier))\n",
         "  require !collect_pending && batch_end + level_batch(list.length(frontier)) > list.length(frontier)\n"),
    ]),
    "m12_stop_publishes_partial_level": ("ordered_two_batch_stop", [
        ("  next { phase' = 7\n    stop_reason' = 1 }",
         "  next { phase' = 2\n    published'  = {s in nodes | claim[s] >= 0}\n    pub_cursor' = 0 }"),
    ]),
    "m13_block_crosses_batch": ("ordered_two_batch_block", [
        ("      block_left'[w] = max(0, min(block, batch_end - cursor) - 1)\n",
         "      block_left'[w] = max(0, min(block, list.length(frontier) - cursor) - 1)\n"),
    ]),
    "m14_parity_stop_in_deadlock_level": ("ordered_two_parity", [
        ("  let stop = parity && dead_next >= 0 && claim[dead_next] < claim[frontier[0]]\n",
         "  let stop = parity && dead_next >= 0\n"),
    ]),
    "m15_parity_stop_before_checks": ("ordered_two_parity", [
        ("  next { phase' = if list.length(next_frontier) == 0 { 6 } else { 1 }\n",
         "  next { phase' = if list.length(next_frontier) == 0 { 6 } else { if parity && dead >= 0 { 7 } else { 1 } }\n"
         "    stop_reason' = if parity && dead >= 0 && list.length(next_frontier) > 0 { 2 } else { stop_reason }\n"),
    ]),
    "m16_parent_is_last_source": ("ordered_three", [
        ("    parent'[pub_cursor]       = set.min(", "    parent'[pub_cursor]       = set.max("),
    ]),
    # The flat seen table: a growth that loses the first old slot, a shard
    # lock that two workers can hold (two winners), and a read without the lock that takes a
    # slot with only its hi word written as a match.
    "m17_growth_loses_a_slot": ("flat_two", [
        ("    move_index'[w] = 0\n", "    move_index'[w] = 1\n"),
    ]),
    "m18_two_winners": ("flat_two", [
        ("  require locks[fingerprint[target[w]]] == -1\n", ""),
    ]),
    "m19_half_written_match": ("flat_two", [
        ("const unlocked_read = False", "const unlocked_read = True"),
        ("-> Bool { c == key }", "-> Bool { c == key || (c.0 == key.0 && c.1 == -1) }"),
    ]),
    "m20_move_keeps_decoded_values": ("midlevel_four", [
        ("    kept'            = {}\n    encoded'         = encoded }", "    kept'            = kept\n    encoded'         = encoded }"),
    ]),
    "m21_move_drops_needed_bytes": ("midlevel_four", [
        ("    encoded'         = encoded }", "    encoded'         = encoded - list.to_set(next_frontier) }"),
    ]),
    "m22_move_suffix_starts_late": ("midlevel_four", [
        ("  let suffix = frontier[batch_end:list.length(frontier)]",
         "  let suffix = frontier[batch_end + 1:list.length(frontier)]"),
    ]),
    "m23_move_suffix_not_written": ("midlevel_four", [
        ("  next { current_file' = suffix", "  next { current_file' = []"),
    ]),
    "m24_move_prefix_written_twice": ("midlevel_four", [
        ("  next { current_file' = suffix",
         "  next { current_file' = frontier[:batch_end] + frontier[:batch_end] + suffix"),
    ]),
    # The dense capacity rule of the flat table: the shard grows one state too late (a table
    # that holds limit(cap) + 1 states); `load_rule` catches it.
    "m25_growth_one_state_late": ("flat_two", [
        ("if lens[b] >= limit(caps[b]) { 21 }", "if lens[b] > limit(caps[b]) { 21 }"),
    ]),
}


def main():
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    source = MODEL.read_text()
    for name, (scenario, edits) in MUTATIONS.items():
        text = source
        for old, new in edits:
            if text.count(old) != 1:
                raise SystemExit(f"{name}: text occurs {text.count(old)} times: {old!r}")
            text = text.replace(old, new)
        (out / f"{name}.tal").write_text(text)
        print(name, scenario)


if __name__ == "__main__":
    main()
