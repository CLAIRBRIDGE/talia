#!/usr/bin/env python3
"""Write bounded edge-producer mutants and a tab-separated run manifest; never run checks."""
import pathlib
import re
import sys

MODEL = pathlib.Path("tests/self/parallel_search/edge_facts.tal")
# name, mutation selector, scenario, property, code location represented by the bug
MUTATIONS = [
    ("a_seen", 1, "one", "a_every_taken_edge", "worker_search.rs:400-427 winner-only publication"),
    ("a_reserved", 2, "two", "a_every_taken_edge", "worker_search.rs:388 losing reserved claim"),
    ("a_self", 3, "one", "a_every_taken_edge", "worker_search.rs:362 transition loop self-target filter"),
    ("a_twice", 4, "one", "a_every_taken_edge", "worker_store.rs:101 merge repeats a fact"),
    ("b_endpoints", 5, "one", "b_parallel_edges", "worker_search.rs:408 destination dedup reused for facts"),
    ("c_target_facts", 6, "one", "c_transition_metadata", "worker_search.rs:400 target winner reused as edge"),
    ("c_local_label", 7, "two", "c_transition_metadata", "worker_store.rs:102-115 missing edge-label remap"),
    ("d_early_seal", 8, "one", "d_seal_complete", "worker_ram.rs:113 chunk confused with level end"),
    ("d_unresolved", 9, "two", "d_seal_complete", "worker_store.rs:228 unresolved claim emitted as ID"),
    ("e_complete", 10, "two", "e_stop_never_holds", "worker_search.rs:243 incomplete finalization"),
    ("e_holds", 11, "two", "e_stop_never_holds", "search_setup.rs:371-387 stop bypassed"),
    ("f_assert_root", 12, "one", "f_only_initial_roots", "liveness/implicit.rs:94-102 absent-parent roots"),
    ("g_fact", 13, "two", "g_live_values", "value_gc.rs:12-27 unmarked pending labels/facts"),
    ("g_fairness", 14, "two", "g_live_values", "search_lifecycle.rs:183 empty fairness roots"),
    ("g_waiting", 15, "one", "g_live_values", "worker_levels.rs:37-46 kept waiting roots"),
    ("h_move", 16, "one", "h_move_preserves_facts", "worker_ram.rs:116-127 move drops facts"),
    ("i_reverse", 17, "one", "i_serial_order", "worker_store.rs:101 join reverses per-source facts"),
    ("i_parent", 18, "one", "i_serial_order", "worker_store.rs:61 first parent overwritten"),
    ("c_steps", 19, "one", "c_transition_metadata", "liveness/prepared.rs:335-357 misaligned step column"),
    ("i_schedule_loss", 2, "two", "i_schedule_edge_set", "worker_search.rs:388 losing reserved claim omitted"),
    ("a_worker_stutter", 20, "one", "a_stutters_only_at_finish", "liveness/edge_log.rs:338-347 worker synthesizes stutter"),
    ("a_taken_stutter", 21, "one", "a_stutters_only_at_finish", "liveness/edge_log.rs:400-406 stutter marked taken"),
    ("d_enabled_stopped", 22, "two", "d_stopped_targets", "liveness/system.rs:189-191 stopped edge omitted from ENABLED"),
    ("d_product_stopped", 23, "two", "d_stopped_targets", "liveness/edge_log.rs:395-398 stopped edge enters product"),
    ("d_drop_stopped", 24, "one", "d_stopped_targets", "worker_successor.rs:42-73 stopped edge discarded"),
    ("f_assert_edge", 26, "one", "f_only_initial_roots", "ordered_publish.rs:128-154 assertion failure published as edge"),
    ("i_source_reverse", 17, "two", "i_source_order", "worker_store.rs:101 per-source edge order reversed"),
]


def main():
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    source = MODEL.read_text()
    manifest = []
    for name, mutation, scenario, prop, location in MUTATIONS:
        pattern = rf"(scenario {scenario} \{{.*?mutation = )0( \}})"
        text, changed = re.subn(pattern, rf"\g<1>{mutation}\2", source, flags=re.S)
        if changed != 1:
            raise SystemExit(f"{name}: expected one scenario, got {changed}")
        # Select the named detector so an earlier, related failure does not hide it.
        text, changed = re.subn(r"spec edge_safety \{.*?\n\}",
                               f"spec edge_safety {{\n  check {prop}\n  run {scenario}\n}}", text, flags=re.S)
        if changed != 1:
            raise SystemExit(f"{name}: expected one property block, got {changed}")
        (out / f"{name}.tal").write_text(text)
        manifest.append(f"{name}\t{scenario}\t{prop}\t{location}\n")
    (out / "manifest.tsv").write_text("".join(manifest))
    print("".join(manifest), end="")


if __name__ == "__main__":
    main()
