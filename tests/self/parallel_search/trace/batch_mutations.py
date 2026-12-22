#!/usr/bin/env python3
"""Write one changed arrival-publication model per bug, with its showing scenario."""
import pathlib
import sys

MODEL = pathlib.Path("tests/self/parallel_search/batch_publication.tal")
SCENARIO = """scenario four { worker_count = 4
  chunk_records = 2
  batch_sources = 1
  may_stop      = True
  mutation      = 0 }"""
MUTATIONS = {
    name: ("four", [(SCENARIO, SCENARIO.replace("mutation      = 0", f"mutation      = {mutation}"))])
    for name, mutation in [
        ("p1_dropped_batch", 1),
        ("p2_lost_fair_flags", 2),
        ("p3_early_level", 3),
        ("p4_completed_stop", 4),
        ("p5_lost_witness", 5),
        ("p2_dropped_later_shared_edge", 6),
        ("p2_overwritten_first_parent", 7),
    ]
}

# Disk mutations use a chunk cut inside a source batch; tail rollback uses eight.
for name, mutation in [
    ("a_disk_drop", 8),
    ("a_disk_duplicate", 9),
    ("a_disk_reverse", 10),
    ("b_disk_chunk_batch", 11),
    ("c_disk_missing_append", 12),
    ("c_disk_duplicate_append", 13),
    ("c_disk_reverse_append", 14),
    ("c_disk_preappend", 15),
    ("d_disk_sealed_stop", 16),
    ("d_disk_holds_stop", 17),
    ("d_disk_late_append", 18),
    ("e_disk_kept_unfinished", 19),
    ("e_disk_lost_current", 20),
    ("f_disk_renumbered", 21),
    ("f_disk_lost_flags", 22),
    ("g_disk_read_eof", 23),
    ("g_disk_write_ignored", 24),
    ("e_disk_tail_kept_unfinished", 25),
    ("e_disk_tail_lost_current", 26),
    ("h_disk_key_instead_of_encoded", 27),
    ("i_disk_assertion_missing", 28),
    ("j_disk_chunk_only_rollback", 29),
    ("k_disk_tail_skipped", 30),
    ("k_disk_tail_chunk_size", 31),
    ("l_disk_chunk_seal", 32),
    ("m_disk_wrong_source", 33),
    ("n_disk_early_promotion", 34),
    ("n_disk_borrowed_retirement", 35),
    ("d_disk_interrupt_holds", 36),
]:
    scenario = (
        "eight" if mutation in (25, 26, 30) else
        "four" if mutation in (29, 31, 32, 34) else "cross"
    )
    original = {
        "eight": "scenario eight { worker_count = 8\n  chunk_records = 1\n"
                 "  batch_sources = 2\n  may_stop      = True\n  mutation      = 0 }",
        "four": SCENARIO,
        "cross": "scenario cross { worker_count = 4\n  chunk_records = 2\n"
                 "  batch_sources = 3\n  may_stop      = True\n  mutation      = 0 }",
    }[scenario]
    MUTATIONS[name] = (scenario, [(original, original.replace("mutation      = 0", f"mutation      = {mutation}"))])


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
