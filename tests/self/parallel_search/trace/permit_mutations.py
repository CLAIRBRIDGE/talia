#!/usr/bin/env python3
"""Repair 2b, worker side. Writes one changed copy of search.tal per bug of the stop-and-resume
path, with the scenario and the property that must show it. Usage: permit_mutations.py OUT_DIR.
Each copy gives a counterexample (or, for p14, a lasso) on its property in its scenario. The
base model (no mutation) holds all of them: see permit_checks.sh. OUT_DIR/manifest.tsv has
name, scenario, property. Each name is a case of the design (the number in brackets is its
counterexample in the list of counterexamples that the design must exclude, 1 to 8; "pr" is the
protocol text, 3 to 5)."""
import pathlib
import sys

MODEL = pathlib.Path("tests/self/parallel_search/search.tal")
RESUME = "  next { pc'[w] = resume_pc[w]\n    parked'[w]  = False }"
BOUNDED = {"p02_resume_repeats_a_transition", "p03_resume_replays_the_parent"}
MUTATIONS = {
    # pr 4: the saved successor position is wrong.
    "p01_resume_skips_a_transition": ("permit_two", "counts_and_verdict_equal_ram", [
        (RESUME, "  next { pc'[w] = resume_pc[w]\n    edge'[w]    = edge[w] + 1\n    parked'[w]  = False }")]),
    "p02_resume_repeats_a_transition": ("permit_two", "no_transition_repeated", [
        (RESUME, "  next { pc'[w] = resume_pc[w]\n    edge'[w]    = if edge[w] > 0 { edge[w] - 1 } else { 0 }\n    parked'[w]  = False }")]),
    # [4]: replaying an entire partly processed parent repeats its effects.
    "p03_resume_replays_the_parent": ("permit_two", "no_transition_repeated", [
        (RESUME, "  next { pc'[w] = resume_pc[w]\n    edge'[w]    = 0\n    parked'[w]  = False }")]),
    "p04_resume_at_the_fetch": ("permit_two", "counts_and_verdict_equal_ram", [
        (RESUME, "  next { pc'[w] = 0\n    parked'[w]  = False }")]),
    "p05_resume_at_the_next_parent": ("permit_two", "each_position_once", [
        (RESUME, "  next { pc'[w] = if resume_pc[w] == 25 { 14 } else { 0 }\n    parked'[w]  = False }")]),
    # pr 3: a permit taken and not given back; and one that a refusal takes.
    "p06_permit_not_released": ("permit_two", "permits_match_in_flight", [
        ("    held'         = held - permit_back()\n    pc'[w]        = entry_pc() }",
         "    pc'[w]        = entry_pc() }")]),
    "p07_refused_worker_keeps_a_permit": ("permit_two", "permits_match_in_flight", [
        ("    next { join_request' = True\n      parked'[w]    = True\n      resume_pc'[w] = 25",
         "    next { join_request' = True\n      held' = held + 1\n      parked'[w]    = True\n      resume_pc'[w] = 25")]),
    "p08_end_of_position_keeps_a_permit": ("permit_two", "permits_match_in_flight", [
        ("      held' = held - permit_back()\n      visits'", "      visits'")]),
    # [8]: a grant spends the reserve that the move needs.
    "p09_grant_ignores_the_reserve": ("permit_two", "reserve_never_overspent", [
        ("  when reserve_left > 0 && !join_request {\n    next { reserve_left'",
         "  when !join_request {\n    next { reserve_left'")]),
    # [1]: two workers read the same reserve and both take it (a grant that is not one atomic step).
    "p10_grant_is_not_atomic": ("permit_two", "reserve_never_overspent", [
        ("state pc[workers]: 0..27\n", "state pc[workers]: 0..27\nstate snap[workers]: Int\n"),
        ("  held            = 0\n", "  held            = 0\n  snap            |-> 0\n"),
        ("  when reserve_left > 0 && !join_request {\n    next { reserve_left' = reserve_left - 1\n      held' = held + 1\n      pc'[w] = 1 }\n  } else {",
         "  when reserve_left > 0 && !join_request {\n    next { snap'[w] = reserve_left\n      pc'[w] = 26 }\n  } else {"),
        ("# A worker at the fetch stops when the join is requested.",
         "action worker_grant_second_step(w) {\n  require phase == 1 && pc[w] == 26\n  next { reserve_left' = reserve_left - 1\n    held' = held + 1\n    pc'[w] = 1 }\n}\n"
         "# A worker at the fetch stops when the join is requested."),
        ("    worker_permit(w)\n    worker_permit_stop_fetch(w)", "    worker_permit(w)\n    worker_grant_second_step(w)\n    worker_permit_stop_fetch(w)")]),
    # [2]: a ticket is issued, then the worker is refused and drops the transition.
    "p11_refusal_after_the_ticket": ("permit_two", "counts_and_verdict_equal_ram", [
        ("action worker_checks_successor(w) {\n  require phase == 1 && pc[w] == 10\n  next { checked'[target[w]] = True\n    pc'[w] = 11 }",
         "action worker_checks_successor(w) {\n  require phase == 1 && pc[w] == 10\n  when join_request {\n    next { held' = held - 1\n      parked'[w] = True\n      resume_pc'[w] = 25\n      pc'[w] = 14 }\n  } else {\n    next { checked'[target[w]] = True\n      pc'[w] = 11 }\n  }")]),
    # [3]: a worker parks with the shard lock held.
    "p12_park_with_the_lock_held": ("permit_flat_two", "no_lock_when_parked", [
        ("  next { locks'[fingerprint[target[w]]] = w\n    pc'[w] = 3 }",
         "  next { locks'[fingerprint[target[w]]] = w\n    parked'[w] = join_request\n    resume_pc'[w] = 25\n    pc'[w] = if join_request { 14 } else { 3 } }")]),
    # [5]: a fetched block goes back with a hole.
    "p13_fetched_block_is_dropped": ("permit_block", "each_position_once", [
        ("  next { parked'[w] = True\n    resume_pc'[w]   = 0\n    pc'[w]          = 14 }",
         "  next { parked'[w] = True\n    resume_pc'[w]   = 0\n    block_left'[w]  = 0\n    pc'[w]          = 14 }")]),
    # [6]: the join does not publish the rows of the reserved IDs before the level file moves on.
    "p14_join_does_not_publish": ("permit_two", "rows_before_next_chunk", [
        ("  next { published' = {s in nodes | claim[s] >= 0}\n    segment'        = segment + in_id_order(list.to_set(next_frontier) - list.to_set(segment))\n    chunk_first_id' = next_id\n    reserve_left'   = permit_reserve",
         "  next { segment'        = segment + in_id_order(list.to_set(next_frontier) - list.to_set(segment))\n    chunk_first_id' = next_id\n    reserve_left'   = permit_reserve")]),
    # [8], progress: the move does not give the reserve back, so nothing can run again.
    "p15_join_does_not_return_the_reserve": ("permit_two", "every_worker_ends", [
        ("    chunk_first_id' = next_id\n    reserve_left'   = permit_reserve\n    join_request'   = False\n    joins'",
         "    chunk_first_id' = next_id\n    join_request'   = False\n    joins'")]),
    # pr 5: the join runs while a worker is still inside a transition.
    "p16_join_before_all_workers_stop": ("permit_three", "join_only_when_quiescent", [
        ("  require phase == 1 && disk_ready && !ordered && permits_on() && join_request\n  require all w in workers { pc[w] == 15 }\n  require any w in workers { parked[w] }",
         "  require phase == 1 && disk_ready && !ordered && permits_on() && join_request\n  require any w in workers { parked[w] && pc[w] == 15 }")]),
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
        # p02 and p03 loop and make the counters grow: they allow at most 2 early joins (`joins`
        # stops at 2). The others run on the unchanged bound of the base model.
        if name in BOUNDED:
            bound = "action early_join {\n"
            assert text.count(bound) == 1
            text = text.replace(bound, bound + "  require joins < 2\n")
        (out / f"{name}.tal").write_text(text)
        rows.append(f"{name}\t{scenario}\t{prop}")
    (out / "manifest.tsv").write_text("\n".join(rows) + "\n")

if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]))
