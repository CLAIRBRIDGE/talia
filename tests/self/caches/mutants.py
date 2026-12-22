#!/usr/bin/env python3
"""Seeds each defect of NOTES.md in a copy of a model, and checks it natively.

Run from this directory on a Linux machine. Each mutant holds the gate lock only
for its own check. Copies go to ./mutants/. Usage: mutants.py [id ...]
"""
import os, re, subprocess, sys

TALIA = os.environ.get("TALIA") or os.path.expanduser("~/talia-selfcheck/selfmodel/talia")
# A talia run of a self-model takes the self-model lock (fd 7), not the cargo lock.
LOCK = os.path.expanduser("~/talia-selfcheck/runs/.selfmodel.lock")

# (id, file, scenario, property that must fail, [(old text, new text), ...])
M = [
 ("a01_no_epoch_check", "arena.tal", "race_all_on", "no_stale_front_entry",
  [("let cleared = front_arena[t] != arena || front_epoch[t] != now", "let cleared = front_arena[t] != arena")]),
 ("a02_no_arena_check", "arena.tal", "scratch_all_on", "front_hit_is_canonical",
  [("let cleared = front_arena[t] != arena || front_epoch[t] != now", "let cleared = front_epoch[t] != now")]),
 ("a03_front_no_compare", "arena.tal", "race_all_on", "handles_stay_live",
  [("let hit = entry.0 != none && content[entry.0] == c", "let hit = entry.0 != none")]),
 ("a04_lease_released_twice", "arena.tal", "race_all_on", "lease_held_once",
  [("pool'      = pool + [lease[t]]", "pool'      = pool + [lease[t], lease[t]]")]),
 ("a05_lease_outlives_finish", "arena.tal", "race_all_on", "clear_requires_returned_leases",
  [("t)) {\n      LeaseDrop\n", "t)) {\n      Finish\n"),
   ("    pc'[t]   = Parked\n", "    pc'[t]   = LeaseDrop\n"),
   ("    pc'[t]     = Finish\n", "    pc'[t]     = Parked\n")]),
 ("a06_skip_frontier_root", "arena.tal", "race_all_on", "roots_stay_live",
  [("let roots = {root.0 for root in graph_roots union frontier_roots}", "let roots = {root.0 for root in graph_roots}")]),
 ("a07_skip_label_root", "arena.tal", "race_all_on", "roots_stay_live",
  [("let roots = {root.0 for root in graph_roots union frontier_roots}", "let roots = {root.0 for root in frontier_roots}")]),
 ("a08_skip_literal_root", "arena.tal", "reuse_all_on", "roots_stay_live",
  [("mark'    = {a in addresses |-> if a in literal_addresses { epoch + 1 } else { mark[a] }}\n", "")]),
 ("a09_mark_shallow", "arena.tal", "scratch_all_on", "children_stay_live",
  [("let reached = with_children(roots)", "let reached = roots")]),
 ("a10_no_guard_clear", "arena.tal", "reuse_all_on", "cached_guard_equals_computed",
  [("    guard_table' = {b in boxes |-> (none, none, none, False)}\n", "")]),
 ("a11_no_memo_clear", "arena.tal", "reuse_all_on", "cached_conjunct_equals_computed",
  [("    memo_passed' = {b in boxes |-> set.empty()}\n", "")]),
 ("a12_clear_skips_fallback", "arena.tal", "reuse_all_on", "cached_keys_stay_live",
  [("guard_table' = {b in boxes |-> (none, none, none, False)}", "guard_table' = {b in boxes |-> if b == fallback_box { guard_table[b] } else { (none, none, none, False) }}")]),
 ("a13_clear_skips_pool", "arena.tal", "reuse_all_on", "cached_guard_equals_computed",
  [("guard_table' = {b in boxes |-> (none, none, none, False)}", "guard_table' = {b in boxes |-> if b != fallback_box { guard_table[b] } else { (none, none, none, False) }}")]),
 ("a14_insert_without_lock", "arena.tal", "race_all_on", "one_canonical_entry",
  [("      shard_lock'[shard] = t\n", "")]),
 ("a15_guard_key_no_binding", "arena.tal", "race_all_on", "cached_guard_equals_computed",
  [("let hit = cached && entry.0 == item.4 && entry.1 == a && entry.2 == item.5", "let hit = cached && entry.0 == item.4 && entry.1 == a")]),
 ("a16_guard_key_no_site", "arena.tal", "reuse_all_on", "cached_guard_equals_computed",
  [("let hit = cached && entry.0 == item.4 && entry.1 == a && entry.2 == item.5", "let hit = cached && entry.1 == a && entry.2 == item.5")]),
 ("a17_memo_remembers_failure", "arena.tal", "reuse_all_on", "cached_conjunct_equals_computed",
  [("if memoized && !hit && computed {", "if memoized && !hit {")]),
 ("a18_switch_off_changes_answer", "arena.tal", "reuse_all_off", "answers_are_computed_answers",
  [("guard_answer'[t] = if hit { entry.3 } else { computed }", "guard_answer'[t] = if guard_cache_on { if hit { entry.3 } else { computed } } else { !computed }")]),
 ("k01_key_omits_permutations", "keys.tal", "classification_on", "classification_key_equals_computed",
  [("let table = if table_context == context { entries } else { {:} }", "let table = if table_context != none && spec_of[table_context] == spec_of[context] { entries } else { {:} }")]),
 ("k02_key_omits_context", "keys.tal", "classification_on", "classification_key_equals_computed",
  [("let table = if table_context == context { entries } else { {:} }", "let table = entries")]),
 ("k03_hit_keeps_no_canonical", "keys.tal", "classification_on", "classification_key_equals_computed",
  [("let canonical = if (stopped || found.1 == none) && found.2 == none && orbits {", "let canonical = if !present && (stopped || found.1 == none) && found.2 == none && orbits {")]),
 ("k04_cache_omits_action_stop", "keys.tal", "classification_on", "classification_key_equals_computed",
  [("let stopped = action_stopped || found.0", "let stopped = found.0")]),
 ("k05_constraints_read_symmetry_entries", "keys.tal", "classification_off", "cached_constraints_equal_computed",
  [("let readable = switch_on\n    && table_context", "let readable = table_context")]),
 ("k06_off_path_no_canonical", "keys.tal", "classification_off", "uncached_key_equals_computed",
  [("let wanted = context in with_orbits && (stopped || view == none)", "let wanted = False")]),
 ("k20_insert_without_context", "keys.tal", "classification_on", "table_entries_equal_computed",
  [("let kept = if table_context == p.0 { entries } else { {:} }", "let kept = entries"),
   ("table_context' = p.0", "table_context' = table_context")]),
 ("k21_off_insert_without_context", "keys.tal", "classification_off", "table_entries_equal_computed",
  [("let kept = if table_context == p.0 { entries } else { {:} }", "let kept = entries"),
   ("table_context' = p.0", "table_context' = table_context")]),
 ("k07_lease_key_no_captures", "keys.tal", "lease_on", "cached_call_equals_computed",
  [("let captures = if function == 1 { binder } else { none }", "let captures = none")]),
 ("k08_lease_drop_no_clear", "keys.tal", "lease_on", "cached_call_equals_computed",
  [("    lease_open'   = False\n    lease_values' = {:}\n", "    lease_open'   = False\n")]),
 ("k09_label_no_same_label", "keys.tal", "label_memo_only", "memo_id_equals_interned_id",
  [("let same_label = memo_id != none && memo_id < list.length(labels) && labels[memo_id] == label", "let same_label = memo_id != none")]),
 ("k10_structural_omits_var", "keys.tal", "check_skip_on", "failure_recorded_iff_out_of_range",
  [("let changed1 = !switch_on || before.1 != s.1", "let changed1 = !switch_on")]),
 ("k11_structural_unchecked_before", "keys.tal", "check_skip_on", "failure_recorded_iff_out_of_range",
  [("choose before in checked, s in all_states", "choose before in all_states, s in all_states")]),
 ("k12_memo_no_context", "keys.tal", "memo_on", "memo_hit_means_passed",
  [("let known = if memo_search == search_now { memo_keys } else { {} }", "let known = memo_keys")]),
 ("k13_memo_remembers_failure", "keys.tal", "memo_on", "memo_hit_means_passed",
  [("memo_keys'   = if computed { known union {v} } else { known }", "memo_keys'   = known union {v}")]),
 ("k14_derived_no_clear", "keys.tal", "derived_pair_on", "derived_hit_equals_computed",
  [("let values = if kept { slot_values[target] } else { {:} }", "let values = slot_values[target]")]),
 ("k16_relation_key_no_local", "keys.tal", "relation_on", "cached_relation_equals_computed",
  [("let key      = (sym, arg, local, if fun { after } else { none }, fun)", "let key      = (sym, arg, none, if fun { after } else { none }, fun)")]),
 ("k17_relation_key_no_successor", "keys.tal", "relation_on", "cached_relation_equals_computed",
  [("let key      = (sym, arg, local, if fun { after } else { none }, fun)", "let key      = (sym, arg, local, none, fun)")]),
 ("k18_relation_no_context", "keys.tal", "relation_on", "cached_relation_equals_computed",
  [("let table    = if rel_before == b { rel_table } else { {:} }", "let table    = rel_table")]),
 ("k19_relation_key_no_symbol", "keys.tal", "relation_on", "cached_relation_equals_computed",
  [("let key      = (sym, arg, local, if fun { after } else { none }, fun)", "let key      = (none, arg, local, if fun { after } else { none }, fun)")]),
 ("k15_write_key_no_old_map", "keys.tal", "write_on", "cached_write_equals_computed",
  [("let hit = switch_on && entry.0 == old && entry.1 == key && entry.2 == value", "let hit = switch_on && entry.1 == key && entry.2 == value")]),
]

wanted = set(sys.argv[1:])
os.makedirs("mutants", exist_ok=True)
for name, file, scenario, prop, edits in M:
    if wanted and name not in wanted:
        continue
    text = open(file).read()
    for old, new in edits:
        # The formatter aligns columns, so any run of spaces matches.
        pattern = re.sub(r" +", " +", re.escape(old).replace("\\ ", " "))
        found = re.findall(pattern, text)
        if len(found) != 1:
            print(f"{name}: EDIT DOES NOT APPLY ({len(found)} matches): {old[:50]!r}", flush=True)
            break
        text = re.sub(pattern, lambda _: new, text)
    else:
        path = f"mutants/{name}.tal"
        open(path, "w").write(text)
        # MUTANTS_LOCKED: the caller holds the gate lock for a short batch.
        gate = "" if os.environ.get("MUTANTS_LOCKED") else f"exec 7>{LOCK}; flock 7; "
        cmd = f"{gate}timeout 300 {TALIA} check {path} --engine native --workers 8 --scenario {scenario}"
        out = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
        lines = (out.stdout + out.stderr).splitlines()
        # "got Counterexample, and the search stopped": a result found before a stop
        # that does not meet its expect. One that meets it before a run-time error is
        # a matched line, so it is not in `failed`.
        failed = sorted({l.split()[1].rstrip(":") + "=" + l.split("got ")[-1].split()[0].rstrip(",") for l in lines if l.startswith("✗")})
        hit = f"{prop}=Counterexample" in failed
        print(f"{name} [{scenario}]: {'CAUGHT' if hit else 'NOT CAUGHT'} by {prop}; failed: {', '.join(failed) or 'none'}", flush=True)
        if not failed:
            print("\n".join(lines[-5:]), flush=True)
