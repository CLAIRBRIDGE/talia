"""Write independent faulty copies of confirm_commit.tal and list their check rows."""

import argparse
import re
from pathlib import Path

EXACT = "refine_exact"
FLAT = "refine_flat"
BOTH = (EXACT, FLAT)

# Each mutation names the action it changes, its detection check(s), and the
# replay endpoint. The first nine preserve the original fault injections.
CASES = [
    ("01-omit-queue", (EXACT,), ("r_charge",), "r_publish_entry",
     "(if queues[1] { 1 } else { 0 })", "0"),
    ("02-omit-writer", (EXACT,), ("r_charge",), "r_publish_entry",
     "(if batch_live { 1 } else { 0 }) + 1", "(if batch_live { 1 } else { 0 }) + 0"),
    ("03-credit-overflow", ("refine_overflow",), ("r_overflow_refuses",), "r_preflight",
     "let over    = roverflow", "let over    = False"),
    ("04-convert-before-list", BOTH, ("r_list_before_conversion",), "r_build",
     "retained_live' = True", "retained_live' = True\n    converted' = True"),
    ("05-resume-lookup", BOTH, ("r_terminal", "r_terminal_step"), "r_resume_lookup",
     None, None),
    ("06-release-live-reserve", BOTH, ("r_lifetime",), "r_allocate_first",
     "trial_live' = True", "trial_live' = True\n    reserve_live' = False"),
    ("07-offset-before-bytes", (EXACT,), ("r_visible",), "r_row",
     "row_bytes'[current] = True", "offset_visible'[current] = True"),
    ("08-key-failure-hide", (EXACT,), ("r_hidden_key_failure",), "r_key_fail",
     "offset_visible'[current] = False", "offset_visible'[current] = (current == 1 && prefix == 1)"),
    ("09-stop-complete", BOTH, ("r_terminal",), "r_stop",
     "outcome'    = Stopped", "outcome'    = if prefix == 1 { Complete } else { Stopped }"),
    ("10-flat-unbounded-sort", (FLAT,), ("r_flat_sort_bounded",), "r_sort_flat",
     "sort_size'  = 1", "sort_size'  = if set.size(pinned) > 1 { 2 } else { 1 }"),
    ("11-list-omits-late-pin", BOTH, ("r_listing_covers_pins",), "r_list",
     "listed_pins' = pinned", "listed_pins' = pinned - staged"),
    ("12-failed-offset-visible", (EXACT,), ("r_offset_failure_hides",), "r_offset_fail",
     "rstage'     = RTerminal", "rstage'     = RTerminal\n    offset_visible'[current] = True"),
    ("13-writer-failure-accepted", BOTH, ("r_writer_failure_not_accepted",), "r_writer_fail",
     "rstage'     = RTerminal", "rstage'     = RTerminal\n    level_visible'[current] = True"),
    ("14-full-error-complete", BOTH, ("r_full_error_no_sweep",), "r_eval_error",
     "outcome'    = Error", "outcome'    = if prefix == 2 { Complete } else { Error }"),
    ("15-no-collision-owner", ("refine_exact_ids",), ("r_collision_owners",), "r_allocate_second",
     "exact_handles' = rmode", "exact_handles' = False"),
    ("16-forget-saved-batch", BOTH, ("r_finalizes_saved_batch",), "level_end",
     "rstage == RCommitted { list.to_set(batch) }", "rstage == RCommitted { {} }"),
    ("17-cleanup-keeps-reserve", BOTH, ("r_cleanup_releases_reservation",), "r_cleanup",
     "reserve_live'    = False", "reserve_live'    = reserve_live"),
    ("18-flat-drop-sort-leaf", (FLAT,), ("r_flat_sorted_output",), "r_flat_emit",
     "flat_written' = flat_written + [leaf]", "flat_written' = flat_written"),
    ("19-ignore-finite-limit", ("refine_refusal", "refine_flat_refusal"), ("r_budget_refuses",), "r_preflight",
     "let refused = over || base_charge + phase_charge + extra > rlimit", "let refused = over"),
]

RESUME_LOOKUP = """\
action r_resume_lookup {
  require failure == ReplaceFailure && rstage == RTerminal && !resumed
  let hit = selected_late in recent && selected_late notin waits
  let dup = selected_late in waits
  let guess = !hit && !dup && filter_maybe(selected_late)
  next { resumed' = True
    recent' = if !hit && !dup { recent union {selected_late} } else { recent }
    waits' = if guess { waits union {selected_late} } else { waits } }
}
"""


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one match for {old!r}")
    return text.replace(old, new)


def change(text, case, action, old, new):
    if case == "05-resume-lookup":
        text = replace_once(text, "action r_replace_second {", RESUME_LOOKUP + "action r_replace_second {")
        return replace_once(text, "    r_replace_fail\n", "    r_replace_fail\n    r_resume_lookup\n")
    match = re.search(rf"^action {action} \{{\n.*?^\}}", text, re.MULTILINE | re.DOTALL)
    if match is None:
        raise ValueError(f"no action {action}")
    start, end = match.span()
    return text[:start] + replace_once(match[0], old, new) + text[end:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, help="write mutant copies here")
    args = parser.parse_args()
    source = Path(__file__).with_name("confirm_commit.tal").read_text()
    if args.directory is not None:
        args.directory.mkdir(parents=True, exist_ok=True)
    for case, scenarios, properties, action, old, new in CASES:
        if args.directory is not None:
            with (args.directory / f"{case}.tal").open("x") as output:
                output.write(change(source, case, action, old, new))
        endpoint = "r_build" if case == "18-flat-drop-sort-leaf" else action
        for scenario in scenarios:
            for prop in properties:
                print(case, scenario, prop, endpoint, sep="\t")


if __name__ == "__main__":
    main()
