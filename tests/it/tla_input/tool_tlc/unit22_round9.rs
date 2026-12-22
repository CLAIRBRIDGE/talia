use super::closure::{accepts, refuses};
use super::*;

fn measure_place(stem: &str, source: &str) -> String {
    if source == "Comment" {
        format!("{stem}{source}.tla:5:22:")
    } else {
        format!("{stem}{source}.types:1:14:")
    }
}

#[test]
fn unused_parameter_free_measures_are_refused() {
    for source in ["Comment", "File"] {
        refuses(
            &format!("Round9UnusedFixed{source}"),
            &[
                &measure_place("Round9UnusedFixed", source),
                "the measure 3 of F reads no parameter of F, so it has the same value at each self-call",
            ],
        );
    }
}

#[test]
fn unused_unchanged_measures_are_refused() {
    for source in ["Comment", "File"] {
        refuses(
            &format!("Round9UnusedUnchanged{source}"),
            &[
                &measure_place("Round9UnusedUnchanged", source),
                "the measure n of F reads only n, and each self-call passes n on unchanged",
            ],
        );
    }
}

#[test]
fn unused_comment_operator_parameter_is_left_out() {
    let spec = "Round9UnusedOpMeasureComment";
    accepts(spec, "invariant inv");
    if tlc_available(spec) {
        assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
    }
}

#[test]
fn unused_higher_order_nonrecursive_measure_is_refused() {
    refuses(
        "Round9UnusedNonRecursive",
        &[
            "Round9UnusedNonRecursive.types:1:14:",
            "a decreases measure on the non-recursive operator F",
        ],
    );
}

#[test]
fn unused_dead_operator_arms_do_not_hide_bad_measures() {
    for source in ["Comment", "File"] {
        refuses(
            &format!("Round9UnusedDeadBool{source}"),
            &[
                &measure_place("Round9UnusedDeadBool", source),
                "the decreases measure of F must be an integer",
            ],
        );
    }
}
