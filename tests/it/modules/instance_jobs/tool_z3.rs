use super::*;
use crate::support;

const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "4"];

#[test]
fn indexed_jobs_equal_hand_models_on_z3() {
    let test = "indexed_jobs_equal_hand_models_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_indexed_equals_hand(&Z3, "BoundedHolds");
}

#[test]
fn a_plain_step_invariant_has_the_frame_on_z3() {
    let test = "a_plain_step_invariant_has_the_frame_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_plain_frame(&Z3);
}

#[test]
fn each_form_of_the_frame_gives_one_verdict_on_z3() {
    let test = "each_form_of_the_frame_gives_one_verdict_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_forms(&Z3, "BoundedHolds");
}
