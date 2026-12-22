use super::*;
use crate::support;

const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "3000",
];

#[test]
fn indexed_jobs_equal_hand_models_on_tlc() {
    let test = "indexed_jobs_equal_hand_models_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_indexed_equals_hand(&TLC, "Holds");
}

#[test]
fn a_plain_step_invariant_has_the_frame_on_tlc() {
    let test = "a_plain_step_invariant_has_the_frame_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_plain_frame(&TLC);
}

#[test]
fn each_form_of_the_frame_gives_one_verdict_on_tlc() {
    let test = "each_form_of_the_frame_gives_one_verdict_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_forms(&TLC, "Holds");
}
