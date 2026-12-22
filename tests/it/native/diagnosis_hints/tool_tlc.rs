use super::step_guard::{GUARDED_A, GUARDED_IDLE, diagnosis_lines};

#[test]
fn a_fair_action_that_the_step_cannot_take_is_named_on_tlc_and_z3() {
    let test = "a_fair_action_that_the_step_cannot_take_is_named_on_tlc_and_z3";
    let path = "tests/fixtures/liveness/step_guard/guarded.tal";
    if !crate::support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        let (lines, text) = diagnosis_lines(path, &["--engine", "tlc"]);
        assert_eq!(lines, [GUARDED_IDLE, GUARDED_A], "tlc: {text}");
    }
    if !crate::support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        let (lines, text) = diagnosis_lines(path, &["--engine", "symbolic"]);
        assert_eq!(lines, [GUARDED_IDLE, GUARDED_A], "symbolic: {text}");
    }
}
