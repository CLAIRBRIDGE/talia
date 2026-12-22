use super::*;
use crate::support;

#[test]
fn z3_expected_counterexample_beyond_the_length_fails() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "z3_expected_counterexample_beyond_the_length_fails",
    ) {
        return;
    }
    three_steps("symbolic");
}
