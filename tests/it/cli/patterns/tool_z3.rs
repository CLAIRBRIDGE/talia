use super::*;
use crate::support;

#[test]
fn z3_skips_elements_that_a_nested_constructor_does_not_match() {
    let test = "z3_skips_elements_that_a_nested_constructor_does_not_match";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let z3 = ["--engine", "symbolic", "--length", "2"];
    assert_binders(&z3, "BoundedHolds");
    assert_case_rejected(&z3);
}
