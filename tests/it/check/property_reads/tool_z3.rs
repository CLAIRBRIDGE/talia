use super::*;
use crate::support;

#[test]
fn a_temporal_property_that_reads_a_property_by_name_fails_on_z3() {
    let test = "a_temporal_property_that_reads_a_property_by_name_fails_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_models(&["--engine", "symbolic", "--length", "3"], "BoundedHolds");
}
