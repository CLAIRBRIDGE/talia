use super::*;
use crate::support;

#[test]
fn an_indexed_instance_gives_the_verdicts_of_two_plain_instances_on_z3() {
    let test = "an_indexed_instance_gives_the_verdicts_of_two_plain_instances_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_forms(&["--engine", "symbolic", "--length", "3"], "BoundedHolds");
}
