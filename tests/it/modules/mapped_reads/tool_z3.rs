use super::*;
use crate::support;

#[test]
fn an_entry_read_of_a_mapped_action_is_its_relation_on_z3() {
    let test = "an_entry_read_of_a_mapped_action_is_its_relation_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_entry_reads(&["--engine", "symbolic", "--length", "3"], "BoundedHolds");
}
