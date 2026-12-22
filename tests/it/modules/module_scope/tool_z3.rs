use super::*;
use crate::support;

#[test]
fn twins_that_declare_or_load_the_names_give_their_own_results_on_z3() {
    let test = "twins_that_declare_or_load_the_names_give_their_own_results_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_twins(&["--engine", "symbolic", "--length", "2"], "BoundedHolds");
}

#[test]
fn a_bare_built_in_call_under_an_instance_target_reads_the_built_in_on_z3() {
    let test = "a_bare_built_in_call_under_an_instance_target_reads_the_built_in_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let arguments = ["--engine", "symbolic", "--length", "3"];
    target_names::assert_target_names(&arguments, "BoundedHolds", false);
    target_names::assert_audit_models(&arguments, "BoundedHolds", false);
}
