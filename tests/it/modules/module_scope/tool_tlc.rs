use super::*;
use crate::support;

#[test]
fn twins_that_declare_or_load_the_names_give_their_own_results_on_tlc() {
    let test = "twins_that_declare_or_load_the_names_give_their_own_results_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_twins(
        &[
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "3000",
        ],
        "Holds",
    );
}

#[test]
fn a_bare_built_in_call_under_an_instance_target_reads_the_built_in_on_tlc() {
    let test = "a_bare_built_in_call_under_an_instance_target_reads_the_built_in_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let arguments = [
        "--engine",
        "tlc",
        "--workers",
        "2",
        "--memory-limit",
        "3000",
    ];
    target_names::assert_target_names(&arguments, "Holds", true);
    target_names::assert_audit_models(&arguments, "Holds", true);
}
