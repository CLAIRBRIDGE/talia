use super::*;
use crate::support;

#[test]
fn an_assert_under_maps_is_a_job_on_z3() {
    let test = "an_assert_under_maps_is_a_job_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let differences = differences(&Z3);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn refines_and_the_assert_read_the_same_calls_on_z3() {
    let test = "refines_and_the_assert_read_the_same_calls_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let differences = refines_and_the_assert_differences(&Z3);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn every_mix_of_three_levels_on_z3() {
    let test = "every_mix_of_three_levels_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let differences = super::generated::generated_differences(&Z3, super::generated::every_shape);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
