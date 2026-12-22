use super::*;
use crate::support;

#[test]
fn an_assert_under_maps_is_a_job_on_tlc() {
    let test = "an_assert_under_maps_is_a_job_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let differences = differences(&TLC);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn refines_and_the_assert_read_the_same_calls_on_tlc() {
    let test = "refines_and_the_assert_read_the_same_calls_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let differences = refines_and_the_assert_differences(&TLC);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn every_mix_of_three_levels_on_tlc() {
    let test = "every_mix_of_three_levels_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let differences = super::generated::generated_differences(&TLC, super::generated::every_shape);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
