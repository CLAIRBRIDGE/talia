use super::*;
use crate::support;

#[test]
fn an_assert_under_maps_is_a_job_on_apalache() {
    let test = "an_assert_under_maps_is_a_job_on_apalache";
    if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
        return;
    }
    let differences = differences(&APALACHE);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn a_sample_of_the_three_level_mixes_on_apalache() {
    let test = "a_sample_of_the_three_level_mixes_on_apalache";
    if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
        return;
    }
    let differences = super::generated::generated_differences(
        &super::generated::APALACHE_SHORT,
        super::generated::apalache_sample,
    );
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
