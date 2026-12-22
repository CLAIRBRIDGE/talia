use super::*;
use crate::support;

#[test]
fn a_temporal_property_that_reads_a_property_by_name_fails_on_tlc() {
    let test = "a_temporal_property_that_reads_a_property_by_name_fails_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_models(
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
