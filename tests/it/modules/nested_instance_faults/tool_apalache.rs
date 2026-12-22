use super::*;
use crate::support;

#[test]
fn a_failing_indexed_assert_names_its_index_on_apalache() {
    let test = "a_failing_indexed_assert_names_its_index_on_apalache";
    if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
        return;
    }
    let differences = case_differences(&APALACHE, &["c10", "c10_named_step"]);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
