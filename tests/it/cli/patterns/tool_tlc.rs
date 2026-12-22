use super::*;
use crate::support;

#[test]
fn tlc_skips_elements_that_a_nested_constructor_does_not_match() {
    let test = "tlc_skips_elements_that_a_nested_constructor_does_not_match";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let tlc = ["--engine", "tlc", "--workers", "2"];
    assert_binders(&tlc, "Holds");
    assert_results("comprehension_nested", &tlc, "Holds", &IMAGES);
    assert_deadlock(&tlc);
    assert_case_rejected(&tlc);
}
