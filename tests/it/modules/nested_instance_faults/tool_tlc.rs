use super::*;
use crate::support;

#[test]
fn nested_instance_shapes_give_their_verdicts_on_tlc() {
    let test = "nested_instance_shapes_give_their_verdicts_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let differences = differences(&TLC);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
