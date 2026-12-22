use super::*;
use crate::support;

#[test]
fn an_indexed_instance_gives_the_verdicts_of_two_plain_instances_on_tlc() {
    let test = "an_indexed_instance_gives_the_verdicts_of_two_plain_instances_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_forms(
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
