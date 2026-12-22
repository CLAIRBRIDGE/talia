use super::*;
use crate::support;

#[test]
fn an_entry_read_of_a_mapped_action_is_its_relation_on_tlc() {
    let test = "an_entry_read_of_a_mapped_action_is_its_relation_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    assert_entry_reads(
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
