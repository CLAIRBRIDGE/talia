use super::wrong_rows;
use crate::support;

#[test]
fn computed_repeated_keys_are_a_located_error_on_tlc() {
    let test = "computed_repeated_keys_are_a_located_error_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    let arguments = [
        "--engine",
        "tlc",
        "--workers",
        "2",
        "--memory-limit",
        "3072",
    ];
    let wrong = wrong_rows("tlc", &arguments, "Holds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
