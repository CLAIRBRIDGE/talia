use super::*;
use crate::support;

fn tlc(test: &str) -> bool {
    support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

const TLC: &[&str] = &["--engine", "tlc", "--workers", "1"];

#[test]
fn a_reached_unreachable_is_a_located_error_on_tlc() {
    if tlc("a_reached_unreachable_is_a_located_error_on_tlc") {
        return;
    }
    let wrong = reached_wrong(TLC, &["reached_arg_unread"]);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_unreached_unreachable_changes_no_verdict_on_tlc() {
    if tlc("an_unreached_unreachable_changes_no_verdict_on_tlc") {
        return;
    }
    let wrong = unreached_wrong(TLC, "Holds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let report = report("unreached_requires", TLC);
    assert_eq!(job(&report, "requiresok")["actual"], "Holds", "{report}");
}

#[test]
fn an_unread_argument_warns_on_tlc_and_stops_under_strict_tla() {
    if tlc("an_unread_argument_warns_on_tlc_and_stops_under_strict_tla") {
        return;
    }
    let file = "reached_arg_unread";
    let default = report(file, TLC);
    assert_eq!(
        job(&default, "<structural>")["actual"],
        "Holds",
        "{default}"
    );
    let warned = default["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|warning| warning["kind"] == "unread_argument");
    assert!(warned, "{default}");
    let strict = report(file, &["--engine", "tlc", "--workers", "1", "--strict-tla"]);
    assert!(stops(&strict, file), "{strict}");
}
