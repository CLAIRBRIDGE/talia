use super::*;
use crate::support;

fn tlc(test: &str) -> bool {
    support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

fn parity(file: &str) -> serde_json::Value {
    let report = agreement(file);
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{file}: {job}");
    }
    report
}

fn agreement(file: &str) -> serde_json::Value {
    let output = talia(&[
        "check",
        &format!("{MODELS}/{file}.tal"),
        "--engine",
        "parity",
        "--json",
        "--timeout",
        "120",
    ]);
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{file}: {error}: {}\n{}",
                String::from_utf8_lossy(&output.stdout),
                stderr(&output)
            )
        });
    assert_eq!(
        report["comparison"]["engines_disagree_count"], 0,
        "{file}: {report}"
    );
    assert_eq!(output.status.code(), Some(0), "{file}: {report}");
    report
}

#[test]
fn native_and_tlc_pick_the_same_name_by_first_appearance() {
    if tlc("native_and_tlc_pick_the_same_name_by_first_appearance") {
        return;
    }
    for file in [
        "root_identifier",
        "field_name",
        "standard_names",
        "field_order",
        "collections",
        "places",
        "scenario_strings",
        "classes",
        "messages",
        "fold",
        "inverse",
        "placement",
        "refinement",
        "generic_pick",
        "generic_fold",
        "generic_integers",
        "generic_higher_order",
        "non_ascii",
        "library_sum",
        "type_param",
        "type_param_int",
    ] {
        parity(file);
    }
}

#[test]
fn the_changed_pick_fixtures_agree_on_both_engines() {
    if tlc("the_changed_pick_fixtures_agree_on_both_engines") {
        return;
    }
    for file in ["../meaning/pick_unordered", "../contracts/pick_values"] {
        agreement(file);
    }
}
