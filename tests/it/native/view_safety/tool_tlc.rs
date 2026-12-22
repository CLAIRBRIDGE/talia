use crate::support;
use serde_json::Value;
use std::process::Command;

mod parity;

#[test]
fn tlc_liveness_under_a_proved_safe_view_is_conditional() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "tlc_liveness_under_a_proved_safe_view_is_conditional",
    ) {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/view-safety/hidden_seed.tal",
            "--engine",
            "tlc",
            "--json",
            "--memory-limit",
            "4000",
        ])
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(!output.status.success(), "{report}");
    let job = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("{property}: {report}"))
            .clone()
    };
    let safety = job("in_range");
    assert_eq!(safety["actual"], "Holds", "{safety}");
    assert_eq!(safety["matched"], true, "{safety}");
    assert_eq!(safety["view"]["state"], "proved_safe", "{safety}");
    assert!(safety["view"].get("conditional").is_none(), "{safety}");
    let liveness = job("returns");
    assert_eq!(liveness["actual"], "Holds", "{liveness}");
    assert_eq!(liveness["matched"], false, "{liveness}");
    assert_eq!(
        liveness["view"]["conditional"], "conditional: TLC liveness under view shown",
        "{liveness}"
    );
}

#[test]
fn tlc_lasso_under_a_view_gets_no_diagnosis_from_its_printed_states() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "tlc_lasso_under_a_view_gets_no_diagnosis_from_its_printed_states",
    ) {
        return;
    }
    for (file, property) in [
        ("tests/self/view/tlc_edge_drop_swapped.tal", "takes_back_a"),
        ("tests/self/view/tlc_atom_place.tal", "visits_three_forever"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                file,
                "--engine",
                "tlc",
                "--json",
                "--memory-limit",
                "4000",
            ])
            .args(["--unverified-view", "--workers", "1"])
            .arg("--property")
            .arg(property)
            .output()
            .unwrap();
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        let jobs = report["jobs"].as_array().unwrap();
        let job = |spec: &str| {
            jobs.iter()
                .find(|job| job["spec"] == spec && job["property"] == property)
                .unwrap_or_else(|| panic!("{file} {spec}: {report}"))
        };
        let with_view = job(if file.contains("atom") {
            "with_cap"
        } else {
            "with_view"
        });
        assert_eq!(with_view["actual"], "Counterexample", "{with_view}");
        assert!(
            with_view["diagnosis"]["kind"]
                .as_str()
                .is_some_and(|kind| kind.starts_with("view_loop:")),
            "{with_view}"
        );
        assert!(
            with_view["diagnosis"].get("loop_actions").is_none(),
            "{with_view}"
        );
        let without = job("without_view");
        assert!(
            !without["diagnosis"]["kind"]
                .as_str()
                .unwrap_or("")
                .starts_with("view_loop:"),
            "{without}"
        );
    }
}
