use serde_json::Value;
use std::process::Command;

#[test]
fn initial_work_is_bounded_even_without_new_states() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/self/stops/init_lifecycle.tal",
            "--engine",
            "native",
            "--json",
            "--workers",
            "1",
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{} {}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(report["stopped"].is_null(), "{report}");
    for (scenario, property, expected) in [
        ("regular", "bounded_response", "Holds"),
        ("regular", "no_late_publication", "Holds"),
        ("regular", "duplicate_only", "Witness"),
        ("regular", "zero_output", "Witness"),
        ("regular", "setup_stop", "Witness"),
        ("regular", "encode_stop", "Witness"),
        ("regular", "refinement_stop", "Witness"),
        ("regular", "finished", "Witness"),
        ("after_init", "bounded_response", "Counterexample"),
        ("unique_only", "bounded_response", "Counterexample"),
    ] {
        let mut matches = report["jobs"].as_array().unwrap().iter().filter(|job| {
            job["scenario"] == scenario
                && job["property"] == property
                && job["reason"] != "not selected"
        });
        let job = matches
            .next()
            .unwrap_or_else(|| panic!("{scenario}/{property}: {report}"));
        assert!(matches.next().is_none());
        assert_eq!(job["actual"], expected, "{job}");
        assert!(
            job["error"].is_null() && job["incomplete"].is_null(),
            "{job}"
        );
        if expected == "Counterexample" {
            let steps = job["trace"]["steps"].as_array().unwrap();
            let counter = if scenario == "after_init" {
                "rejected"
            } else {
                "duplicates"
            };
            assert!(
                steps.last().unwrap()["changes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|change| change["path"] == counter && change["after"] == 3),
                "{job}"
            );
            assert_eq!(
                steps
                    .iter()
                    .rev()
                    .take(3)
                    .filter(|step| step["action"]["name"] == "attempt")
                    .count(),
                3,
                "{job}"
            );
        }
    }
}
