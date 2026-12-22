use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/seen_files/sorted_stop.tal";
const INVARIANTS: [&str; 4] = [
    "states_are_the_oracles",
    "transitions_are_the_oracles",
    "sites_are_the_oracles",
    "no_state_beyond_the_stop",
];
const SCENARIOS: [&str; 4] = ["mid_level", "first_key", "odd_key", "later_second"];
const MUTANTS: [(u32, &str, &str); 5] = [
    (1, "no_guard", "no_state_beyond_the_stop"),
    (2, "guard_at_the_stop_key", "states_are_the_oracles"),
    (3, "guard_one_key_late", "no_state_beyond_the_stop"),
    (4, "counts_of_the_workers", "transitions_are_the_oracles"),
    (
        5,
        "transitions_before_the_key",
        "transitions_are_the_oracles",
    ),
];

fn report() -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(MODEL)
        .args(["--engine", "native", "--workers", "1", "--json"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{MODEL}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    for job in report["jobs"].as_array().unwrap() {
        assert!(job["error"].is_null(), "{job}");
    }
    report
}

fn jobs<'a>(report: &'a Value, spec: &str) -> Vec<&'a Value> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["spec"] == spec && job["reason"] != "not selected")
        .collect()
}

#[test]
fn sorted_stop_self_model() {
    let report = report();
    for scenario in SCENARIOS {
        for property in INVARIANTS {
            let found: Vec<&Value> = jobs(&report, "safety")
                .into_iter()
                .filter(|job| job["property"] == property && job["scenario"] == scenario)
                .collect();
            assert_eq!(found.len(), 1, "{scenario}/{property}: {report}");
            assert_eq!(found[0]["actual"], "Holds", "{}", found[0]);
        }
    }
    for property in ["the_workers_ran_ahead", "a_stop_is_finished"] {
        let found: Vec<&Value> = jobs(&report, "witnesses")
            .into_iter()
            .filter(|job| job["property"] == property)
            .collect();
        assert_eq!(found.len(), 1, "{property}: {report}");
        assert_eq!(found[0]["actual"], "Witness", "{property}");
    }
}

#[test]
fn sorted_stop_self_model_mutants_fail_their_invariant() {
    let report = report();
    for (number, spec, property) in MUTANTS {
        let found: Vec<&Value> = jobs(&report, spec)
            .into_iter()
            .filter(|job| job["property"] == property)
            .collect();
        assert_eq!(found.len(), 1, "{spec}/{property}: {report}");
        assert_eq!(found[0]["scenario"], format!("m{number}"), "{spec}");
        assert_eq!(
            found[0]["actual"], "Counterexample",
            "mutant {number} ({spec}) must break {property}: {}",
            found[0]
        );
    }
}
