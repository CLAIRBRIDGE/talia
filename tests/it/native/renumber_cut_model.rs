use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/seen_files/renumber_cut.tal";
const INVARIANTS: [&str; 6] = [
    "states_are_the_oracles",
    "transitions_are_the_oracles",
    "sites_are_the_oracles",
    "kept_states_have_the_smallest_keys",
    "records_stop_at_the_first",
    "the_budget_is_the_stored_states",
];
const SCENARIOS: [&str; 6] = [
    "stop_check_l1",
    "stop_step_l1",
    "stop_check_l0",
    "limit6_l1",
    "limit3_l0",
    "limit5_l1",
];
const MUTANTS: [(u32, &str, &str); 7] = [
    (1, "counts_of_the_workers", "transitions_are_the_oracles"),
    (2, "cut_source_to_its_end", "transitions_are_the_oracles"),
    (3, "stop_drops_its_own_state", "states_are_the_oracles"),
    (4, "limit_by_arrival", "kept_states_have_the_smallest_keys"),
    (5, "records_after_the_stop", "records_stop_at_the_first"),
    (6, "budget_not_reset", "the_budget_is_the_stored_states"),
    (7, "refused_claim_counted", "transitions_are_the_oracles"),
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
fn renumber_cut_self_model() {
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
    let witnesses = jobs(&report, "witnesses");
    for property in ["the_workers_ran_ahead", "a_cut_run_is_joined"] {
        let found: Vec<&&Value> = witnesses
            .iter()
            .filter(|job| job["property"] == property)
            .collect();
        assert_eq!(found.len(), 2, "{property}: {report}");
        assert!(
            found.iter().all(|job| job["actual"] == "Witness"),
            "{property}"
        );
    }
}

#[test]
fn renumber_cut_self_model_mutants_fail_their_invariant() {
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
