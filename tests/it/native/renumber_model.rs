use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/seen_files/renumber.tal";
const INVARIANTS: [&str; 9] = [
    "published_are_discovery",
    "edges_have_final_numbers",
    "parent_is_first",
    "ids_dense",
    "entries_hold_final_ids",
    "ids_survive_the_move",
    "output_equals_discovery",
    "stopped_run_is_ranked",
    "parity_drops_the_level",
];
const WITNESSES: [(&str, &str, &[&str]); 4] = [
    (
        "witnesses",
        "design",
        &[
            "a_later_key_wins_the_claim",
            "arrival_differs_from_discovery",
            "level_1_arrives_swapped",
            "a_state_has_two_parents_in_a_level",
            "the_search_is_complete",
        ],
    ),
    ("witnesses_move", "design_move", &["the_move_at_a_boundary"]),
    (
        "witnesses_stop",
        "design_stop",
        &["a_partial_level_is_published"],
    ),
    (
        "witnesses_parity",
        "design_parity",
        &["the_deciding_level_is_dropped"],
    ),
];
const DESIGNS: [(&str, u64); 4] = [
    ("design", 4_685),
    ("design_move", 14_984),
    ("design_stop", 9_969),
    ("design_parity", 2_519),
];
const MUTANTS: [(u32, &str, &str); 11] = [
    (1, "keeps_arrival_id", "published_are_discovery"),
    (1, "keeps_arrival_id_output", "output_equals_discovery"),
    (2, "key_not_lowered", "parent_is_first"),
    (2, "key_not_lowered_numbers", "published_are_discovery"),
    (3, "edge_target_not_remapped", "edges_have_final_numbers"),
    (4, "parity_dropped_too_late", "parity_drops_the_level"),
    (5, "entries_not_reassigned", "entries_hold_final_ids"),
    (6, "frontier_not_remapped", "published_are_discovery"),
    (7, "move_inside_a_level", "ids_survive_the_move"),
    (8, "parent_not_replaced", "parent_is_first"),
    (9, "stop_skips_the_join", "stopped_run_is_ranked"),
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

fn the_job<'a>(report: &'a Value, spec: &str, property: &str) -> &'a Value {
    let found: Vec<&Value> = jobs(report, spec)
        .into_iter()
        .filter(|job| job["property"] == property)
        .collect();
    assert_eq!(found.len(), 1, "{spec}/{property}: {report}");
    found[0]
}

#[test]
fn renumber_self_model() {
    let report = report();
    for (scenario, states) in DESIGNS {
        for property in INVARIANTS {
            let found: Vec<&Value> = jobs(&report, "safety")
                .into_iter()
                .filter(|job| job["property"] == property && job["scenario"] == scenario)
                .collect();
            assert_eq!(found.len(), 1, "{scenario}/{property}: {report}");
            assert_eq!(found[0]["actual"], "Holds", "{}", found[0]);
            assert_eq!(found[0]["states"], states, "{}", found[0]);
        }
    }
    for (spec, scenario, names) in WITNESSES {
        for property in names {
            let job = the_job(&report, spec, property);
            assert_eq!(job["actual"], "Witness", "{job}");
            assert_eq!(job["scenario"], scenario, "{job}");
        }
        for job in jobs(&report, spec) {
            let property = job["property"].as_str().unwrap();
            assert!(
                property == "<structural>" || names.contains(&property),
                "{job}"
            );
        }
    }
    for job in jobs(&report, "safety") {
        let property = job["property"].as_str().unwrap();
        assert!(
            property == "<structural>" || INVARIANTS.contains(&property),
            "{job}"
        );
        assert_eq!(job["actual"], "Holds", "{job}");
    }
}

#[test]
fn renumber_self_model_mutants_fail_their_invariant() {
    let report = report();
    let mutants: std::collections::BTreeSet<u32> =
        MUTANTS.iter().map(|(number, _, _)| *number).collect();
    assert_eq!(mutants, (1..=9).collect(), "each mutant 1 to 9 has a case");
    for (number, spec, property) in MUTANTS {
        let job = the_job(&report, spec, property);
        assert_eq!(
            job["scenario"],
            format!("m{number}"),
            "{spec}: runs the scenario of mutant {number}"
        );
        assert_eq!(
            job["actual"], "Counterexample",
            "mutant {number} ({spec}) must break {property}: {job}"
        );
    }
}
