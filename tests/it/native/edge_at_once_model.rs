use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/seen_files/edge_at_once.tal";
const INVARIANTS: [&str; 11] = [
    "answer_is_true",
    "each_edge_once",
    "no_edge_lost",
    "ids_dense_unique",
    "one_id_per_state",
    "ids_survive_the_move",
    "edge_after_publish",
    "rows_published_when_parked",
    "after_the_move_by_the_spool",
    "stopped_not_complete",
    "complete_means_complete",
];
const WITNESSES_WAIT: [&str; 8] = [
    "a_loser_waits",
    "both_reach_the_new_state",
    "a_twin_beside_an_old_twin",
    "written_before_and_after_the_move",
    "a_late_state_after_the_move",
    "a_stop_in_the_level",
    "complete_in_memory",
    "complete_after_the_move",
];
const WITNESSES: [&str; 8] = [
    "an_edge_to_an_unpublished_claim",
    "both_reach_the_new_state",
    "a_twin_beside_an_old_twin",
    "written_before_and_after_the_move",
    "a_late_state_after_the_move",
    "a_stop_in_the_level",
    "complete_in_memory",
    "complete_after_the_move",
];
const MUTANTS: [(u32, &str, &str); 13] = [
    (1, "loser_keeps_its_id", "answer_is_true"),
    (1, "loser_keeps_its_id_gap", "ids_dense_unique"),
    (2, "loser_reads_early", "answer_is_true"),
    (3, "twin_is_the_same_state", "answer_is_true"),
    (4, "handover_drops_current_level", "ids_survive_the_move"),
    (4, "handover_loses_edges", "no_edge_lost"),
    (5, "edge_before_publish", "edge_after_publish"),
    (6, "at_once_after_the_move", "after_the_move_by_the_spool"),
    (6, "at_once_after_the_move_second_id", "one_id_per_state"),
    (7, "edge_twice", "each_edge_once"),
    (8, "stopped_reports_complete", "stopped_not_complete"),
    (9, "id_outside_the_lock", "ids_dense_unique"),
    (9, "id_outside_the_lock_two_ids", "one_id_per_state"),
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
fn edge_at_once_self_model() {
    let report = report();
    for (safety, witnesses, scenario, states, names) in [
        ("safety", "witnesses", "design", 1_132, WITNESSES.as_slice()),
        (
            "safety_wait",
            "witnesses_wait",
            "design_wait",
            1_904,
            WITNESSES_WAIT.as_slice(),
        ),
    ] {
        for property in INVARIANTS {
            let job = the_job(&report, safety, property);
            assert_eq!(job["actual"], "Holds", "{job}");
            assert_eq!(job["scenario"], scenario, "{job}");
            assert_eq!(job["states"], states, "{job}");
        }
        for property in names {
            let job = the_job(&report, witnesses, property);
            assert_eq!(job["actual"], "Witness", "{job}");
            assert_eq!(job["scenario"], scenario, "{job}");
        }
        for (spec, allowed) in [(safety, INVARIANTS.as_slice()), (witnesses, names)] {
            for job in jobs(&report, spec) {
                let property = job["property"].as_str().unwrap();
                assert!(
                    property == "<structural>" || allowed.contains(&property),
                    "{job}"
                );
                let expected = if spec == witnesses && property != "<structural>" {
                    "Witness"
                } else {
                    "Holds"
                };
                assert_eq!(job["actual"], expected, "{job}");
            }
        }
    }
}

#[test]
fn edge_at_once_self_model_mutants_fail_their_invariant() {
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
