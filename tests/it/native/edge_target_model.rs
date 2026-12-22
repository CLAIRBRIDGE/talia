use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/seen_files/edge_target.tal";
const INVARIANTS: [&str; 9] = [
    "answer_is_true",
    "decided_after_all_probes",
    "each_row_once",
    "no_row_lost",
    "ids_survive",
    "lookup_gives_the_id",
    "resolve_after_phase_b",
    "late_ids_in_key_order",
    "ids_unique",
];
const WITNESSES: [&str; 6] = [
    "a_level_resolved_after_the_move_with_ram_targets",
    "a_late_target_resolved",
    "twins_in_two_runs",
    "twins_after_a_merge",
    "a_level_in_memory_ends",
    "a_level_on_disk_ends",
];
const MUTANTS: [(u32, &str, &str); 11] = [
    (1, "first_hit", "answer_is_true"),
    (1, "first_hit_early", "decided_after_all_probes"),
    (2, "r_only", "no_row_lost"),
    (2, "r_only_early", "decided_after_all_probes"),
    (3, "merge_folds_twins", "lookup_gives_the_id"),
    (4, "handover_drops_current_level", "lookup_gives_the_id"),
    (4, "handover_loses_rows", "no_row_lost"),
    (5, "handover_by_place", "ids_survive"),
    (6, "resolve_too_early", "resolve_after_phase_b"),
    (7, "arrival_order_ids", "late_ids_in_key_order"),
    (8, "row_answered_twice", "each_row_once"),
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
fn edge_target_self_model() {
    let report = report();
    for property in INVARIANTS {
        let job = the_job(&report, "safety", property);
        assert_eq!(job["actual"], "Holds", "{job}");
        assert_eq!(job["scenario"], "design", "{job}");
        assert_eq!(job["states"], 2_136, "{job}");
    }
    for property in WITNESSES {
        let job = the_job(&report, "witnesses", property);
        assert_eq!(job["actual"], "Witness", "{job}");
    }
    for (spec, names) in [
        ("safety", INVARIANTS.as_slice()),
        ("witnesses", WITNESSES.as_slice()),
    ] {
        for job in jobs(&report, spec) {
            let property = job["property"].as_str().unwrap();
            assert!(
                property == "<structural>" || names.contains(&property),
                "{job}"
            );
            let expected = if spec == "witnesses" && property != "<structural>" {
                "Witness"
            } else {
                "Holds"
            };
            assert_eq!(job["actual"], expected, "{job}");
        }
    }
}

#[test]
fn edge_target_self_model_mutants_fail_their_invariant() {
    let report = report();
    let mutants: std::collections::BTreeSet<u32> =
        MUTANTS.iter().map(|(number, _, _)| *number).collect();
    assert_eq!(mutants, (1..=8).collect(), "each mutant 1 to 8 has a case");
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
