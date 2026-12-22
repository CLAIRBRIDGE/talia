use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/seen_files/edge_by_fingerprint.tal";
const INVARIANTS: [&str; 6] = [
    "answer_is_true",
    "each_edge_once",
    "no_edge_lost",
    "twin_not_by_fingerprint",
    "complete_means_answered",
    "a_stop_is_not_complete",
];
const WITNESSES: [&str; 8] = [
    "twins_resolved_by_recompute",
    "unique_resolved_by_fingerprint",
    "a_twin_in_r_and_one_in_the_runs",
    "a_row_on_the_boundary_answered",
    "the_pass_ended",
    "a_stop_after_one_bucket",
    "a_stop_before_any_bucket",
    "a_sweep_between_buckets",
];
const MUTANTS: [(u32, &str, &str); 8] = [
    (1, "twin_by_fingerprint", "answer_is_true"),
    (
        1,
        "twin_by_fingerprint_invariant",
        "twin_not_by_fingerprint",
    ),
    (2, "boundary_drops_a_row", "no_edge_lost"),
    (3, "boundary_doubles_a_row", "each_edge_once"),
    (4, "r_not_in_the_runs", "answer_is_true"),
    (4, "r_not_in_the_runs_lost", "no_edge_lost"),
    (5, "key_only_if_known_shared", "answer_is_true"),
    (6, "page_boundary_drops_entries", "no_edge_lost"),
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
fn edge_by_fingerprint_self_model() {
    let report = report();
    for property in INVARIANTS {
        let job = the_job(&report, "safety", property);
        assert_eq!(job["actual"], "Holds", "{job}");
        assert_eq!(job["scenario"], "design", "{job}");
        assert_eq!(job["states"], 151, "{job}");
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
fn edge_by_fingerprint_self_model_mutants_fail_their_invariant() {
    let report = report();
    let mutants: std::collections::BTreeSet<u32> =
        MUTANTS.iter().map(|(number, _, _)| *number).collect();
    assert_eq!(mutants, (1..=6).collect(), "each mutant 1 to 6 has a case");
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
