use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/parallel_search/edge_facts.tal";
const INVARIANTS: [&str; 13] = [
    "a_every_taken_edge",
    "a_stutters_only_at_finish",
    "b_parallel_edges",
    "c_transition_metadata",
    "d_seal_complete",
    "d_stopped_targets",
    "e_stop_never_holds",
    "f_only_initial_roots",
    "g_live_values",
    "h_move_preserves_facts",
    "i_serial_order",
    "i_schedule_edge_set",
    "i_source_order",
];
const WITNESSES: [&str; 12] = [
    "reserved_target_edge",
    "moved_inside_level",
    "swept_pending_edges",
    "assertion_row_not_root",
    "stopped_edge_enabled",
    "final_stutters",
    "finished",
    "timeout_stop",
    "budget_stop",
    "memory_stop",
    "disk_stop",
    "interrupt_stop",
];

fn check(path: &std::path::Path, scenario: &str, property: Option<&str>) -> Value {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .arg("check")
        .arg(path)
        .args([
            "--engine",
            "native",
            "--workers",
            "1",
            "--json",
            "--scenario",
            scenario,
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"));
    if let Some(property) = property {
        command.args(["--property", property]);
    }
    let output = command.output().unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path:?}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let jobs = report["jobs"].as_array().unwrap();
    assert!(!jobs.is_empty(), "{report}");
    for job in jobs {
        assert!(job["error"].is_null(), "{job}");
    }
    report
}

#[test]
fn edge_facts_self_model() {
    for (scenario, states) in [("one", 1_282), ("two", 47_158)] {
        let report = check(std::path::Path::new(MODEL), scenario, None);
        let jobs = report["jobs"].as_array().unwrap();
        for job in jobs {
            if job["scenario"] != scenario {
                assert_eq!(job["reason"], "not selected", "{scenario}: {job}");
                continue;
            }
            let property = job["property"].as_str().unwrap();
            let expected = match job["spec"].as_str().unwrap() {
                "edge_safety" => {
                    assert!(
                        property == "<structural>" || INVARIANTS.contains(&property),
                        "{scenario}: {job}"
                    );
                    assert_eq!(job["states"], states, "{scenario}: {job}");
                    "Holds"
                }
                "edge_witnesses" => {
                    assert_eq!(scenario, "two", "{job}");
                    if property == "<structural>" {
                        "Holds"
                    } else {
                        assert!(WITNESSES.contains(&property), "{job}");
                        "Witness"
                    }
                }
                _ => panic!("unexpected job: {job}"),
            };
            assert_eq!(job["actual"], expected, "{scenario}: {job}");
        }
        for (spec, properties) in [
            ("edge_safety", INVARIANTS.as_slice()),
            (
                "edge_witnesses",
                if scenario == "two" {
                    WITNESSES.as_slice()
                } else {
                    &[]
                },
            ),
        ] {
            for property in properties {
                assert_eq!(
                    jobs.iter()
                        .filter(|job| {
                            job["scenario"] == scenario
                                && job["spec"] == spec
                                && job["property"] == *property
                        })
                        .count(),
                    1,
                    "{scenario}/{spec}/{property}: {report}"
                );
            }
        }
    }
}

#[test]
fn edge_facts_self_model_mutations() {
    let folder = std::env::temp_dir().join(format!("talia-edge-mutants-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let source = std::fs::read_to_string(MODEL).unwrap();
    let safety_start = source.find("spec edge_safety {\n").unwrap();
    let safety_end = safety_start + source[safety_start..].find("\n}").unwrap() + 2;
    let safety = &source[safety_start..safety_end];
    assert_eq!(source.matches(safety).count(), 1);
    for (name, mutation, scenario, property) in [
        ("a_seen", 1, "one", "a_every_taken_edge"),
        ("a_reserved", 2, "two", "a_every_taken_edge"),
        ("a_self", 3, "one", "a_every_taken_edge"),
        ("a_twice", 4, "one", "a_every_taken_edge"),
        ("b_endpoints", 5, "one", "b_parallel_edges"),
        ("c_target_facts", 6, "one", "c_transition_metadata"),
        ("c_local_label", 7, "two", "c_transition_metadata"),
        ("d_early_seal", 8, "one", "d_seal_complete"),
        ("d_unresolved", 9, "two", "d_seal_complete"),
        ("e_complete", 10, "two", "e_stop_never_holds"),
        ("e_holds", 11, "two", "e_stop_never_holds"),
        ("f_assert_root", 12, "one", "f_only_initial_roots"),
        ("g_fact", 13, "two", "g_live_values"),
        ("g_fairness", 14, "two", "g_live_values"),
        ("g_waiting", 15, "one", "g_live_values"),
        ("h_move", 16, "one", "h_move_preserves_facts"),
        ("i_reverse", 17, "one", "i_serial_order"),
        ("i_parent", 18, "one", "i_serial_order"),
        ("c_steps", 19, "one", "c_transition_metadata"),
        ("i_schedule_loss", 2, "two", "i_schedule_edge_set"),
        ("a_worker_stutter", 20, "one", "a_stutters_only_at_finish"),
        ("a_taken_stutter", 21, "one", "a_stutters_only_at_finish"),
        ("d_enabled_stopped", 22, "two", "d_stopped_targets"),
        ("d_product_stopped", 23, "two", "d_stopped_targets"),
        ("d_drop_stopped", 24, "one", "d_stopped_targets"),
        ("f_assert_edge", 26, "one", "f_only_initial_roots"),
        ("i_source_reverse", 17, "two", "i_source_order"),
    ] {
        let scenario_start = source.find(&format!("scenario {scenario} {{")).unwrap();
        let scenario_end = scenario_start + source[scenario_start..].find('}').unwrap() + 1;
        let original = &source[scenario_start..scenario_end];
        assert_eq!(source.matches(original).count(), 1, "{name}");
        assert_eq!(original.matches("mutation = 0").count(), 1, "{name}");
        let path = folder.join(format!("{name}.tal"));
        std::fs::write(
            &path,
            source
                .replace(
                    original,
                    &original.replace("mutation = 0", &format!("mutation = {mutation}")),
                )
                .replace(
                    safety,
                    &format!("spec edge_safety {{\n  check {property}\n  run {scenario}\n}}"),
                ),
        )
        .unwrap();
        let report = check(&path, scenario, Some(property));
        assert!(
            report["jobs"].as_array().unwrap().iter().any(|job| {
                job["scenario"] == scenario
                    && job["spec"] == "edge_safety"
                    && job["property"] == property
                    && job["actual"] == "Counterexample"
            }),
            "{name} (mutation {mutation}): {report}"
        );
    }
    std::fs::remove_dir_all(folder).unwrap();
}
