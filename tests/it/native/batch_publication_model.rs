use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/self/parallel_search/batch_publication.tal";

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
            "--timeout",
            "120",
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
fn arrival_batch_self_model_ordered_frontier_split() {
    for scenario in ["one", "four", "eight", "cross"] {
        let report = check(std::path::Path::new(MODEL), scenario, None);
        let mut checked = 0;
        for job in report["jobs"].as_array().unwrap() {
            if job["scenario"] != scenario {
                assert_eq!(job["reason"], "not selected", "{scenario}: {job}");
                continue;
            }
            let reach = (job["spec"] == "disk_witnesses" || job["spec"] == "disk_tail_witness")
                && job["property"] != "<structural>";
            assert_eq!(
                job["actual"],
                if reach { "Witness" } else { "Holds" },
                "{scenario}: {job}"
            );
            checked += 1;
        }
        let expected = match scenario {
            "cross" => 30,
            "eight" => 22,
            _ => 20,
        };
        assert_eq!(checked, expected, "{scenario}: {report}");
    }
}

#[test]
fn ordered_frontier_split_disk_model_mutations() {
    let folder =
        std::env::temp_dir().join(format!("talia-ordered-disk-mutants-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let source = std::fs::read_to_string(MODEL).unwrap();
    for (mutation, property) in [
        (8, "a_disk_source_sequence"),
        (9, "a_disk_source_sequence"),
        (10, "a_disk_source_sequence"),
        (11, "b_disk_ram_batches"),
        (12, "c_disk_publication"),
        (13, "c_disk_publication"),
        (14, "c_disk_publication"),
        (15, "c_disk_publication"),
        (16, "d_disk_stop_prefix"),
        (17, "d_disk_stop_prefix"),
        (18, "d_disk_stop_prefix"),
        (19, "e_disk_rollback"),
        (20, "e_disk_rollback"),
        (21, "f_disk_flags_gaps"),
        (22, "f_disk_flags_gaps"),
        (23, "g_disk_error_is_runtime"),
        (24, "g_disk_error_is_runtime"),
        (25, "e_disk_rollback"),
        (26, "e_disk_rollback"),
        (27, "h_disk_encoded_not_key"),
        (28, "i_disk_assertion_append"),
        (29, "j_disk_all_source_rows"),
        (30, "k_disk_tail_batches"),
        (31, "k_disk_tail_batches"),
        (32, "l_disk_logical_seal"),
        (33, "m_disk_edge_facts"),
        (34, "n_disk_file_lifetime"),
        (35, "n_disk_file_lifetime"),
        (36, "d_disk_stop_prefix"),
    ] {
        let path = folder.join(format!("mutation-{mutation}.tal"));
        std::fs::write(
            &path,
            source.replace("mutation      = 0", &format!("mutation      = {mutation}")),
        )
        .unwrap();
        let scenario = match mutation {
            25 | 26 | 30 => "eight",
            29 | 31 | 32 | 34 => "four",
            _ => "cross",
        };
        let report = check(&path, scenario, Some(property));
        let jobs: Vec<_> = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["scenario"] == scenario && job["property"] == property)
            .collect();
        assert_eq!(jobs.len(), 1, "mutation {mutation}: {report}");
        assert_eq!(
            jobs[0]["actual"], "Counterexample",
            "mutation {mutation}: {report}"
        );
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn arrival_batch_self_model_mutations() {
    let folder = std::env::temp_dir().join(format!("talia-batch-mutants-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let source = std::fs::read_to_string(MODEL).unwrap();
    for (mutation, property) in [
        (1, "p1_concatenation"),
        (2, "p2_publication"),
        (3, "p3_barrier"),
        (4, "p4_stop"),
        (5, "p5_witnesses"),
        (6, "p2_publication"),
        (7, "p2_publication"),
    ] {
        let path = folder.join(format!("mutation-{mutation}.tal"));
        std::fs::write(
            &path,
            source.replace("mutation      = 0", &format!("mutation      = {mutation}")),
        )
        .unwrap();
        let report = check(&path, "four", Some(property));
        assert!(
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| { job["property"] == property && job["actual"] == "Counterexample" }),
            "mutation {mutation}: {report}"
        );
    }
    std::fs::remove_dir_all(folder).unwrap();
}
