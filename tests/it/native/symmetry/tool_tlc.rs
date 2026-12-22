use super::*;

#[test]
fn native_and_tlc_agree_on_orbits_and_outcomes_when_tlc_is_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/symmetry/paxos-shaped.tal",
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
            "--no-assumption-check",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let unavailable = text.contains("TLC jar not found")
        || text.contains("Java not found")
        || text.contains("requires Java");
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable,
        "native_and_tlc_agree_on_orbits_and_outcomes_when_tlc_is_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["comparison"]["engines_disagree_count"], 0);
    for job in report["jobs"].as_array().unwrap() {
        assert!(job["matched"].as_bool().unwrap(), "{job:#}");
        if job["property"] == "stays_selected" && job["engine"] == "native" {
            assert_eq!(job["states"], 1);
            assert_eq!(job["symmetry"]["orbits"], 1);
        } else if job["property"] == "stays_selected" {
            assert_eq!(job["states"], 6);
            assert_eq!(job["symmetry"]["not_applied"], "temporal property");
        } else if job["engine"] == "native"
            || matches!(job["actual"].as_str(), Some("Holds" | "Unreachable"))
        {
            assert_eq!(job["states"], 1);
            assert_eq!(job["symmetry"]["orbits"], 1);
        } else {
            assert_eq!(job["symmetry"]["group_size"], 12);
        }
    }
}

#[test]
fn native_and_tlc_agree_on_multiple_orbits_when_tlc_is_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/symmetry/multi-orbit.tal",
            "--engine",
            "parity",
            "--property",
            "typed",
            "--json",
            "--timeout",
            "60",
            "--no-assumption-check",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let unavailable = text.contains("TLC jar not found")
        || text.contains("Java not found")
        || text.contains("requires Java");
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable,
        "native_and_tlc_agree_on_multiple_orbits_when_tlc_is_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["comparison"]["engines_disagree_count"], 0);
    let jobs = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["property"] == "typed")
        .collect::<Vec<_>>();
    assert_eq!(jobs.len(), 4, "{report:#}");
    for job in jobs {
        assert_eq!(job["actual"], "Holds", "{job:#}");
        assert!(job["matched"].as_bool().unwrap(), "{job:#}");
        match job["spec"].as_str().unwrap() {
            "reduced" => {
                assert_eq!(job["states"], 4, "{job:#}");
                assert_eq!(job["symmetry"]["group_size"], 12);
                assert_eq!(job["symmetry"]["orbits"], 4);
            }
            "plain" => {
                assert_eq!(job["states"], 12, "{job:#}");
                assert!(job.get("symmetry").is_none(), "{job:#}");
            }
            spec => panic!("unexpected spec {spec}: {job:#}"),
        }
    }
}
