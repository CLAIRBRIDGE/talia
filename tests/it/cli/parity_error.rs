use std::process::Command;

const PLACES: [&str; 5] = ["invariant", "reach", "always", "eventually", "bare"];

fn report(place: &str, arguments: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(format!("tests/fixtures/contracts/parity_error_{place}.tal"))
        .args(arguments)
        .args(["--workers", "1", "--json", "--timeout", "60"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{place}: {error}: {}",
            String::from_utf8_lossy(&output.stdout)
        )
    })
}

fn verdicts(report: &serde_json::Value) -> Vec<(String, String)> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn every_job_errs(place: &str, report: &serde_json::Value) {
    let jobs = verdicts(report);
    assert!(jobs.len() >= 4, "{place}: {report:#}");
    for (property, actual) in &jobs {
        assert_eq!(actual, "ToolError", "{place} {property}: {report:#}");
    }
    let error = report["jobs"][0]["error"].as_str().unwrap_or_default();
    assert!(
        error.contains("modulo requires a positive divisor"),
        "{place}: {report:#}"
    );
}

#[test]
fn an_error_ends_the_scenario_under_tlc_parity_also_in_a_temporal_body() {
    for place in PLACES {
        every_job_errs(place, &report(place, &["--tlc-parity"]));
    }
}

#[test]
fn the_default_native_path_keeps_the_jobs_that_do_not_read_a_temporal_body_error() {
    for place in PLACES {
        let jobs = verdicts(&report(place, &[]));
        let temporal = matches!(place, "always" | "eventually" | "bare");
        for (property, actual) in jobs {
            let wanted = if property == "p" || !temporal {
                "ToolError"
            } else {
                "Holds"
            };
            assert_eq!(actual, wanted, "{place} {property}");
        }
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn engine_parity_agrees_on_an_error_in_every_place() {
        if crate::support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "engine_parity_agrees_on_an_error_in_every_place",
        ) {
            return;
        }
        for place in PLACES {
            let report = report(place, &["--engine", "parity"]);
            every_job_errs(place, &report);
            assert_eq!(
                report["comparison"]["engines_disagree_count"], 0,
                "{place}: {report:#}"
            );
        }
    }
}
