use super::gate::{check, jobs, json};

const NOT_APPLIED: &str = "view shown (spec main): not applied, by request (--no-view)";

#[test]
fn no_view_shows_the_violation_that_the_view_hides() {
    let file = "tests/fixtures/meaning/view_multi.tal";
    let default = json(&check(&[file, "--json"]));
    let job = |report: &serde_json::Value| {
        jobs(report, "main")
            .into_iter()
            .find(|job| job["property"] == "x_not_2")
            .cloned()
            .unwrap()
    };
    assert_ne!(job(&default)["actual"], "Counterexample", "{default}");
    let output = check(&[file, "--json", "--no-view"]);
    let report = json(&output);
    assert!(!output.status.success(), "{report}");
    assert_eq!(job(&report)["actual"], "Counterexample", "{report}");
    assert!(job(&report).get("view").is_none(), "{report}");
}

#[test]
fn reads_of_hidden_state_give_one_text_line_for_each_view() {
    let file = "tests/fixtures/meaning/view_hidden_step.tal";
    let report = json(&check(&[file, "--json"]));
    let warnings = report["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|warning| warning["kind"] == "view_hides_state")
        .count();
    assert_eq!(warnings, 4, "{report}");
    let text = check(&[file]);
    let text = String::from_utf8_lossy(&text.stdout);
    let lines = text
        .lines()
        .filter(|line| line.starts_with("warning:") && line.contains("view shown hides"))
        .collect::<Vec<_>>();
    assert_eq!(lines.len(), 1, "{text}");
    assert!(
        lines[0].starts_with("warning: 4 places read state that view shown hides; the first: "),
        "{text}"
    );
    assert!(lines[0].contains("view_hidden_step.tal:"), "{text}");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn no_view_gives_the_results_of_the_model_without_a_mark() {
        let file = "tests/fixtures/meaning/view_hidden.tal";
        let output = check(&[file, "--json"]);
        let report = json(&output);
        assert!(!output.status.success(), "an unknown view fails: {report}");
        for job in jobs(&report, "main") {
            assert_eq!(job["view"]["state"], "unknown", "{job}");
        }
        for engine in ["native", "tlc", "parity"] {
            let output = check(&[file, "--json", "--no-view", "--engine", engine]);
            let report = json(&output);
            assert!(output.status.success(), "{engine}: {report}");
            let jobs = jobs(&report, "main");
            assert!(!jobs.is_empty());
            for job in jobs {
                assert!(job.get("view").is_none(), "{engine}: {job}");
                assert_eq!(job["actual"], "Holds", "{engine}: {job}");
            }
            let clauses = report["clauses"].as_array().unwrap();
            assert!(
                clauses.iter().any(|clause| clause == NOT_APPLIED),
                "{engine}: {clauses:?}"
            );
        }
        let text = check(&[file, "--no-view"]);
        let text = String::from_utf8_lossy(&text.stdout);
        assert_eq!(text.matches(NOT_APPLIED).count(), 1, "{text}");
        assert!(!text.contains("conditional"), "{text}");
    }
}
