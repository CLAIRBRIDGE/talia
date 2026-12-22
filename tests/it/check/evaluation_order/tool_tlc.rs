use super::*;
use crate::support;

fn tlc(test: &str) -> bool {
    support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

fn report(file: &str, engine: &str) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            &path(file),
            "--engine",
            engine,
            "--json",
            "--workers",
            "1",
        ])
        .args(["--memory-limit", "4000", "--timeout", "60"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let first = stdout.lines().next().unwrap_or_default();
    serde_json::from_str(first).unwrap_or_else(|error| {
        panic!(
            "{file}: {error}: {stdout}{}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

#[test]
fn a_filtered_pick_over_integers_booleans_or_enums_agrees_with_tlc() {
    if tlc("a_filtered_pick_over_integers_booleans_or_enums_agrees_with_tlc") {
        return;
    }
    let division = "division requires a positive divisor";
    let empty = "pick has no element to choose (empty set)";
    let cases: &[(&str, &str, Option<&str>)] = &[
        ("pick_after", "Holds", None),
        ("pick_negative", "Holds", None),
        ("pick_enums", "Holds", None),
        ("pick_before", "ToolError", Some(division)),
        ("pick_none", "ToolError", Some(empty)),
        ("pick_two_binders", "ToolError", Some(division)),
    ];
    let mut wrong = Vec::new();
    for (file, actual, error) in cases {
        let report = report(file, "parity");
        if report["comparison"]["engines_disagree_count"] != 0 {
            wrong.push(format!("{file}: the engines disagree: {report:#}"));
        }
        for job in report["jobs"].as_array().unwrap() {
            if job["property"] == "<structural>" {
                continue;
            }
            let text = job["error"].as_str().unwrap_or_default();
            if job["actual"] != *actual || error.is_some_and(|error| !text.ends_with(error)) {
                wrong.push(format!("{file}: {job:#}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_warned_place_can_give_an_error_on_one_engine_and_a_result_on_the_other() {
    if tlc("a_warned_place_can_give_an_error_on_one_engine_and_a_result_on_the_other") {
        return;
    }
    let tlc = report("guarded", "tlc");
    let native = report("guarded", "native");
    let guarded = |report: &serde_json::Value| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "guarded")
            .unwrap()["actual"]
            .clone()
    };
    assert_eq!(guarded(&tlc), "Holds", "{tlc:#}");
    assert_eq!(guarded(&native), "ToolError", "{native:#}");
}
