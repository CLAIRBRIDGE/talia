use crate::support;
use serde_json::Value;
use std::process::Command;

const MODELS: [&str; 14] = [
    "tests/self/view/fair_enabled.tal",
    "tests/self/view/kept_order.tal",
    "tests/self/view/merge_count.tal",
    "tests/self/view/refine_view.tal",
    "tests/self/view/tlc_atom_place.tal",
    "tests/self/view/tlc_edge_drop.tal",
    "tests/self/view/tlc_edge_drop_swapped.tal",
    "tests/self/view/trace_steps.tal",
    "tests/fixtures/liveness/view-step-successor.tal",
    "tests/fixtures/liveness/refine-view/refine_view.tal",
    "tests/fixtures/constraints/view.tal",
    "tests/fixtures/meaning/view_hidden.tal",
    "examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal",
    "examples/public/ports/ewd998/mc_ewd998_chan_id.tal",
];

const UNSAFE: [(&str, &str); 5] = [
    ("tests/self/view/merge_count.tal", "with_cap"),
    ("tests/self/view/merge_count.tal", "with_parity"),
    ("tests/self/view/fair_enabled.tal", "with_view"),
    ("tests/self/view/kept_order.tal", "main"),
    ("tests/self/view/tlc_atom_place.tal", "with_cap"),
];

fn check(file: &str, arguments: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(file)
        .args(arguments)
        .args(["--json", "--workers", "1", "--memory-limit", "6000"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn jobs<'a>(report: &'a Value, engine: &'a str) -> impl Iterator<Item = &'a Value> + 'a {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(move |job| job["engine"] == engine)
}

fn find<'a>(report: &'a Value, engine: &'a str, job: &Value) -> &'a Value {
    jobs(report, engine)
        .find(|other| other["spec"] == job["spec"] && other["property"] == job["property"])
        .unwrap_or_else(|| panic!("no {engine} job for {job}"))
}

#[test]
fn parity_follows_tlc_on_each_liveness_job_under_a_view() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "parity_follows_tlc_on_each_liveness_job_under_a_view",
    ) {
        return;
    }
    let mut compared = 0;
    for file in MODELS {
        let parity = check(file, &["--engine", "parity"]);
        let native = check(file, &["--engine", "native", "--tlc-parity"]);
        for tlc in jobs(&parity, "tlc") {
            let spec = tlc["spec"].as_str().unwrap();
            let property = &tlc["property"];
            let unsafe_view = UNSAFE.contains(&(file, spec));
            for (side, report) in [("parity", &parity), ("--tlc-parity", &native)] {
                let other = find(report, "native", tlc);
                if unsafe_view {
                    assert_eq!(other["view"]["state"], "proved_unsafe", "{file} {side}");
                    assert_eq!(other["actual"], "ToolError", "{file} {side}");
                } else {
                    assert_eq!(
                        other["actual"], tlc["actual"],
                        "{file} {spec} {property} {side}: native {}, TLC {}",
                        other["actual"], tlc["actual"]
                    );
                }
            }
            compared += 1;
        }
        for disagreement in parity["comparison"]["engines_disagree"].as_array().unwrap() {
            let spec = disagreement["spec"].as_str().unwrap();
            assert!(UNSAFE.contains(&(file, spec)), "{file}: {disagreement}");
            assert!(
                disagreement["reason"].as_str().is_some_and(
                    |reason| reason.starts_with(talia::trace::NATIVE_FINDS_UNSAFE_VIEW)
                ),
                "{file}: {disagreement}"
            );
        }
    }
    eprintln!("parity under a view: {compared} jobs compared");
    assert!(compared >= 40, "{compared}");
}

#[test]
fn native_without_the_parity_flag_keeps_its_rule_under_a_view() {
    for file in &MODELS[..12] {
        let report = check(file, &["--engine", "native"]);
        for job in jobs(&report, "native") {
            if job["view"]["state"] == "proved_unsafe" {
                assert_eq!(job["actual"], "ToolError", "{file}: {job}");
            } else {
                assert_eq!(job["actual"], job["expected"], "{file}: {job}");
            }
        }
    }
    let report = check("tests/self/view/tlc_edge_drop.tal", &["--engine", "native"]);
    let job = jobs(&report, "native")
        .find(|job| job["spec"] == "with_view" && job["property"] == "takes_back_a")
        .unwrap();
    assert_eq!(job["actual"], "Counterexample", "{job}");
}
