use crate::support;
use serde_json::Value;
use std::process::Command;

const FIXTURES: &str = "tests/fixtures/refinement/mapped_frame";
const TLC_OPTIONS: [&str; 4] = ["--workers", "1", "--memory-limit", "1024"];
const Z3_OPTIONS: [&str; 2] = ["--length", "6"];

fn check(file: &str, engine: &str, extra: &[&str]) -> Value {
    let path = format!("{FIXTURES}/{file}");
    let mut args = vec!["check", path.as_str(), "--engine", engine];
    args.extend(["--json", "--timeout", "120"]);
    args.extend(extra);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(&args)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("job {property}: {report:#}"))
}

fn actual<'a>(report: &'a Value, property: &str) -> &'a str {
    job(report, property)["actual"].as_str().unwrap()
}

fn engines(test: &str) -> Vec<(&'static str, &'static [&'static str], &'static str)> {
    let mut engines = vec![("native", &[][..], "Holds")];
    if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        engines.push(("tlc", &TLC_OPTIONS[..], "Holds"));
    }
    if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        engines.push(("symbolic", &Z3_OPTIONS[..], "BoundedHolds"));
    }
    engines
}

#[test]
fn refines_through_an_indexed_plain_instance_is_a_clear_compile_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", &format!("{FIXTURES}/refines_through_indexed.tal")])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains(
            "refines n.inner goes through indexed instance n, which refinement does not support yet"
        ),
        "{text}"
    );
}

#[test]
fn refines_through_an_indexed_plain_instance_at_a_lower_level_is_the_same_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            &format!("{FIXTURES}/refines_through_indexed_middle.tal"),
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(
        text.contains(
            "refines_through_indexed_middle.tal:20:11: refines n.mid.inner goes through indexed \
             instance n.mid, which refinement does not support yet"
        ),
        "{text}"
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn each_nesting_in_an_indexed_instance_fails_with_the_values_of_each_index() {
        type Case = (
            &'static str,
            &'static str,
            [&'static str; 2],
            &'static [&'static str],
            [(&'static str, i64); 2],
        );
        let cases: [Case; 5] = [
            (
                "in_indexed_twin.tal",
                "outer[1].inner.by_one",
                ["inc", "jump"],
                &["outer[0]", "outer[0].inner", "outer[1]", "outer[1].inner"],
                [("outer[0].inner", 0), ("outer[1].inner", 3)],
            ),
            (
                "ixmid_in_indexed_twin.tal",
                "outer[1].inner[0].by_one",
                ["inc_a", "bad"],
                &[
                    "outer[0]",
                    "outer[0].inner[0]",
                    "outer[0].inner[1]",
                    "outer[1]",
                    "outer[1].inner[0]",
                    "outer[1].inner[1]",
                ],
                [("outer[0].inner[0]", 1), ("outer[1].inner[0]", 2)],
            ),
            (
                "three_in_indexed_twin.tal",
                "top[1].mid.inner.by_one",
                ["inc", "jump"],
                &[
                    "top[0]",
                    "top[0].mid",
                    "top[0].mid.inner",
                    "top[1]",
                    "top[1].mid",
                    "top[1].mid.inner",
                ],
                [("top[0].mid.inner", 0), ("top[1].mid.inner", 3)],
            ),
            (
                "plain_in_indexed_twin.tal",
                "n[1].inner.by_one",
                ["inc", "jump"],
                &["n[0].inner", "n[1].inner"],
                [("n[0].inner", 0), ("n[1].inner", 3)],
            ),
            (
                "derived_indexed_twin.tal",
                "a[1].grows",
                ["inc", "bad"],
                &["a[0]", "a[1]"],
                [("a[0]", 1), ("a[1]", 2)],
            ),
        ];
        let test = "each_nesting_in_an_indexed_instance_fails_with_the_values_of_each_index";
        for (engine, extra, _) in engines(test) {
            for (model, property, actions, labels, counts) in cases {
                let report = check(model, engine, extra);
                assert_eq!(
                    actual(&report, property),
                    "Counterexample",
                    "{model} {engine}: {report:#}"
                );
                let steps = job(&report, property)["trace"]["steps"]
                    .as_array()
                    .unwrap_or_else(|| panic!("a trace for {model} {engine}: {report:#}"));
                let names = steps
                    .iter()
                    .skip(1)
                    .map(|step| step["action"]["name"].as_str().unwrap())
                    .collect::<Vec<_>>();
                assert_eq!(names.len(), actions.len(), "{model} {engine}: {names:?}");
                for (name, action) in names.iter().zip(actions) {
                    assert!(name.ends_with(action), "{model} {engine}: {names:?}");
                }
                let last = &steps.last().unwrap()["mapped"];
                let shown = last
                    .as_object()
                    .map(|mapped| mapped.keys().map(String::as_str).collect::<Vec<_>>())
                    .unwrap_or_default();
                assert_eq!(shown, labels, "{model} {engine}: {last:#}");
                for (label, count) in counts {
                    assert_eq!(last[label]["count"], count, "{model} {engine}: {last:#}");
                }
            }
        }
    }

    #[test]
    fn a_mapped_instance_inside_an_indexed_instance_has_the_frame_of_each_index() {
        let test = "a_mapped_instance_inside_an_indexed_instance_has_the_frame_of_each_index";
        for (engine, extra, holds) in engines(test) {
            let cases = [
                ("in_indexed.tal", Some("outer"), "outer.inner.by_one"),
                ("ixmid_in_indexed.tal", Some("outer"), "outer.inner.by_one"),
                ("plain_in_indexed.tal", None, "n.inner.by_one"),
                ("derived_indexed.tal", Some("a"), "a.grows"),
            ];
            for (model, refinement, property) in cases {
                let report = check(model, engine, extra);
                if let Some(refinement) = refinement {
                    assert_eq!(
                        actual(&report, refinement),
                        holds,
                        "{model} {engine}: {report:#}"
                    );
                }
                assert_eq!(
                    actual(&report, property),
                    holds,
                    "{model} {engine}: {report:#}"
                );
            }
        }
    }
}
