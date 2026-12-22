use crate::support;
use serde_json::Value;
use std::process::Command;

const FIXTURES: &str = "tests/fixtures/fair_ctor";

const REFUSED: [(&str, &str, &str); 3] = [
    ("own.tal", "", "own.tal:27:12"),
    ("own_group.tal", "", "own_group.tal:18:10"),
    (
        "refined.tal",
        "refines a: ",
        "abs_ctor.tal[tests/fixtures/fair_ctor/refined.tal::a]:19:10",
    ),
];

const CONTROLS: [(&str, [&str; 3]); 4] = [
    ("tuple.tal", ["Holds", "Holds", "BoundedHolds"]),
    ("record.tal", ["Holds", "Holds", "BoundedHolds"]),
    ("explicit.tal", ["Holds", "Holds", "BoundedHolds"]),
    (
        "no_fair.tal",
        ["Counterexample", "Counterexample", "Counterexample"],
    ),
];

const ENGINES: [&str; 3] = ["native", "tlc", "symbolic"];

fn engine_options(engine: &str) -> &'static [&'static str] {
    match engine {
        "tlc" => &["--workers", "1", "--memory-limit", "1024"],
        "symbolic" => &["--length", "6"],
        _ => &[],
    }
}

fn talia_check(file: &str, engine: &str, json: bool) -> std::process::Output {
    let path = format!("{FIXTURES}/{file}");
    let mut args = vec![
        "check",
        path.as_str(),
        "--engine",
        engine,
        "--timeout",
        "120",
    ];
    if json {
        args.push("--json");
    }
    args.extend(engine_options(engine));
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .output()
        .unwrap()
}

fn tools_available(test: &str) -> bool {
    !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        && !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

#[test]
fn fair_without_arguments_under_a_constructor_pattern_is_a_compile_error_on_each_engine() {
    for (file, context, place) in REFUSED {
        let mut texts = Vec::new();
        for engine in ENGINES {
            let output = talia_check(file, engine, false);
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(!output.status.success(), "{file} on {engine}: {text}");
            let message = format!(
                "{context}fair t cannot take its instances from the step: the step reaches t under the pattern Used(k) at "
            );
            assert!(text.contains(&message), "{file} on {engine}: {text}");
            assert!(
                text.contains(&format!(
                    "{place}, which can fail to match; write each instance as fair t(args)"
                )),
                "{file} on {engine}: {text}"
            );
            let line = text
                .lines()
                .find(|line| line.contains(&message))
                .unwrap()
                .to_string();
            texts.push(line);
        }
        assert!(
            texts.iter().all(|text| text == &texts[0]),
            "{file}: the engines differ: {texts:#?}"
        );
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn fair_without_arguments_compiles_under_a_pattern_that_matches_each_element() {
        if !tools_available(
            "fair_without_arguments_compiles_under_a_pattern_that_matches_each_element",
        ) {
            return;
        }
        for (file, verdicts) in CONTROLS {
            for (engine, verdict) in ENGINES.into_iter().zip(verdicts) {
                let output = talia_check(file, engine, true);
                let report: Value =
                    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
                        panic!(
                            "{file} on {engine}: {error}: {}{}",
                            String::from_utf8_lossy(&output.stdout),
                            String::from_utf8_lossy(&output.stderr)
                        )
                    });
                let job = report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["property"] == "reaches")
                    .unwrap_or_else(|| panic!("{file} on {engine}: {report:#}"));
                assert_eq!(job["actual"], verdict, "{file} on {engine}: {report:#}");
            }
        }
    }
}
