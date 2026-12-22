use std::process::{Command, Output};

const MODELS: &str = "tests/fixtures/patterns";

fn check(file: &str, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(format!("{MODELS}/{file}.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap()
}

fn report(file: &str, output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file}: {error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn assert_results(file: &str, arguments: &[&str], holds: &str, expected: &[(&str, bool)]) {
    let report = report(file, &check(file, arguments));
    let jobs = report["jobs"].as_array().unwrap();
    let mut actual = Vec::new();
    let mut wanted = Vec::new();
    for (property, passes) in expected {
        let job = jobs
            .iter()
            .find(|job| job["property"] == *property)
            .unwrap_or_else(|| panic!("{file}: no job {property}: {report}"));
        actual.push((*property, job["actual"].as_str().unwrap().to_string()));
        let result = if *passes { holds } else { "Counterexample" };
        wanted.push((*property, result.to_string()));
    }
    assert_eq!(actual, wanted, "{file} {arguments:?}: {report}");
}

const BINDERS: [(&str, &[(&str, bool)]); 6] = [
    (
        "choose_nested",
        &[
            ("never11", true),
            ("never8", false),
            ("top_never11", true),
            ("top_never8", false),
        ],
    ),
    ("choose_deep", &[("never11", true), ("never8", false)]),
    (
        "init_nested",
        &[
            ("never11", true),
            ("never8", false),
            ("top_never11", true),
            ("top_never8", false),
        ],
    ),
    (
        "quant_nested",
        &[
            ("any_skips", true),
            ("any_finds", true),
            ("all_skips", true),
            ("all_fails", false),
            ("top_any_skips", true),
            ("top_all_skips", true),
            ("top_all_fails", false),
        ],
    ),
    (
        "enabled_nested",
        &[
            ("none_disabled", true),
            ("one_enabled", true),
            ("top_disabled", true),
            ("only_eight", true),
        ],
    ),
    ("case_single", &[("sum", true), ("sum_fails", false)]),
];

const COMPREHENSIONS: [(&str, bool); 6] = [
    ("set_filter", true),
    ("list_filter", true),
    ("list_image", true),
    ("set_filter_fails", false),
    ("top_set_filter", true),
    ("top_set_filter_fails", false),
];

const IMAGES: [(&str, bool); 2] = [("set_image", true), ("map_keys", true)];

fn assert_binders(arguments: &[&str], holds: &str) {
    for (file, expected) in BINDERS {
        assert_results(file, arguments, holds, expected);
    }
    assert_results("comprehension_nested", arguments, holds, &COMPREHENSIONS);
}

fn assert_case_rejected(arguments: &[&str]) {
    let output = check("case_nested", arguments);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        error.contains("non-exhaustive case; missing Spare"),
        "{error}"
    );
}

fn assert_deadlock(arguments: &[&str]) {
    let report = report("choose_dead", &check("choose_dead", arguments));
    let jobs = report["jobs"].as_array().unwrap();
    let job = jobs.iter().find(|job| job["property"] == "small").unwrap();
    assert_eq!(job["actual"], "Deadlock", "{report}");
    assert_results("choose_live", arguments, "Holds", &[("small", true)]);
}

#[test]
fn native_skips_elements_that_a_nested_constructor_does_not_match() {
    let native = ["--engine", "native", "--workers", "2"];
    assert_binders(&native, "Holds");
    assert_results("comprehension_nested", &native, "Holds", &IMAGES);
    assert_deadlock(&native);
    assert_case_rejected(&native);
}

mod capitalized;
mod capitalized_modules;
mod tool_tlc;
mod tool_z3;
