use super::*;
use std::{fs, process::Command};

fn run_engine(directory: &std::path::Path, engine: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(directory.join("model.tal"))
        .args(["--engine", engine, "--json", "--timeout", "600"])
        .args(["--memory-limit", "2667"])
        .args(match engine {
            "symbolic" => &["--length", "6"][..],
            "tlc" => &["--workers", "1"][..],
            _ => &[][..],
        })
        .output()
        .unwrap();
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) else {
        return format!("no report: {}", String::from_utf8_lossy(&output.stderr));
    };
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "m.fairness")
        .map_or_else(
            || "no job m.fairness".to_string(),
            |job| {
                let actual = job["actual"].as_str().unwrap().to_string();
                if actual != "NotChecked" {
                    return actual;
                }
                let error = job["error"].as_str().unwrap_or_default();
                let trace = job["trace"]["steps"].is_array();
                match (error.starts_with("not decided: "), trace) {
                    (true, true) => NOT_DECIDED.to_string(),
                    _ => format!("NotChecked ({error}; trace: {trace})"),
                }
            },
        )
}

const NOT_DECIDED: &str = "NotChecked: not decided, with the trace";

fn reported(twin: &Twin) -> String {
    if twin.expected == Actual::Counterexample && !guard_proved(twin) {
        NOT_DECIDED.to_string()
    } else {
        twin.expected.name().to_string()
    }
}

fn agree(twins: &[Twin], test: &str) {
    agree_on(twins, test, &["native", "tlc", "symbolic"]);
}

fn agree_on(twins: &[Twin], test: &str, engines: &[&str]) {
    if engines.contains(&"tlc") {
        talia::test_tools::require_tool("Java/TLC", talia::trace::discover(), test);
    }
    if engines.contains(&"symbolic") {
        talia::test_tools::require_tool("Z3", talia::symbolic::solver::discover(), test);
    }
    let root = std::env::temp_dir().join(format!("talia-fair-paths-{}-{test}", std::process::id()));
    let mut differences = Vec::new();
    for twin in twins {
        let directory = root.join(&twin.name);
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("abs.tal"), &twin.abstract_module).unwrap();
        fs::write(directory.join("model.tal"), &twin.model).unwrap();
        let expected = reported(twin);
        for &engine in engines {
            let actual = run_engine(&directory, engine);
            let same = actual == expected
                || (engine == "symbolic" && actual == "BoundedHolds" && expected == "Holds");
            if !same {
                differences.push(format!(
                    "{} on {engine}: {actual}, by hand {} (reported {expected})",
                    twin.name,
                    twin.expected.name()
                ));
            }
        }
    }
    let _ = fs::remove_dir_all(&root);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn native_and_tlc_agree_at_512_paths() {
    agree_on(
        &twins(&[9]),
        "native_and_tlc_agree_at_512_paths",
        &["native", "tlc"],
    );
}

#[test]
fn the_three_engines_agree_at_1024_paths() {
    agree(&twins(&[10]), "the_three_engines_agree_at_1024_paths");
}

#[test]
fn the_three_engines_agree_at_4096_paths() {
    agree(&twins(&[12]), "the_three_engines_agree_at_4096_paths");
}

#[test]
fn native_and_tlc_agree_on_a_guarded_step() {
    agree_on(
        &guarded_twins(10),
        "native_and_tlc_agree_on_a_guarded_step",
        &["native", "tlc"],
    );
}
