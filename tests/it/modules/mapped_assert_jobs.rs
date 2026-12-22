use std::{collections::BTreeMap, path::PathBuf, process::Command};

mod expect_reading1;
mod expect_reading2;
mod generated;
mod tool_apalache;
mod tool_lean;
mod tool_tlc;
mod tool_z3;

#[allow(
    dead_code,
    reason = "one variant is the decision, the other is the switch"
)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Reading {
    NoFittingValueBreaksIt,
    SomeFittingValueKeepsIt,
}

#[allow(
    dead_code,
    reason = "one variant is the decision, the other is the switch"
)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Domain {
    ParameterValues,
    StepCalls,
}

pub(super) const READING: Reading = Reading::NoFittingValueBreaksIt;
pub(super) const DOMAIN: Domain = Domain::StepCalls;

pub(super) struct Job {
    pub property: &'static str,
    pub actual: &'static str,
    pub step: Option<&'static str>,
    pub fits: Option<&'static str>,
}

pub(super) enum Expect {
    Jobs { exit: i32, jobs: Vec<Job> },
    Error { exit: i32, text: &'static str },
}

pub(super) fn job(property: &'static str, actual: &'static str) -> Job {
    Job {
        property,
        actual,
        step: None,
        fits: None,
    }
}

pub(super) fn broken(property: &'static str, step: &'static str, fits: &'static str) -> Job {
    Job {
        property,
        actual: "Counterexample",
        step: Some(step),
        fits: Some(fits),
    }
}

pub(super) const CASES: &[(&str, &[&str])] = &[
    ("example", &[]),
    ("identity", &[]),
    ("identity_plain", &[]),
    ("one_value_keeps", &[]),
    ("one_value_breaks", &[]),
    ("every_value_keeps", &[]),
    ("require_fails", &[]),
    ("require_after_assert", &[]),
    ("require_after_assert_plain", &[]),
    ("no_parameters", &[]),
    ("inner_choose", &[]),
    ("indexed", &[]),
    ("nested", &[]),
    ("nested_indexed", &[]),
    ("mapped_values_unchanged", &[]),
    ("state_unchanged", &[]),
    ("state_unchanged_plain", &[]),
    ("refines", &[]),
    ("check_list", &[]),
    ("expect_holds", &[]),
    ("expect_counterexample", &[]),
    ("property_flag", &["--property", "c.not_two"]),
    ("unknown_name", &[]),
    ("unknown_name_plain", &[]),
    ("helper_action", &[]),
    ("narrow_step", &[]),
    ("unbounded_parameter", &[]),
    ("require_after_bound", &[]),
    ("next_fixes_keeps", &[]),
    ("next_fixes_breaks", &[]),
    ("stutter_not_generated", &[]),
    ("step_calls_one", &[]),
    ("step_helper_choose", &[]),
    ("step_state_domain_breaks", &[]),
    ("step_state_domain_keeps", &[]),
    ("pub_not_called", &[]),
    ("plain_and_mapped_a", &[]),
    ("plain_and_mapped_b", &[]),
    ("identity_fewer_calls", &[]),
    ("identity_fewer_calls_plain", &[]),
    ("inner_plain", &[]),
    ("inner_plain_other", &[]),
    ("inner_indexed", &[]),
    ("outer_plain", &[]),
    ("mapped_in_mapped", &[]),
    ("argument_expression", &[]),
    ("indexed_mapped_holds_plain", &[]),
    ("indexed_mapped_holds_indexed", &[]),
    ("plain_holds_indexed_mapped", &[]),
    ("mapped_in_mapped_middle_still", &[]),
    ("mapped_in_mapped_holds", &[]),
    ("indexed_mapped_in_mapped", &[]),
    ("helper_inner_binder", &[]),
    ("helper_inner_binder_holds", &[]),
    ("three_levels", &[]),
    ("plain_mapped_mapped", &[]),
    ("helper_pattern_binder", &[]),
    ("helper_pattern_binder_holds", &[]),
];

pub(super) fn expected(case: &str) -> Expect {
    match READING {
        Reading::NoFittingValueBreaksIt => expect_reading1::expected(case, DOMAIN),
        Reading::SomeFittingValueKeepsIt => expect_reading2::expected(case, DOMAIN),
    }
}

pub(super) const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "2"];
pub(super) const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "3000",
];
pub(super) const APALACHE: [&str; 4] = ["--engine", "apalache", "--length", "4"];
pub(super) const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "4"];

fn model_folder(case: &str) -> PathBuf {
    let folder = if case == "property_flag" {
        "example"
    } else {
        case
    };
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/it/modules/mapped_assert_jobs/models")
        .join(folder)
}

fn written_asserts(case: &str) -> Vec<String> {
    let mut names = Vec::new();
    for entry in std::fs::read_dir(model_folder(case)).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|extension| extension != "tal") {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        for line in text.lines() {
            let mut words = line.split_whitespace();
            if words.next() == Some("assert")
                && let Some(name) = words.next()
                && !names.iter().any(|seen| seen == name)
            {
                names.push(name.to_string());
            }
        }
    }
    names
}

struct Run {
    exit: i32,
    stderr: String,
    jobs: BTreeMap<String, (String, Option<String>, Option<String>)>,
    asserts_not_checked: Vec<String>,
    structural: Option<String>,
}

fn run(case: &str, engine: &[&str], extra: &[&str]) -> Run {
    let engine_name = engine[1];
    let folder =
        crate::support::test_folder("mapped_assert_jobs").join(format!("{engine_name}-{case}"));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    for entry in std::fs::read_dir(model_folder(case)).unwrap() {
        let path = entry.unwrap().path();
        std::fs::copy(&path, folder.join(path.file_name().unwrap())).unwrap();
    }
    let mut arguments = engine.to_vec();
    arguments.extend_from_slice(extra);
    arguments.extend_from_slice(&["--timeout", "120"]);
    run_in(&folder, &arguments)
}

fn run_in(folder: &std::path::Path, arguments: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .arg("--json")
        .output()
        .unwrap();
    let exit = output.status.code().unwrap_or(-1);
    let stderr = String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter(|line| !line.starts_with("memory:") && !line.starts_with("optimize:"))
        .collect::<Vec<_>>()
        .join("\n");
    let mut jobs = BTreeMap::new();
    let mut asserts_not_checked = Vec::new();
    let mut structural = None;
    if let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) {
        for job in report["jobs"].as_array().into_iter().flatten() {
            if job["property"] == "<structural>" {
                structural = job["actual"].as_str().map(str::to_string);
                continue;
            }
            let last = job["trace"]["steps"]
                .as_array()
                .and_then(|steps| steps.last())
                .cloned()
                .unwrap_or(serde_json::Value::Null);
            let text = |value: &serde_json::Value| value.as_str().map(str::to_string);
            jobs.insert(
                job["property"].as_str().unwrap().to_string(),
                (
                    job["actual"].as_str().unwrap().to_string(),
                    text(&last["action"]["call"]),
                    text(&last["fits"]),
                ),
            );
        }
        for warning in report["warnings"].as_array().into_iter().flatten() {
            let message = warning["message"].as_str().unwrap_or("");
            if warning["kind"] == "not_checked_yet" && message.contains("is an assert of") {
                asserts_not_checked.push(message.to_string());
            }
        }
    }
    Run {
        exit,
        stderr,
        jobs,
        asserts_not_checked,
        structural,
    }
}

pub(super) fn differences(engine: &[&str]) -> Vec<String> {
    let engine_name = engine[1];
    let bounded = matches!(engine_name, "apalache" | "symbolic");
    let mut differences = Vec::new();
    for (case, extra) in CASES {
        let run = run(case, engine, extra);
        let mut differ =
            |text: String| differences.push(format!("{case} on {engine_name}: {text}"));
        let expected = expected(case);
        if !run.asserts_not_checked.is_empty() {
            differ(format!("warnings {:?}", run.asserts_not_checked));
        }
        if !matches!(expected, Expect::Error { .. }) {
            for name in written_asserts(case) {
                let job = run
                    .jobs
                    .keys()
                    .any(|job| job == &name || job.ends_with(&format!(".{name}")));
                let warning = run
                    .asserts_not_checked
                    .iter()
                    .any(|message| message.contains(&format!(".{name} is an assert of")));
                if job == warning {
                    differ(format!(
                        "the assert {name} has {} job and {} warning, expected exactly one",
                        if job { "a" } else { "no" },
                        if warning { "a" } else { "no" }
                    ));
                }
            }
        }
        match expected {
            Expect::Error { exit, text } => {
                if run.exit != exit || !run.stderr.contains(text) {
                    differ(format!(
                        "exit {} and {:?}, expected exit {exit} and {text:?}",
                        run.exit, run.stderr
                    ));
                }
            }
            Expect::Jobs { exit, jobs } => {
                if run.exit != exit {
                    differ(format!(
                        "exit {}, expected {exit}: {}",
                        run.exit, run.stderr
                    ));
                }
                let names = jobs.iter().map(|job| job.property).collect::<Vec<_>>();
                let shown = run.jobs.keys().map(String::as_str).collect::<Vec<_>>();
                let mut sorted = names.clone();
                sorted.sort_unstable();
                if shown != sorted {
                    differ(format!("jobs {shown:?}, expected {sorted:?}"));
                    continue;
                }
                for job in &jobs {
                    let (actual, step, fits) = &run.jobs[job.property];
                    let same = actual == job.actual
                        || (bounded && job.actual == "Holds" && actual == "BoundedHolds");
                    if !same {
                        differ(format!(
                            "{} is {actual}, expected {}",
                            job.property, job.actual
                        ));
                    }
                    if let Some(expected) = job.step
                        && step.as_deref() != Some(expected)
                    {
                        differ(format!(
                            "{}: last step {step:?}, expected {expected}",
                            job.property
                        ));
                    }
                    if let Some(expected) = job.fits
                        && !fits
                            .as_deref()
                            .is_some_and(|fits| fits.starts_with(expected))
                    {
                        differ(format!(
                            "{}: fits {fits:?}, expected {expected}",
                            job.property
                        ));
                    }
                }
            }
        }
    }
    differences
}

#[test]
fn an_assert_under_maps_is_a_job_on_native() {
    let differences = differences(&NATIVE);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn the_identity_mapping_gives_the_verdict_of_the_plain_instance() {
    let verdict = |case: &str| {
        let run = run(case, &NATIVE, &[]);
        run.jobs.get("c.not_two").map(|job| job.0.clone())
    };
    let plain = verdict("identity_plain");
    assert_eq!(plain.as_deref(), Some("Counterexample"));
    let same = verdict("identity") == plain
        && verdict("state_unchanged") == verdict("state_unchanged_plain");
    assert_eq!(same, READING == Reading::NoFittingValueBreaksIt);
    assert_eq!(
        verdict("require_after_assert_plain").as_deref(),
        Some("Counterexample")
    );
    assert_eq!(verdict("require_after_assert").as_deref(), Some("Holds"));
}

pub(super) fn refines_and_the_assert_differences(engine: &[&str]) -> Vec<String> {
    let blocks: [(&str, &str, &[u8]); 3] = [
        (
            "helper",
            "action relay(j: Int) {\n  choose k in set.of(j) { go(k) }\n}\n\nstep {\n  choose {\n    choose j in 1..2 { relay(j) }\n    next {}\n  }\n}\n",
            &[1, 2],
        ),
        (
            "state",
            "step {\n  choose {\n    choose k in set.of(n + 1, n + 2) { go(k) }\n    next {}\n  }\n}\n",
            &[1, 2],
        ),
        (
            "one",
            "step {\n  choose {\n    go(1)\n    next {}\n  }\n}\n",
            &[1],
        ),
    ];
    let mut differences = Vec::new();
    for (shape, block, calls) in blocks {
        for v in 1..=3u8 {
            let cell = format!(
                "pub state n: Int\n\ninit {{ n = 0 }}\n\npub action go(k: Int) {{\n  require n == 0\n  assert hits {{ k != {v} }}\n  next {{ n' = k }}\n}}\n\n{block}\nspec main {{}}\n"
            );
            let main = format!(
                "use cell\n\nstate x: Int\n\ninit {{ x = 0 }}\n\naction up {{\n  require x == 0\n  next {{ x' = {v} }}\n}}\n\ninst c = cell() maps {{ n = x }}\n\nstep {{\n  choose {{\n    up\n    next {{}}\n  }}\n}}\n\nspec main {{ refines c }}\n"
            );
            let case = format!("agree_{shape}_{v}");
            let folder = crate::support::test_folder("mapped_assert_jobs")
                .join(format!("{}-{case}", engine[1]));
            let _ = std::fs::remove_dir_all(&folder);
            std::fs::create_dir_all(&folder).unwrap();
            std::fs::write(folder.join("cell.tal"), cell).unwrap();
            std::fs::write(folder.join("main.tal"), main).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                .arg("check")
                .arg(folder.join("main.tal"))
                .args(engine)
                .args(["--json", "--timeout", "120"])
                .output()
                .unwrap();
            let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) else {
                differences.push(format!(
                    "{case}: no report: {}",
                    String::from_utf8_lossy(&output.stderr)
                ));
                continue;
            };
            let actual = |property: &str| {
                report["jobs"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .find(|job| job["property"] == property)
                    .and_then(|job| job["actual"].as_str())
                    .unwrap_or("no job")
                    .to_string()
            };
            let (refines, assert) = (actual("c"), actual("c.hits"));
            let called = calls.contains(&v);
            let refines_holds = matches!(refines.as_str(), "Holds" | "BoundedHolds");
            let assert_fails = assert == "Counterexample";
            if refines_holds != called || assert_fails != called {
                differences.push(format!(
                    "{case}: refines {refines}, assert {assert}; go({v}) is a call of the block: {called}"
                ));
            }
        }
    }
    differences
}

#[test]
fn refines_and_the_assert_read_the_same_calls_on_native() {
    let differences = refines_and_the_assert_differences(&NATIVE);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
