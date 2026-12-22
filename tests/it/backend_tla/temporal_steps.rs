use crate::support;

use std::{
    collections::BTreeMap,
    process::{Command, Output},
    time::Duration,
};
use talia::{backend, check, explore, parser, symbolic, trace::Actual};

const FIXTURES: [&str; 3] = [
    "tests/fixtures/temporal_steps/counter.tal",
    "tests/fixtures/temporal_steps/serve.tal",
    "tests/fixtures/temporal_steps/symmetric.tal",
];

fn checked_file(path: &str) -> (check::Checked, backend::Compilation) {
    let source = std::fs::read_to_string(path).unwrap();
    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn diagnostic(property: &str) -> String {
    let source = format!(
        "state x: 0..2\nstate ready: Bool\ninit {{\n  x = 0\n  ready = False\n}}\naction inc {{\n  require x < 2\n  next {{ x' = x + 1 }}\n}}\naction serve(id: Int) {{ next {{ ready' = !ready }} }}\nstep {{\n  choose {{\n    inc\n    serve(0)\n  }}\n}}\n{property}\nspec main {{}}\n"
    );
    match check::check(parser::parse("steps.tal", &source).unwrap()) {
        Ok(_) => panic!("source unexpectedly checked: {property}"),
        Err(error) => error.message,
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn run(fixture: &str, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(fixture)
        .args(arguments)
        .output()
        .unwrap()
}

fn outcomes(output: &Output) -> BTreeMap<(String, String, String), (String, Option<u64>)> {
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                (
                    job["spec"].as_str().unwrap().to_string(),
                    job["scenario"].as_str().unwrap().to_string(),
                    job["property"].as_str().unwrap().to_string(),
                ),
                (
                    job["actual"].as_str().unwrap().to_string(),
                    job["states"].as_u64(),
                ),
            )
        })
        .collect()
}

#[test]
fn steps_outside_the_two_forms_are_located_errors() {
    let placement = check::TEMPORAL_STEP_PLACEMENT;
    assert_eq!(
        diagnostic("temporal t { eventually { x' > x } }"),
        placement
    );
    assert_eq!(diagnostic("temporal t { always { x' >= x } }"), placement);
    assert_eq!(diagnostic("temporal t { eventually { inc } }"), placement);
    assert_eq!(
        diagnostic("temporal t { always { ready => always { eventually { inc } } } }"),
        "always { eventually { ... } } over a step must be at the top of the temporal property, not inside always, eventually or a call"
    );
    assert_eq!(
        diagnostic("temporal t { eventually { ready && eventually { always { x' == x } } } }"),
        "eventually { always { ... } } over a step must be at the top of the temporal property, not inside always, eventually or a call"
    );
    assert_eq!(
        diagnostic("temporal a { always { eventually { inc } } }\ntemporal b { always { a } }"),
        "a reads a step, so it must be at the top of the temporal property, not inside always, eventually or a call"
    );
    assert_eq!(
        diagnostic("temporal t { always { eventually { serve } } }"),
        "action serve needs arguments in this temporal property"
    );
    assert_eq!(
        diagnostic("temporal t { always { eventually { inc && always { ready } } } }"),
        "temporal expression is not allowed in a state/pure expression"
    );
    assert_eq!(
        diagnostic("invariant i { serve }"),
        "action serve needs arguments in this step invariant"
    );
}

#[test]
fn enabled_inside_always_eventually_reads_a_state() {
    let source = "state x: 0..1\ninit { x = 0 }\naction inc {\n  require x < 1\n  next { x' = x + 1 }\n}\nstep { inc }\ntemporal stuck { always { eventually { !enabled inc } } }\nspec main {\n  allow Deadlock\n  fair inc\n}\n";
    let checked = check::check(parser::parse("enabled.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(!compilation.artifacts.source.contains("<><<"));
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "stuck")
        .unwrap();
    assert_eq!(job.actual, Actual::Holds, "{job:?}");
}

#[test]
fn steps_lower_to_the_two_forms_tlc_checks() {
    let (_, compilation) = checked_file(FIXTURES[0]);
    let module = &compilation.artifacts.source;
    assert!(module.contains("([]<><<"), "{module}");
    assert!(module.contains(">>_vars)"), "{module}");
    assert!(module.contains("(<>[]["), "{module}");
    assert!(module.contains("]_vars)"), "{module}");
    let apalache =
        backend::compile_apalache(&checked_file(FIXTURES[0]).0, "Model", Some(3)).unwrap();
    assert!(apalache.artifacts.source.contains("([]<><<"));
}

#[test]
fn native_outcomes_match_the_fixture_expectations() {
    for fixture in FIXTURES {
        let (checked, compilation) = checked_file(fixture);
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(!report.jobs.is_empty());
        for job in &report.jobs {
            assert!(
                job.matched,
                "{fixture}: {} [{}]: expected {}, got {:?}: {:?}",
                job.property, job.spec, job.expected, job.actual, job.error
            );
        }
    }
    let (checked, compilation) = checked_file(FIXTURES[2]);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for job in report
        .jobs
        .iter()
        .filter(|job| job.spec.starts_with("quotient"))
    {
        let plain = job.spec.replace("quotient", "plain");
        let twin = report
            .jobs
            .iter()
            .find(|candidate| candidate.spec == plain && candidate.property == job.property)
            .unwrap();
        assert_eq!(job.actual, twin.actual, "{}", job.property);
    }
}

#[test]
fn the_holds_only_because_of_line_names_the_meaning_of_fair() {
    let output = run(FIXTURES[1], &["--engine", "native"]);
    let report = text(&output);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("holds only because of fair serve (fair to each id separately), "),
        "{report}"
    );
    assert!(
        report.contains("holds only because of fair serve_any (fair to the action as a whole), "),
        "{report}"
    );
    assert!(
        report.contains("holds only because of fair serve(0) (fair to this one instance only), "),
        "{report}"
    );
    let json = run(FIXTURES[1], &["--engine", "native", "--json"]);
    let json_text = text(&json);
    assert!(json_text.contains("\"depends_on\":[{\"text\":\"fair serve\""));
    assert!(!json_text.contains("\"meaning\""), "{json_text}");
}

mod tool_apalache;
mod tool_tlc;
