use super::*;

pub(super) const STEP_ERROR: &str = "tests/fixtures/liveness/step_error.tal";
pub(super) const STEP_ERROR_STOPPED: &str = "tests/fixtures/liveness/step_error_stopped.tal";
pub(super) const STEP_NO_CHANGE: &str = "tests/fixtures/liveness/step_no_change.tal";
pub(super) const STEP_ERROR_CAUSE: &str =
    "step_error.tal:18:46: division requires a positive divisor";

pub(super) fn step_jobs(
    model: &str,
    arguments: &[&str],
    environment: &[(&str, &str)],
) -> (String, std::collections::BTreeMap<String, (String, String)>) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--json", "--timeout", "60"])
        .args(arguments)
        .envs(environment.iter().copied())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) else {
        return (text, Default::default());
    };
    let jobs = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                (
                    job["actual"].as_str().unwrap().to_string(),
                    job["error"].as_str().unwrap_or_default().to_string(),
                ),
            )
        })
        .collect();
    (text, jobs)
}

const NATIVE_RUNS: [(&[&str], &[(&str, &str)]); 3] = [
    (&["--engine", "native"], &[]),
    (&["--engine", "native", "--deterministic"], &[]),
    (
        &["--engine", "native", "--workers", "1"],
        &[("TALIA_CHECK_LIVENESS_ATOMS", "1")],
    ),
];

#[test]
fn liveness_step_atom_error_names_its_cause_and_place() {
    for (arguments, environment) in NATIVE_RUNS {
        let (text, jobs) = step_jobs(STEP_ERROR, arguments, environment);
        let (actual, error) = &jobs["later"];
        assert_eq!(actual, "ToolError", "{arguments:?}: {text}");
        assert!(error.contains(STEP_ERROR_CAUSE), "{arguments:?}: {text}");
        assert!(
            !error.contains("liveness step atoms"),
            "{arguments:?}: {text}"
        );
    }
}

#[test]
fn liveness_step_atom_is_not_read_into_a_stopped_state() {
    for (arguments, environment) in NATIVE_RUNS {
        let (text, jobs) = step_jobs(STEP_ERROR_STOPPED, arguments, environment);
        assert_eq!(jobs["settles"].0, "Holds", "{arguments:?}: {text}");
    }
}

#[test]
fn liveness_step_atom_is_not_read_on_a_step_that_changes_no_state() {
    for (arguments, environment) in NATIVE_RUNS {
        let (text, jobs) = step_jobs(STEP_NO_CHANGE, arguments, environment);
        for (property, expected) in [
            ("box_reads", "Holds"),
            ("angle_reads", "Counterexample"),
            ("box_false", "Holds"),
            ("angle_true", "Counterexample"),
        ] {
            assert_eq!(
                jobs[property].0, expected,
                "{property} {arguments:?}: {text}"
            );
        }
    }
}
