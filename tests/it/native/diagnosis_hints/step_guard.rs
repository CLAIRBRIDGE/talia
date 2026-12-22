use super::*;
use talia::trace::STEP_CANNOT_TAKE_PATTERN;

const FIXTURES: &str = "tests/fixtures/liveness/step_guard";
const OUTER_GUARD_PLAIN: &str = "tests/fixtures/fair_matrix/outer_guard_plain/model.tal";

pub(super) const GUARDED_IDLE: &str = "idle is enabled from step 2, but its step changes no state there; fairness does not count such a step, so no fairness on idle rules this run out";
pub(super) const GUARDED_A: &str = "a is enabled by its own guard from step 2, but the step cannot take a there (a guard on the way to a is false); fair a counts only steps that the step can take, so it does not rule this run out";

pub(super) fn diagnosis_lines(path: &str, arguments: &[&str]) -> (Vec<String>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(path)
        .args(arguments)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    let lines = text
        .lines()
        .filter_map(|line| line.strip_prefix("  diagnosis: "))
        .map(str::to_string)
        .collect();
    (lines, text)
}

fn fixture(name: &str) -> String {
    format!("{FIXTURES}/{name}")
}

#[test]
fn a_fair_action_that_the_step_cannot_take_is_named() {
    let (lines, text) = diagnosis_lines(&fixture("guarded.tal"), &[]);
    assert_eq!(lines, [GUARDED_IDLE, GUARDED_A], "{text}");
}

#[test]
fn a_guard_on_the_path_is_named_beside_the_intermittent_hint() {
    let (lines, text) = diagnosis_lines(OUTER_GUARD_PLAIN, &[]);
    assert_eq!(
        lines,
        [
            "the repeating loop takes flip",
            "t is enabled infinitely often but not continuously and never happens; only strong fair t would rule this run out",
            "t is enabled by its own guard at step 0, but the step cannot take t there (a guard on the way to t is false); fair t counts only steps that the step can take, so it does not rule this run out",
        ],
        "{text}"
    );
}

#[test]
fn the_neighbours_hold_with_no_diagnosis() {
    for source in [
        include_str!("../../../fixtures/liveness/step_guard/bare.tal"),
        include_str!("../../../fixtures/liveness/step_guard/same.tal"),
    ] {
        let (actual, diagnosis) = temporal_job(source);
        assert_eq!(actual, Actual::Holds, "{source}");
        assert_eq!(diagnosis, None, "{source}");
    }
}

#[test]
fn a_step_with_the_same_effect_takes_the_action() {
    let (lines, text) = diagnosis_lines(&fixture("same_effect.tal"), &[]);
    assert_eq!(
        lines,
        [
            "the repeating loop takes flip",
            "other is enabled infinitely often but not continuously and never happens; only strong fair other would rule this run out",
        ],
        "{text}"
    );
}

#[test]
fn a_family_names_only_the_instances_with_the_fact() {
    let (lines, text) = diagnosis_lines(&fixture("family.tal"), &[]);
    let named = |k: u8| {
        format!(
            "t({k}) is enabled by its own guard from step 1, but the step cannot take t({k}) there (a guard on the way to t({k}) is false); fair t counts only steps that the step can take, so it does not rule this run out"
        )
    };
    assert_eq!(
        lines,
        [
            "idle is enabled from step 1, but its step changes no state there; fairness does not count such a step, so no fairness on idle rules this run out".to_string(),
            named(2),
            named(3),
        ],
        "{text}"
    );
}

#[test]
fn a_diagnosis_without_the_fact_keeps_its_text() {
    let (lines, text) = diagnosis_lines("tests/fixtures/contracts/strong_fairness.tal", &[]);
    assert_eq!(
        lines,
        ["toggle stays enabled from step 0 and never happens; fair toggle would rule this run out"],
        "{text}"
    );
    let directory =
        std::env::temp_dir().join(format!("talia-step-guard-hint-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let model = directory.join("model.tal");
    std::fs::write(&model, with_reset("  fair inc\n  fair reset\n")).unwrap();
    let (lines, text) = diagnosis_lines(model.to_str().unwrap(), &[]);
    let _ = std::fs::remove_dir_all(&directory);
    assert_eq!(
        lines,
        [
            "reset is enabled from step 1, but its step changes no state there; fairness does not count such a step, so no fairness on reset rules this run out"
        ],
        "{text}"
    );
}

#[test]
fn the_json_report_has_the_pattern() {
    assert_eq!(STEP_CANNOT_TAKE_PATTERN, "step_cannot_take");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", &fixture("guarded.tal"), "--json"])
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "live")
        .unwrap();
    assert_eq!(job["actual"], "Counterexample", "{report}");
    assert_eq!(job["diagnosis"]["kind"], "no_fairness_gap", "{report}");
    let actions = job["diagnosis"]["actions"].as_array().unwrap();
    let patterns = actions
        .iter()
        .map(|action| {
            (
                action["name"].as_str().unwrap(),
                action["enabled_pattern"].as_str().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        patterns,
        [("idle", "no_change"), ("a", STEP_CANNOT_TAKE_PATTERN)],
        "{report}"
    );
    assert_eq!(actions[1]["from_step"], 2, "{report}");
    assert_eq!(actions[1]["suggested_fairness"], "", "{report}");
    assert_eq!(actions[1]["arguments"], serde_json::json!([]), "{report}");
    assert_eq!(actions[1]["clause"], "fair a", "{report}");
    assert!(actions[0].get("clause").is_none(), "{report}");
    assert_eq!(actions[1]["step_calls"], true, "{report}");
    assert_eq!(actions[1]["own_guard"], true, "{report}");
    assert!(actions[0].get("step_calls").is_none(), "{report}");
}

#[test]
fn a_step_that_never_calls_the_action_gets_its_own_reason() {
    let (lines, text) = diagnosis_lines(&fixture("nocall.tal"), &[]);
    assert_eq!(
        lines,
        [
            GUARDED_IDLE,
            "a is enabled by its own guard from step 2, but the step cannot take a there (the step never calls a); fair a counts only steps that the step can take, so it does not rule this run out",
        ],
        "{text}"
    );
}

#[test]
fn a_strong_clause_is_named_when_no_loop_state_lets_the_step_take_it() {
    let (lines, text) = diagnosis_lines(&fixture("strong.tal"), &[]);
    assert_eq!(
        lines,
        [
            GUARDED_IDLE,
            "a is enabled by its own guard from step 2, but the step cannot take a there (a guard on the way to a is false); strong fair a counts only steps that the step can take, so it does not rule this run out",
        ],
        "{text}"
    );
}

#[test]
fn an_action_with_no_require_is_enabled_without_a_guard() {
    let (lines, text) = diagnosis_lines(&fixture("noguard.tal"), &[]);
    assert_eq!(
        lines,
        [
            GUARDED_IDLE,
            "a is enabled from step 2, but the step cannot take a there (a guard on the way to a is false); fair a counts only steps that the step can take, so it does not rule this run out",
        ],
        "{text}"
    );
}

#[test]
fn a_loop_that_takes_the_action_gets_no_line() {
    let (lines, text) = diagnosis_lines(&fixture("loop_takes.tal"), &[]);
    assert!(text.contains("got Counterexample"), "{text}");
    assert!(
        lines
            .iter()
            .any(|line| line.starts_with("the repeating loop takes")),
        "{text}"
    );
    assert!(
        !lines.iter().any(|line| line.contains("cannot take")),
        "{text}"
    );
}

#[test]
fn an_action_that_fails_alone_gets_no_line() {
    let (lines, text) = diagnosis_lines(&fixture("eval_fails.tal"), &[]);
    assert!(text.contains("got Counterexample"), "{text}");
    assert_eq!(lines, [GUARDED_IDLE], "{text}");
}
