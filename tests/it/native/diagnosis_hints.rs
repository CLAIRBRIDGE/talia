use std::collections::BTreeMap;
use std::process::Command;
use talia::{
    backend, check, explore, modules,
    trace::{Actual, Diagnosis, NO_CHANGE_PATTERN},
};

mod step_guard;
mod tool_tlc;

fn temporal_job(source: &str) -> (Actual, Option<Diagnosis>) {
    let provider = modules::FileMapProvider::new(BTreeMap::from([(
        "model.tal".to_string(),
        source.to_string(),
    )]))
    .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .into_iter()
        .find(|job| job.kind == "temporal")
        .expect("a temporal job");
    (job.actual, job.diagnosis)
}

fn counter(fairness: &str) -> String {
    format!(
        "state x: Int\nstate y: Int\ninit {{\n  x = 0\n  y = 0\n}}\naction inc {{\n  require x < 2\n  next {{ x' = x + 1 }}\n}}\naction once {{\n  require y == 0\n  next {{ y' = 1 }}\n}}\nstep {{\n  choose {{\n    inc\n    once\n  }}\n}}\ntemporal ends {{ eventually {{ x == 2 }} }}\nspec main {{\n{fairness}  allow Deadlock\n}}\n"
    )
}

fn with_reset(fairness: &str) -> String {
    format!(
        "state n: Int\ninit {{ n = 0 }}\naction inc {{\n  require n < 2\n  next {{ n' = n + 1 }}\n}}\naction reset {{\n  next {{ n' = 5 }}\n}}\nstep {{\n  choose {{\n    inc\n    reset\n  }}\n}}\ntemporal ends {{ eventually {{ n == 2 }} }}\nspec main {{\n{fairness}  allow Deadlock\n}}\n"
    )
}

fn toggles(fairness: &str) -> String {
    format!(
        "state open: Bool\nstate taken: Bool\ninit {{\n  open = False\n  taken = False\n}}\naction take {{\n  require open && !taken\n  next {{ taken' = True }}\n}}\naction toggle {{\n  next {{ open' = !open }}\n}}\nstep {{\n  choose {{\n    take\n    toggle\n  }}\n}}\ntemporal eventually_taken {{ eventually {{ taken }} }}\nspec main {{\n{fairness}}}\n"
    )
}

#[test]
fn no_fairness_hint_is_true() {
    let (actual, diagnosis) = temporal_job(&counter(""));
    assert_eq!(actual, Actual::Counterexample);
    assert_eq!(diagnosis.unwrap().kind, "no_fairness_stuttering:main");
    assert_eq!(temporal_job(&counter("  fair inc\n")).0, Actual::Holds);
}

#[test]
fn weak_fairness_hint_is_true() {
    let (actual, diagnosis) = temporal_job(&counter("  fair once\n"));
    assert_eq!(actual, Actual::Counterexample);
    let diagnosis = diagnosis.unwrap();
    assert_eq!(diagnosis.kind, "fairness_gap");
    let [action] = diagnosis.actions.as_slice() else {
        panic!("{diagnosis:?}");
    };
    assert_eq!(action.name, "inc");
    assert_eq!(action.enabled_pattern, "continuous");
    assert_eq!(action.suggested_fairness, "fair inc");
    assert!(!action.env);
    let (actual, _) = temporal_job(&counter("  fair once\n  fair inc\n"));
    assert_eq!(actual, Actual::Holds);
}

#[test]
fn strong_fairness_hint_is_true_beside_a_weak_clause() {
    let (actual, diagnosis) = temporal_job(&toggles("  fair toggle\n  fair take\n"));
    assert_eq!(actual, Actual::Counterexample);
    let diagnosis = diagnosis.unwrap();
    assert_eq!(diagnosis.kind, "fairness_gap");
    let [action] = diagnosis.actions.as_slice() else {
        panic!("{diagnosis:?}");
    };
    assert_eq!(action.name, "take");
    assert_eq!(action.enabled_pattern, "intermittent");
    assert_eq!(action.suggested_fairness, "strong fair take");
    let (actual, _) = temporal_job(&toggles("  fair toggle\n  strong fair take\n"));
    assert_eq!(actual, Actual::Holds);
}

#[test]
fn environment_action_is_marked() {
    let source = counter("  fair once\n").replace("action inc", "env action inc");
    let (actual, diagnosis) = temporal_job(&source);
    assert_eq!(actual, Actual::Counterexample);
    let diagnosis = diagnosis.unwrap();
    let [action] = diagnosis.actions.as_slice() else {
        panic!("{diagnosis:?}");
    };
    assert!(action.env && action.name == "inc", "{action:?}");
}

#[test]
fn deadlock_like_end_is_true() {
    let source = counter("  fair inc\n  fair once\n")
        .replace("require x < 2", "require x < 1")
        .replace("require y == 0", "require y == 0 && x == 0");
    let (actual, diagnosis) = temporal_job(&source);
    assert_eq!(actual, Actual::Counterexample);
    assert_eq!(diagnosis.unwrap().kind, "deadlock_like_end");
}

#[test]
fn a_loop_that_takes_each_enabled_action_names_no_action() {
    let source = toggles("  fair toggle\n")
        .replace("require open && !taken", "require open && taken")
        .replace("eventually { taken }", "eventually { always { open } }");
    let (actual, diagnosis) = temporal_job(&source);
    assert_eq!(actual, Actual::Counterexample);
    let diagnosis = diagnosis.unwrap();
    assert_eq!(diagnosis.kind, "no_fairness_gap");
    assert!(diagnosis.actions.is_empty(), "{diagnosis:?}");
    assert_eq!(diagnosis.loop_actions, vec!["toggle".to_string()]);
}

#[test]
fn a_step_that_changes_no_state_gets_no_fairness_hint() {
    for fairness in ["  fair inc\n", "  fair inc\n  fair reset\n"] {
        let (actual, diagnosis) = temporal_job(&with_reset(fairness));
        assert_eq!(actual, Actual::Counterexample, "{fairness}");
        let diagnosis = diagnosis.unwrap();
        assert_eq!(diagnosis.kind, "no_fairness_gap", "{fairness}");
        let [action] = diagnosis.actions.as_slice() else {
            panic!("{diagnosis:?}");
        };
        assert_eq!(action.name, "reset");
        assert_eq!(action.enabled_pattern, NO_CHANGE_PATTERN);
        assert_eq!(action.suggested_fairness, "");
    }
}

#[test]
fn the_report_says_that_the_step_changes_no_state() {
    let directory =
        std::env::temp_dir().join(format!("talia-diagnosis-hints-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let model = directory.join("model.tal");
    std::fs::write(&model, with_reset("  fair inc\n  fair reset\n")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(&model)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&directory);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.contains(
            "reset is enabled from step 1, but its step changes no state there; fairness does not count such a step, so no fairness on reset rules this run out"
        ),
        "{text}"
    );
    assert!(!text.contains("would rule this run out"), "{text}");
}
