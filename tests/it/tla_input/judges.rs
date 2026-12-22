use super::*;

fn tlc_available(test: &str) -> bool {
    !crate::support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

fn judge(spec: &str, cfg: &str) -> serde_json::Value {
    let tla = fixture(&format!("{spec}.tla"));
    let cfg = fixture(cfg);
    let output = talia(&[
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--engine",
        "parity",
        "--json",
        "--workers",
        "1",
        "--timeout",
        "120",
    ]);
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{spec}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    super::trace_replay::replay(&tla, &cfg, &report);
    report
}

fn import(spec: &str, label: &str) -> (String, String) {
    let out = new_folder(label);
    let tla = fixture(&format!("{spec}.tla"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{stderr}");
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    (text, stderr)
}

fn verdicts(report: &serde_json::Value) -> Vec<(String, String, String)> {
    report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["job"].as_str().unwrap().to_string(),
                row["tlc"]["verdict"].as_str().unwrap().to_string(),
                row["native"]["verdict"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn row(job: &str, tlc: &str, native: &str) -> (String, String, String) {
    (job.into(), tlc.into(), native.into())
}

#[test]
fn a_model_with_no_variable_imports_with_one_placeholder_state() {
    let (text, stderr) = import("ConstAssume", "const");
    for line in ["state placeholder: Bool", "assume named", "next {}"] {
        assert!(text.contains(line), "{line:?} not in\n{text}");
    }
    assert!(
        stderr.contains("counts 1 state where TLC counts 0"),
        "{stderr}"
    );
    assert_eq!(
        stderr.matches("does not print their text").count(),
        1,
        "{stderr}"
    );
}

#[test]
fn a_step_over_an_empty_constant_set_gets_a_guard_and_a_warning() {
    let (text, stderr) = import("EmptyStep", "empty");
    assert_eq!(text.matches("require clients != {}").count(), 1, "{text}");
    assert_eq!(text.matches("Delete this line").count(), 1, "{text}");
    assert!(
        stderr.contains("EmptyStep.tla:8: the set of this step is empty"),
        "{stderr}"
    );
    let import_lines = crate::support::without_gate(&stderr);
    assert_eq!(import_lines.matches("warning:").count(), 1, "{stderr}");
}

#[test]
fn a_second_module_in_one_file_warns_in_text_and_json() {
    let (_, stderr) = import("LaterMods", "later-warn");
    assert!(
        stderr
            .contains("LaterMods.tla:12: this file contains a second module, \"LaterModsLimit\".")
            && stderr.contains("TLC 1.7.4 stops with an error on a file with two modules.")
            && stderr.contains("Talia imported \"LaterModsLimit\" and checked the spec with it."),
        "{stderr}"
    );
    let tla = fixture("LaterMods.tla");
    let output = talia(&["check", tla.to_str().unwrap(), "--json"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let warnings = report["warnings"].as_array().unwrap();
    assert!(
        warnings
            .iter()
            .any(|warning| warning["kind"] == "tla_import" && warning["source"]["line"] == 12),
        "{report:#}"
    );
    let (_, stderr) = import("LaterModsClash", "clash");
    let import_lines = crate::support::without_gate(&stderr);
    assert!(!import_lines.contains("warning:"), "{stderr}");
}

#[test]
fn a_recursion_gets_its_measure_from_the_text_or_a_comment() {
    let (text, stderr) = import("Measure", "measure");
    for line in ["decreases m", "decreases hi - lo", "decreases b"] {
        assert!(text.contains(line), "{line:?} not in\n{text}");
    }
    assert!(
        stderr.contains("the recursion of Bits decreases its parameter m"),
        "{stderr}"
    );
    assert!(
        stderr.contains("calls itself on a value of a range below b"),
        "{stderr}"
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn the_assumes_of_a_model_with_no_variable_agree_with_tlc() {
        if !tlc_available("the_assumes_of_a_model_with_no_variable_agree_with_tlc") {
            return;
        }
        let report = judge("ConstAssume", "ConstAssume.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(verdicts(&report), [row("assumptions", "holds", "holds")]);
        let report = judge("ConstAssumeFalse", "ConstAssumeFalse.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(
            verdicts(&report),
            [row("assumptions", "violated", "violated")]
        );
        let detail = report["rows"][0]["native"]["detail"].as_str().unwrap();
        assert!(detail.starts_with("ASSUME at line 6:"), "{report:#}");
    }

    #[test]
    fn a_step_over_an_empty_constant_set_agrees_with_tlc() {
        if !tlc_available("a_step_over_an_empty_constant_set_agrees_with_tlc") {
            return;
        }
        let report = judge("EmptyStep", "EmptyStep.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(report["rows"][0]["tlc"]["states"], 4, "{report:#}");
        assert_eq!(report["judge"], "TLC 1.7.4", "{report:#}");
    }

    #[test]
    fn recursions_with_a_measure_agree_with_tlc() {
        if !tlc_available("recursions_with_a_measure_agree_with_tlc") {
            return;
        }
        let report = judge("Measure", "Measure.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(
            verdicts(&report),
            [
                row("Reach", "holds", "holds"),
                row("Ones", "holds", "holds"),
                row("Span", "holds", "holds"),
                row("Small", "violated", "violated"),
                row("deadlock", "deadlock", "deadlock"),
            ]
        );
    }

    #[test]
    fn a_second_module_in_one_file_is_judged_by_the_pinned_build() {
        let pinned = std::env::var_os("TALIA_TLC_PINNED").is_some();
        if !tlc_available("a_second_module_in_one_file_is_judged_by_the_pinned_build")
            || crate::support::skip_without(
                "the pinned 1.8 build of TLC (TALIA_TLC_PINNED)",
                pinned,
                "a_second_module_in_one_file_is_judged_by_the_pinned_build",
            )
        {
            return;
        }
        let report = judge("LaterMods", "LaterMods.cfg");
        assert_eq!(report["judge"], "the pinned 1.8 build", "{report:#}");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(
            report["warnings"].as_array().unwrap().len(),
            3,
            "{report:#}"
        );
        assert_eq!(
            report["warnings"][0]["kind"], "experimental_tla_import",
            "{report:#}"
        );
        let report = judge("LaterModsClash", "LaterModsClash.cfg");
        assert_eq!(report["judge"], "TLC 1.7.4", "{report:#}");
        assert_eq!(report["equal"], true, "{report:#}");
    }

    #[test]
    fn a_fairness_group_of_plain_choices_takes_their_place_in_next() {
        let (text, _) = import("FairReplace", "replace");
        assert!(text.contains("step {\n  next_\n}"), "{text}");
        let next = text.split("action next_ {").nth(1).unwrap_or_default();
        let next = next.split("\n}").next().unwrap_or_default();
        assert!(
            !next
                .lines()
                .any(|line| line.trim() == "a" || line.trim() == "b"),
            "{text}"
        );
        assert!(next.lines().any(|line| line.trim() == "c"), "{text}");
        if !tlc_available("a_fairness_group_of_plain_choices_takes_their_place_in_next") {
            return;
        }
        let report = judge("FairReplace", "FairReplace.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(
            verdicts(&report),
            [
                row("Reaches", "holds", "holds"),
                row("Loops", "violated", "violated"),
                row("deadlock", "holds", "holds"),
            ]
        );
    }
}
