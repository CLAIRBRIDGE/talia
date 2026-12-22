use super::forms15::{imported, refused};
use super::*;

#[test]
fn a_postcondition_is_accepted_with_a_warning_and_not_checked() {
    let stderr = imported("PostCond", "PostCond.cfg");
    let warning = format!(
        "warning: {}:4: the cfg names the POSTCONDITION Done.\n  TLC 1.7.4 does not know POSTCONDITION: it stops with an error on this cfg.\n  Talia did not check it.",
        fixture("PostCond.cfg").display()
    );
    assert!(stderr.contains(&warning), "{warning:?} in {stderr}");
    if !tlc_available("a_postcondition_is_accepted_with_a_warning_and_not_checked") {
        return;
    }
    assert_equal("PostCond", "PostCond.cfg", &[("Inv", "holds", Some(3))]);
}

#[test]
fn an_alias_is_dropped_with_a_warning() {
    let stderr = imported("AliasDrop", "AliasDrop.cfg");
    let warning = format!(
        "warning: {}:4: the cfg names the ALIAS Shown, which TLC uses only to print a trace; Talia dropped it.",
        fixture("AliasDrop.cfg").display()
    );
    assert!(stderr.contains(&warning), "{warning:?} in {stderr}");
    if !tlc_available("an_alias_is_dropped_with_a_warning") {
        return;
    }
    assert_equal("AliasDrop", "AliasDrop.cfg", &[("Inv", "holds", Some(3))]);
}

#[test]
fn action_constraints_agree_with_tlc() {
    if !tlc_available("action_constraints_agree_with_tlc") {
        return;
    }
    assert_equal(
        "ActCon",
        "ActCon.cfg",
        &[("Inv", "holds", Some(8)), ("deadlock", "holds", Some(8))],
    );
    assert_equal(
        "ActCon",
        "ActConAction.cfg",
        &[("Inv", "holds", Some(12)), ("deadlock", "holds", Some(12))],
    );
}

#[test]
fn a_state_constraint_and_a_view_agree_with_tlc() {
    if !tlc_available("a_state_constraint_and_a_view_agree_with_tlc") {
        return;
    }
    for cfg in ["CfgCons.cfg", "CfgView.cfg"] {
        assert_equal(
            "CfgCons",
            cfg,
            &[("Inv", "holds", Some(4)), ("deadlock", "holds", Some(4))],
        );
    }
}

#[test]
fn check_deadlock_false_agrees_with_tlc() {
    if !tlc_available("check_deadlock_false_agrees_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> =
        vec![("CenCfg8", vec![("Inv", "holds", Some(3))])];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}

fn imported_tal(spec: &str, cfg: &str) -> String {
    let out = new_folder(&format!("{spec}-{cfg}-tal"));
    let (tla, cfg) = (fixture(&format!("{spec}.tla")), fixture(cfg));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    text
}

fn assert_both_stop_at_start(spec: &str, cfg: &str, jobs: &[&str]) {
    let report = judge(spec, cfg);
    assert_eq!(report["judged"], false, "{spec} with {cfg}: {report:#}");
    let rows = report["rows"].as_array().unwrap();
    for job in jobs {
        let row = rows
            .iter()
            .find(|row| row["job"] == *job)
            .unwrap_or_else(|| panic!("{spec} with {cfg}: no row {job}: {report:#}"));
        let tlc = row["tlc"]["detail"].as_str().unwrap_or_default();
        assert!(
            row["tlc"]["verdict"] == "error"
                && tlc.contains("The configuration file substitutes constant C with non-constant"),
            "{spec} with {cfg}: {report:#}"
        );
        assert_eq!(
            row["native"]["verdict"], "error",
            "{spec} with {cfg}: {report:#}"
        );
    }
}

#[test]
fn a_substitution_that_nothing_reads_is_computed_at_the_start() {
    let kinds = ["Fun", "App", "Set", "Int", "Choose", "Rec"];
    for kind in kinds {
        let text = imported_tal("CfgUnread", &format!("CfgUnread{kind}.cfg"));
        assert!(text.contains("assume substitution_c {"), "{kind}: {text}");
    }
    let text = imported_tal("CfgUnread", "CfgUnreadOk.cfg");
    assert!(!text.contains("substitution_c"), "{text}");
    for cfg in ["CfgUnreadOp.cfg", "CfgUnreadDef.cfg"] {
        let text = imported_tal("CfgUnreadDef", cfg);
        assert!(!text.contains("assume"), "{cfg}: {text}");
    }
    if !tlc_available("a_substitution_that_nothing_reads_is_computed_at_the_start") {
        return;
    }
    for kind in kinds {
        let cfg = format!("CfgUnread{kind}.cfg");
        assert_both_stop_at_start("CfgUnread", &cfg, &["Inv", "deadlock"]);
    }
    let holds = [("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))];
    assert_equal("CfgUnread", "CfgUnreadOk.cfg", &holds);
    assert_equal("CfgUnreadDef", "CfgUnreadOp.cfg", &holds);
    assert_equal("CfgUnreadDef", "CfgUnreadDef.cfg", &holds);
}

#[test]
fn a_substitution_read_only_where_the_run_never_goes_is_computed_at_the_start() {
    let text = imported_tal("CfgUnreadRead", "CfgUnreadDead.cfg");
    assert!(text.contains("assume substitution_c {"), "{text}");
    if !tlc_available("a_substitution_read_only_where_the_run_never_goes_is_computed_at_the_start")
    {
        return;
    }
    assert_both_stop_at_start("CfgUnreadRead", "CfgUnreadRead.cfg", &["Inv", "deadlock"]);
    assert_both_stop_at_start(
        "CfgUnreadRead",
        "CfgUnreadDead.cfg",
        &["InvDead", "deadlock"],
    );
    assert_equal(
        "CfgUnreadRead",
        "CfgUnreadDeadOk.cfg",
        &[
            ("InvDead", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

#[test]
fn a_substitution_of_a_model_with_no_variable_is_computed_before_the_assumes() {
    let text = imported_tal("CfgUnreadConst", "CfgUnreadConst.cfg");
    let at = |what: &str| text.find(what).unwrap_or_else(|| panic!("{what}: {text}"));
    assert!(
        at("assume substitution_c {") < at("assume assumption_8 {"),
        "{text}"
    );
    if !tlc_available("a_substitution_of_a_model_with_no_variable_is_computed_before_the_assumes") {
        return;
    }
    assert_both_stop_at_start("CfgUnreadConst", "CfgUnreadConst.cfg", &["assumptions"]);
}

#[test]
fn a_scoped_substitution_of_a_name_that_is_not_a_definition_is_refused() {
    for (spec, cfg, name, module) in [
        ("CfgUnread", "CfgUnreadScope.cfg", "C", "CfgUnread"),
        ("CfgUnreadInst", "CfgUnreadInst.cfg", "K", "CfgUnreadM"),
    ] {
        refused(
            spec,
            cfg,
            &format!("{}:1:10", fixture(cfg).display()),
            &format!(
                "a cfg substitution scoped to {module} for {name}, which is not a definition of {module} (TLC 1.7.4 stops on this cfg)"
            ),
        );
    }
    if !tlc_available("a_scoped_substitution_of_a_name_that_is_not_a_definition_is_refused") {
        return;
    }
    assert_equal(
        "CfgUnreadInst",
        "CfgUnreadInstDef.cfg",
        &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
}

#[test]
fn a_scoped_substitution_of_a_definition_reaches_a_read_through_the_instance() {
    let text = imported_tal("CfgUnreadInst", "CfgUnreadInstRead.cfg");
    assert!(text.contains("two == 1"), "{text}");
    if !tlc_available("a_scoped_substitution_of_a_definition_reaches_a_read_through_the_instance") {
        return;
    }
    assert_equal(
        "CfgUnreadInst",
        "CfgUnreadInstRead.cfg",
        &[("InvBig", "violated", None), ("deadlock", "holds", Some(2))],
    );
}
