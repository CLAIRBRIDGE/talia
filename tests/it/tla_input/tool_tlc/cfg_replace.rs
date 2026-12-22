use super::*;

fn assert_refused_with(spec: &str, cfg: &str, place: &str, construct: &str) {
    let out = new_folder(&format!("{spec}-{cfg}"));
    let tla = fixture(&format!("{spec}.tla"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        fixture(cfg).to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{spec} with {cfg}: {stderr}");
    let expected = format!(
        "{}:{place}: not supported by talia import yet: {construct}",
        tla.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops";

#[test]
fn the_stop_check_reads_the_definition_that_the_cfg_substitution_gives() {
    for (spec, cfg, place, construct) in [
        ("ReplQuant", "ReplQuant.cfg", "10:18", QUANT),
        (
            "ReplWrite",
            "ReplWrite.cfg",
            "10:15",
            "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops",
        ),
        ("ReplForms", "ReplFormsConst.cfg", "14:23", QUANT),
        ("ReplForms", "ReplFormsNat.cfg", "15:21", QUANT),
        ("ReplForms", "ReplFormsParam.cfg", "16:23", QUANT),
        ("ReplFacts", "ReplFacts.cfg", "13:21", QUANT),
        ("ReplFacts", "ReplFactsArg.cfg", "14:23", QUANT),
        (
            "ReplInit",
            "ReplInit.cfg",
            "9:14",
            "a value written to a variable in Init before a later condition of Init, where the value can reach a place where TLC stops",
        ),
        (
            "ReplGuard",
            "ReplGuard.cfg",
            "8:14",
            "a \\/ or \\E in a condition of an action that TLC reads before every primed variable has a value, where a part after the first can reach a place where TLC stops",
        ),
    ] {
        assert_refused_with(spec, cfg, place, construct);
    }
}

#[test]
fn a_recursive_target_of_an_action_is_refused_at_the_call() {
    assert_refused_with(
        "ReplRecAction",
        "ReplRecAction.cfg",
        "9:9",
        "a recursive action (census OP5)",
    );
}

#[test]
fn rule_tr1_without_the_substitution_still_refuses_the_two_kinds() {
    assert_refused_with(
        "ReplTr1",
        "ReplTr1Plain.cfg",
        "5:10",
        "the model value NoVal is used as an integer (typing class T2, rule TY4)",
    );
}

#[test]
fn the_specs_without_the_substitution_keep_their_result() {
    if !tlc_available("the_specs_without_the_substitution_keep_their_result") {
        return;
    }
    assert_equal(
        "ReplQuant",
        "ReplQuantPlain.cfg",
        &[("Inv", "violated", None), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "ReplForms",
        "ReplFormsPlain.cfg",
        &[
            ("InvNat", "violated", None),
            ("InvParam", "violated", None),
            ("deadlock", "holds", Some(2)),
        ],
    );
    assert_equal(
        "ReplFacts",
        "ReplFactsPlain.cfg",
        &[
            ("TagAll", "holds", Some(2)),
            ("TagAllOf", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
    assert_equal(
        "ReplGuard",
        "ReplGuardPlain.cfg",
        &[("Small", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "ReplOpArg",
        "ReplOpArgPlain.cfg",
        &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "ReplComm",
        "ReplCommPlain.cfg",
        &[
            ("InvMax", "holds", Some(2)),
            ("InvSum", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
    assert_equal(
        "ReplEnabled",
        "ReplEnabledPlain.cfg",
        &[("CanUp", "holds", Some(4)), ("deadlock", "holds", Some(4))],
    );
    assert_equal(
        "ReplConstraint",
        "ReplConstraintPlain.cfg",
        &[("Small", "holds", Some(3))],
    );
    assert_both_stop("ReplWrite", "ReplWritePlain.cfg", &["Small", "deadlock"]);
    assert_both_stop("ReplInit", "ReplInitPlain.cfg", &["Small", "deadlock"]);
}

#[test]
fn the_emission_uses_the_target_of_a_cfg_substitution() {
    if !tlc_available("the_emission_uses_the_target_of_a_cfg_substitution") {
        return;
    }
    assert_equal(
        "ReplOpArg",
        "ReplOpArg.cfg",
        &[("Inv", "violated", None), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "ReplComm",
        "ReplComm.cfg",
        &[
            ("InvMax", "violated", None),
            ("InvSum", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
    assert_equal(
        "ReplComm",
        "ReplCommReach.cfg",
        &[
            ("InvMax", "holds", Some(2)),
            ("InvSum", "violated", None),
            ("deadlock", "holds", Some(2)),
        ],
    );
    assert_equal(
        "ReplEnabled",
        "ReplEnabled.cfg",
        &[("CanUp", "violated", None), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "ReplConstraint",
        "ReplConstraint.cfg",
        &[("Small", "holds", Some(1))],
    );
    assert_equal(
        "ReplSym",
        "ReplSym.cfg",
        &[("TypeOK", "holds", Some(3)), ("deadlock", "deadlock", None)],
    );
    assert_equal(
        "ReplTr1",
        "ReplTr1.cfg",
        &[
            ("TypeOK", "holds", Some(2)),
            ("Inv", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

#[test]
fn the_report_names_the_place_of_the_target_of_a_cfg_substitution() {
    let tla = fixture("ReplNames.tla");
    let cfg = fixture("ReplNames.cfg");
    let output = talia(&[
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--json",
        "--workers",
        "1",
    ]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    let small = report["tla_names"]
        .as_array()
        .expect("tla_names")
        .iter()
        .find(|name| name["tla"] == "Small")
        .unwrap_or_else(|| panic!("{report:#}"));
    assert_eq!(small["line"], 8, "{report:#}");
}
