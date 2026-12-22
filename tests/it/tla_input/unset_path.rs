use super::*;

#[test]
fn unset_path_a_path_that_never_sets_a_variable_ends_in_unreachable() {
    let out = new_folder("unset-RefuseHalf");
    let tla = fixture("RefuseHalf.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    let text = std::fs::read_to_string(out.join("RefuseHalf.tal")).unwrap();
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        text.contains("require unreachable(\"RefuseHalf.tla:4:1: an action path that does not set y' (TLC stops: the successor state is not completely specified)\")"),
        "{text}"
    );
}

fn keeps_the_refusal(root: &str, cfg: &str) {
    let out = new_folder(&format!("unset-{cfg}"));
    let tla = fixture(&format!("unsetpath/{root}.tla"));
    let cfg_path = fixture(&format!("unsetpath/{cfg}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{cfg}: {stderr}");
    let expected = format!(
        "{}:10:1: not supported by talia import yet: an action path that does not set y' (TLC stops with an error there)",
        fixture("unsetpath/Unset.tla").display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

#[test]
fn unset_path_a_model_with_enabled_keeps_the_refusal() {
    keeps_the_refusal("UnsetEn", "UnsetEnabled");
}

#[test]
fn unset_path_spec_fairness_on_the_action_keeps_the_refusal() {
    keeps_the_refusal("UnsetSF", "UnsetSpecFair");
}

#[test]
fn unset_path_fairness_in_a_property_keeps_the_refusal() {
    keeps_the_refusal("UnsetPF", "UnsetPropFair");
}

#[test]
fn unset_path_a_path_of_the_step_formula_with_fairness_keeps_the_refusal() {
    let tla = fixture("unsetpath/UnsetStep.tla");
    let out = new_folder("unset-UnsetStep");
    let cfg = fixture("unsetpath/UnsetStep.cfg");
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
    let text = std::fs::read_to_string(out.join("UnsetStep.tal")).unwrap();
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        text.contains("an action path that does not set y' (TLC stops: the successor state is not completely specified)"),
        "{text}"
    );
    let out = new_folder("unset-UnsetStepFair");
    let cfg = fixture("unsetpath/UnsetStepFair.cfg");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    let expected = format!(
        "{}:9:23: not supported by talia import yet: an action path that does not set y' (TLC stops with an error there)",
        tla.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}
