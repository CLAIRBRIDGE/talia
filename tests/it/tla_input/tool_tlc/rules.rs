use super::*;

fn assert_refused_with(spec: &str, cfg: &str, place: &str, construct: &str) {
    let out = new_folder(&format!("{spec}-{cfg}"));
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
    assert_eq!(output.status.code(), Some(2), "{stderr}");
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

#[test]
fn rule_tr2_reads_a_process_set_of_two_kinds_and_agrees_with_tlc() {
    let tla = fixture("Tr2.tla");
    let out = new_folder("tr2");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    let expected = format!(
        "{}:11:27: ProcSet has the type Set(ProcSet), with type ProcSet = ProcSetProcs(Procs) | ProcSetInt(Int) by kind (rule TR2",
        tla.display()
    );
    assert!(stderr.contains(&expected), "{expected:?} in {stderr}");
    let text = std::fs::read_to_string(out.join("Tr2.tal")).unwrap();
    assert!(text.contains("pc[ProcSetInt(0)]"), "{text}");
    let _ = std::fs::remove_dir_all(&out);
    assert_refused_with(
        "Tr2",
        "Tr2Stop.cfg",
        "11:18",
        "one value has two kinds: a model value and an integer (typing class T2)",
    );
    assert_refused_with(
        "RefuseTr2Mixed",
        "RefuseTr2Mixed.cfg",
        "7:18",
        "one value has two kinds: a model value and an integer (typing class T2)",
    );
    if !tlc_available("rule_tr2_reads_a_process_set_of_two_kinds_and_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "Tr2",
        "Tr2.cfg",
        &[
            ("Count", "holds", Some(5)),
            ("Two", "holds", Some(5)),
            ("Lit", "holds", Some(5)),
            ("Keys", "holds", Some(5)),
            ("NotDone", "violated", None),
            ("deadlock", "holds", Some(5)),
        ],
    );
}

#[test]
fn a_function_parameter_whose_calls_give_its_domain_agrees_with_tlc() {
    assert_refused_with(
        "ParamDom",
        "ParamDomStop.cfg",
        "23:9",
        "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops",
    );
    if !tlc_available("a_function_parameter_whose_calls_give_its_domain_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ParamDom",
        "ParamDom.cfg",
        &[
            ("Bal", "holds", Some(2)),
            ("Both", "violated", None),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

#[test]
fn a_guarded_tuple_key_of_a_set_map_agrees_with_tlc() {
    assert_refused_with(
        "GuardKey",
        "GuardKeyStop.cfg",
        "30:14",
        "an argument of a recursive operator that can reach a place where TLC stops",
    );
    if !tlc_available("a_guarded_tuple_key_of_a_set_map_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "GuardKey",
        "GuardKey.cfg",
        &[
            ("Live", "holds", Some(16)),
            ("Some", "violated", None),
            ("deadlock", "holds", Some(16)),
        ],
    );
}

#[test]
fn a_bound_name_with_the_name_of_a_later_definition_agrees_with_tlc() {
    let choose = "CHOOSE with a condition that can reach a place where TLC stops";
    assert_refused_with("ShadowDom", "ShadowDomParam.cfg", "12:17", choose);
    assert_refused_with("ShadowDom", "ShadowDomBound.cfg", "12:17", choose);
    if !tlc_available("a_bound_name_with_the_name_of_a_later_definition_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ShadowDom",
        "ShadowDom.cfg",
        &[
            ("Small", "holds", Some(4)),
            ("Keys", "holds", Some(4)),
            ("deadlock", "holds", Some(4)),
        ],
    );
}

#[test]
fn an_option_inside_a_record_field_agrees_with_tlc() {
    let ty4 = "the model value NoVal is used as an integer (typing class T2, rule TY4)";
    assert_refused_with("RefuseRecOpt", "RefuseRecOpt.cfg", "7:10", ty4);
    assert_refused_with("RefuseRecOpt", "RefuseRecOptFact.cfg", "7:10", ty4);
    if !tlc_available("an_option_inside_a_record_field_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "RecOpt",
        "RecOpt.cfg",
        &[
            ("TypeOK", "holds", Some(18)),
            ("Got", "holds", Some(18)),
            ("deadlock", "holds", Some(18)),
        ],
    );
}
