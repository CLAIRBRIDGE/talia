use super::*;

pub(super) fn refused(spec: &str, cfg: &str, place: &str, construct: &str) {
    refused_with(
        spec,
        cfg,
        &format!("{place}: not supported by talia import yet: {construct}"),
    );
}

pub(super) fn refused_by_parser(spec: &str, cfg: &str, place: &str, message: &str) {
    refused_with(
        spec,
        cfg,
        &format!("{place}: not valid TLA+ (a check of TLC's parser SANY rejects it): {message}"),
    );
}

fn refused_with(spec: &str, cfg: &str, expected: &str) {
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
    assert!(
        stderr.contains(expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

pub(super) fn imported(spec: &str, cfg: &str) -> String {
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
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    let _ = std::fs::remove_dir_all(&out);
    stderr
}

pub(super) fn place(spec: &str, line_col: &str) -> String {
    format!("{}:{line_col}", fixture(&format!("{spec}.tla")).display())
}

#[test]
fn the_tlc_operators_colon_greater_and_double_at_agree_with_tlc() {
    refused(
        "TlcFcn",
        "TlcFcnSeq.cfg",
        &place("TlcFcn", "14:15"),
        "the TLC operator @@ on a sequence, a tuple or a record",
    );
    if !tlc_available("the_tlc_operators_colon_greater_and_double_at_agree_with_tlc") {
        return;
    }
    assert_equal(
        "TlcFcn",
        "TlcFcn.cfg",
        &[
            ("Small", "holds", Some(28)),
            ("Wins", "holds", Some(28)),
            ("Same", "holds", Some(28)),
        ],
    );
}

#[test]
fn an_svg_ioutils_or_randomization_use_that_nothing_reaches_is_left_out_with_a_note() {
    let stderr = imported("JavaOut", "JavaOut.cfg");
    for name in ["Picture", "Frame", "Dump", "Drawn", "Rnd"] {
        let note = format!("{name} uses ");
        assert!(stderr.contains(&note), "{note:?} in {stderr}");
    }
    assert!(stderr.contains("so the import leaves it out"), "{stderr}");
    refused(
        "JavaOut",
        "JavaOutReached.cfg",
        &place("JavaOut", "9:12"),
        "Circle of the module SVG: the module exists only as Java code in TLC (census V3)",
    );
    let stderr = imported("JavaOut", "JavaOutAlias.cfg");
    assert!(stderr.contains("the cfg names the ALIAS Frame"), "{stderr}");
    if !tlc_available(
        "an_svg_ioutils_or_randomization_use_that_nothing_reaches_is_left_out_with_a_note",
    ) {
        return;
    }
    assert_equal(
        "JavaOut",
        "JavaOut.cfg",
        &[("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
}

#[test]
fn a_cfg_value_scoped_to_an_instanced_module_agrees_with_tlc() {
    refused(
        "ScopedVal",
        "ScopedValNot.cfg",
        &format!("{}:5:3", fixture("ScopedValNot.cfg").display()),
        "a cfg value scoped to ScopedValX, which the spec does not instance",
    );
    if !tlc_available("a_cfg_value_scoped_to_an_instanced_module_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ScopedVal",
        "ScopedVal.cfg",
        &[("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
}

#[test]
fn an_instance_inside_let_agrees_with_tlc() {
    refused(
        "LetInst",
        "LetInstWith.cfg",
        &place("LetInst", "10:17"),
        "LET with INSTANCE whose substitution reads the local name k",
    );
    if !tlc_available("an_instance_inside_let_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "LetInst",
        "LetInst.cfg",
        &[("Inv", "holds", Some(5)), ("deadlock", "holds", Some(5))],
    );
}

#[test]
fn a_module_inside_a_module_that_no_instance_reaches_agrees_with_tlc() {
    refused(
        "ModNestInst",
        "ModNestInst.cfg",
        &place("ModNestInst", "12:1"),
        "INSTANCE Inner: a module inside a module",
    );
    if !tlc_available("a_module_inside_a_module_that_no_instance_reaches_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ModNest",
        "ModNest.cfg",
        &[("Inv", "holds", Some(4)), ("deadlock", "holds", Some(4))],
    );
}

#[test]
fn a_recursive_definition_inside_let_agrees_with_tlc() {
    let stderr = imported("LetRec", "LetRec.cfg");
    assert!(
        stderr.contains("the recursion of Bits!B decreases its parameter m"),
        "{stderr}"
    );
    refused(
        "LetRec",
        "LetRecMut.cfg",
        &place("LetRec", "13:15"),
        "mutual recursion inside LET (census OP7)",
    );
    if !tlc_available("a_recursive_definition_inside_let_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "LetRec",
        "LetRec.cfg",
        &[("Inv", "holds", Some(6)), ("deadlock", "holds", Some(6))],
    );
}

#[test]
fn a_member_test_of_a_filter_over_nat_agrees_with_tlc() {
    if !tlc_available("a_member_test_of_a_filter_over_nat_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "FilterNat",
        "FilterNat.cfg",
        &[
            ("Pos", "holds", Some(3)),
            ("Odd", "holds", Some(3)),
            ("deadlock", "holds", Some(3)),
        ],
    );
}

#[test]
fn the_assume_of_an_instanced_module_is_not_checked_as_on_tlc() {
    if !tlc_available("the_assume_of_an_instanced_module_is_not_checked_as_on_tlc") {
        return;
    }
    for (cfg, property) in [("InstAssume.cfg", "Inv"), ("InstAssumeName.cfg", "InvName")] {
        assert_equal(
            "InstAssume",
            cfg,
            &[(property, "holds", Some(1)), ("deadlock", "holds", Some(1))],
        );
    }
}

#[test]
fn the_assume_of_an_extended_module_is_still_checked() {
    let stderr = imported("InstAssume", "InstAssume.cfg");
    let warning = format!(
        "warning: {}:2: this ASSUME of the module InstAssumeM enters the spec through an INSTANCE.",
        fixture("InstAssumeM.tla").display()
    );
    assert!(stderr.contains(&warning), "{warning:?} in {stderr}");
    if !tlc_available("the_assume_of_an_extended_module_is_still_checked") {
        return;
    }
    let report = judge("ExtAssume", "ExtAssume.cfg");
    assert_eq!(report["equal"], true, "{report:#}");
    assert_eq!(
        report["rows"][0]["tlc"]["verdict"], "violated",
        "{report:#}"
    );
}

#[test]
fn an_annotation_of_a_module_instanced_with_the_same_names_agrees_with_tlc() {
    refused(
        "AnnotInstNamed",
        "AnnotInstNamed.cfg",
        &place("AnnotInstM", "3:12"),
        "a @talia annotation in a module instanced with a name",
    );
    if !tlc_available("an_annotation_of_a_module_instanced_with_the_same_names_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "AnnotInst",
        "AnnotInst.cfg",
        &[("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
}
