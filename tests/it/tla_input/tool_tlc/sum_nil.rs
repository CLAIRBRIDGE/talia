use super::*;

#[test]
fn a_sum_by_kind_whose_payloads_are_a_list_and_a_tuple_is_refused() {
    assert_refused(
        "SumSeqTuple",
        "SumSeqTuple.tla:8:16",
        "the type declaration T: the constructors L and P both hold functions of TLA+",
    );
}

#[test]
fn a_checked_read_on_a_side_of_cup_is_refused() {
    assert_refused(
        "SumNilLazy",
        "SumNilLazy.tla:11:40",
        "a value of a declared sum or Option read as a set at a side of \\cup, where TLC evaluates the set lazily and may not stop",
    );
}

#[test]
fn a_fieldless_constructor_and_set_reads_of_a_sum_agree_with_tlc() {
    if !tlc_available("a_fieldless_constructor_and_set_reads_of_a_sum_agree_with_tlc") {
        return;
    }
    assert_equal(
        "SumNilSet",
        "SumNilSet.cfg",
        &[
            ("NotEmpty", "violated", None),
            ("Other", "holds", Some(9)),
            ("deadlock", "deadlock", None),
        ],
    );
    refused_with(
        "SumNilSet",
        "SumNilSetStop",
        "SumNilSet.tla:23:25",
        &lazy("the left side of \\"),
    );
}

fn lazy(side: &str) -> String {
    format!(
        "a value of a declared sum or Option read as a set at {side}, where TLC evaluates the set lazily and may not stop"
    )
}

#[test]
fn choose_over_the_enum_of_a_cfg_substitution_agrees_with_tlc() {
    if !tlc_available("choose_over_the_enum_of_a_cfg_substitution_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SumSubstChoose",
        "SumSubstChoose.cfg",
        &[
            ("NotP1", "violated", None),
            ("NotP3", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

fn refused_with(spec: &str, cfg: &str, place: &str, text: &str) {
    let out = new_folder(cfg);
    let (tla, cfg_path) = (
        fixture(&format!("{spec}.tla")),
        fixture(&format!("{cfg}.cfg")),
    );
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
    let expected = format!("{place}: not supported by talia import yet: {text}");
    assert!(
        stderr.contains(&expected),
        "{cfg}: expected {expected:?} in {stderr}"
    );
}

#[test]
fn a_domain_out_of_scope_or_a_primed_read_proves_no_stop() {
    let write = "a value written to a primed variable before a later condition of the same action";
    for (cfg, place) in [
        ("SumDomScopeIf", "SumDomScope.tla:25:51"),
        ("SumDomScopeDef", "SumDomScope.tla:30:18"),
        ("SumDomScopeLet", "SumDomScope.tla:38:40"),
        ("SumDomScopeTwin", "SumDomScope.tla:44:69"),
        ("SumDomScopePrime", "SumDomScope.tla:50:39"),
        ("SumDomScopePrimeLet", "SumDomScope.tla:57:45"),
        ("SumDomScopePrimeArg", "SumDomScope.tla:62:20"),
    ] {
        refused_with("SumDomScope", cfg, place, write);
    }
}

#[test]
fn a_read_below_a_lazy_position_is_refused() {
    for (cfg, place) in [
        ("SumLazyNestCup", "SumLazyNest.tla:14:44"),
        ("SumLazyNestRight", "SumLazyNest.tla:15:36"),
        ("SumLazyNestIf", "SumLazyNest.tla:16:65"),
        ("SumLazyNestLet", "SumLazyNest.tla:17:53"),
        ("SumLazyNestDef", "SumLazyNest.tla:12:12"),
        ("SumLazyNestArg", "SumLazyNest.tla:19:34"),
        ("SumLazyNestEager", "SumLazyNest.tla:20:31"),
    ] {
        refused_with("SumLazyNest", cfg, place, &lazy("the left side of \\"));
    }
}

#[test]
fn a_typed_model_value_against_another_kind_is_refused() {
    let text =
        "the type declaration Temp: TLC stops when it compares a value of One with a value of Many";
    refused_with("SumTyped", "SumTyped", "SumTyped.tla:7:16", text);
    refused_with("SumTyped", "SumTypedSet", "SumTyped.tla:7:16", text);
    refused_with("SumTypedOdd", "SumTypedOdd", "SumTypedOdd.tla:7:16", text);
    refused_with(
        "SumTypedOdd",
        "SumTypedOddSet",
        "SumTypedOdd.tla:7:16",
        text,
    );
}

#[test]
fn a_read_on_the_left_of_a_set_that_tlc_may_not_use_is_refused() {
    for (spec, cfg, place) in [
        ("SumLazyWrite", "SumLazyWriteCons", "SumLazyWrite.tla:17:28"),
        ("SumLazyWrite", "SumLazyWriteAct", "SumLazyWrite.tla:17:28"),
        ("SumLazyWrite", "SumLazyWriteView", "SumLazyWrite.tla:17:28"),
        (
            "SumLazyWrite",
            "SumLazyWriteConsSet",
            "SumLazyWrite.tla:17:28",
        ),
        ("SumLazyWrite", "SumLazyWriteSet", "SumLazyWrite.tla:23:12"),
        ("SumLazyWrite", "SumLazyWriteRec", "SumLazyWrite.tla:24:18"),
        ("SumLazyUse", "SumLazyUseEq", "SumLazyUse.tla:16:6"),
        ("SumLazyUse", "SumLazyUseShared", "SumLazyUse.tla:16:6"),
        ("SumLazyUse", "SumLazyUseEnabled", "SumLazyUse.tla:16:6"),
    ] {
        refused_with(spec, cfg, place, &lazy("the left side of \\"));
    }
}
