use super::forms15::refused;
use super::*;

fn cfg_place(cfg: &str, line_col: &str) -> String {
    format!("{}:{line_col}", fixture(cfg).display())
}

#[test]
fn substitutions_that_tlc_refuses_are_refused() {
    refused(
        "ReplLevel",
        "ReplLevelVar.cfg",
        &cfg_place("ReplLevelVar.cfg", "1:10"),
        "a cfg substitution of the CONSTANT C by ByVar, which is not constant-level",
    );
    refused(
        "ReplLevel",
        "ReplLevelChain.cfg",
        &cfg_place("ReplLevelChain.cfg", "3:3"),
        "a cfg substitution A <- B whose target is itself replaced by the cfg",
    );
    if !tlc_available("substitutions_that_tlc_refuses_are_refused") {
        return;
    }
    assert_equal(
        "ReplLevel",
        "ReplLevel.cfg",
        &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
    assert_both_stop("ReplLevel", "ReplLevelStop.cfg", &["Inv", "deadlock"]);
}

#[test]
fn a_none_constant_beside_two_kinds_is_the_none_of_each_option() {
    let stderr = super::forms15::imported("NoneTwo", "NoneTwo.cfg");
    for line in [
        "owner has the type Option(Node), with Undefined as None (rule TR1",
        "cmd has the type Option(String), with Undefined as None (rule TR1",
    ] {
        assert!(stderr.contains(line), "{line:?} in {stderr}");
    }
    let stderr = super::forms15::imported("NoneOne", "NoneOne.cfg");
    assert!(!stderr.contains("rule TR1"), "{stderr}");
    if !tlc_available("a_none_constant_beside_two_kinds_is_the_none_of_each_option") {
        return;
    }
    assert_equal(
        "NoneTwo",
        "NoneTwo.cfg",
        &[
            ("TypeOK", "holds", Some(4)),
            ("Held", "holds", Some(4)),
            ("deadlock", "holds", Some(4)),
        ],
    );
    assert_equal(
        "NoneOne",
        "NoneOne.cfg",
        &[("TypeOK", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
}

#[test]
fn a_tuple_as_a_cfg_value_is_refused() {
    refused(
        "CenCon4",
        "CenCon4.cfg",
        &cfg_place("CenCon4.cfg", "1:14"),
        "a tuple <<...>> as a cfg value (census CON4",
    );
}

#[test]
fn constants_and_substitutions_agree_with_tlc() {
    if !tlc_available("constants_and_substitutions_agree_with_tlc") {
        return;
    }
    let cases: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        (
            "CenCon1",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenCon5",
            vec![("Inv", "holds", Some(4)), ("deadlock", "holds", Some(4))],
        ),
        (
            "CenNatRepl",
            vec![("Inv", "holds", Some(4)), ("deadlock", "deadlock", None)],
        ),
        (
            "CenScopeRoot",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
        (
            "CenScopeTwice",
            vec![("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        ),
    ];
    for (spec, expected) in cases {
        assert_equal(spec, &format!("{spec}.cfg"), &expected);
    }
}
