use super::mutation::assert_each_refused;
use super::*;

const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops";

#[test]
fn a_constant_key_in_a_range_of_constants_is_proved() {
    assert_each_refused(
        "KeyRange",
        &[
            ("Above", "20:10", QUANT),
            ("Below", "21:10", QUANT),
            ("ByVar", "22:10", QUANT),
            ("EndComputed", "23:16", QUANT),
            ("Minus", "24:10", QUANT),
        ],
    );
    if !tlc_available("a_constant_key_in_a_range_of_constants_is_proved") {
        return;
    }
    for name in ["Low", "LowExpr"] {
        assert_equal(
            "KeyRange",
            &format!("KeyRange{name}.cfg"),
            &[(name, "violated", None), ("deadlock", "holds", Some(3))],
        );
    }
}

#[test]
fn a_name_bound_in_a_function_set_has_its_domain() {
    assert_each_refused(
        "BoundFn",
        &[("Codomain", "15:13", QUANT), ("Union", "16:10", QUANT)],
    );
    if !tlc_available("a_name_bound_in_a_function_set_has_its_domain") {
        return;
    }
    for (name, verdict, states) in [
        ("Direct", "holds", Some(3)),
        ("Inner", "violated", None),
        ("Choose", "holds", Some(3)),
    ] {
        assert_equal(
            "BoundFn",
            &format!("BoundFn{name}.cfg"),
            &[(name, verdict, states), ("deadlock", "holds", Some(3))],
        );
    }
}

#[test]
fn a_membership_fact_of_an_earlier_conjunct_is_proved() {
    assert_each_refused(
        "FactPrior",
        &[
            ("Later", "20:11", QUANT),
            ("Or", "21:45", QUANT),
            ("Union", "22:19", QUANT),
        ],
    );
    assert_each_refused(
        "FactPriorAct",
        &[("Mode", "12:51", QUANT), ("Prime", "15:25", QUANT)],
    );
    if !tlc_available("a_membership_fact_of_an_earlier_conjunct_is_proved") {
        return;
    }
    for name in ["Ok", "OkMsg"] {
        assert_equal(
            "FactPrior",
            &format!("FactPrior{name}.cfg"),
            &[(name, "violated", None), ("deadlock", "holds", Some(3))],
        );
    }
}
