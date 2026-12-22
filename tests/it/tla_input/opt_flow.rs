use super::*;

fn refused(cfg: &str, root: &str, place: &str, reason: &str) {
    let out = new_folder(&format!("optflow-{cfg}"));
    let tla = fixture(&format!("optflow/{root}.tla"));
    let cfg_path = fixture(&format!("optflow/{cfg}.cfg"));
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
        "{}:{place}: not supported by talia import yet: {reason}",
        tla.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

#[test]
fn opt_flow_a_parameter_of_two_kinds_is_refused() {
    refused(
        "OptMixed",
        "OptMixed",
        "9:37",
        "a read of a value of a declared Option type as an integer: the import writes the checked unwrap only where an operator reads the value as an integer, a set, a function or a record (typing class T2)",
    );
}

#[test]
fn opt_flow_a_union_of_two_infinite_sets_is_refused() {
    refused(
        "OptIntUnionTwo",
        "OptInt",
        "14:29",
        "[S -> T] with an infinite S or T (census SET12)",
    );
}

#[test]
fn opt_flow_a_state_level_quantifier_keeps_the_order_rule() {
    refused(
        "TempQuantStateLevel",
        "TempQuant",
        "16:18",
        "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops (TLC tests the elements in its order and stops at the first that decides; Talia would test them in another order)",
    );
}

const ORDER: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops (TLC tests the elements in its order and stops at the first that decides; Talia would test them in another order)";

#[test]
fn opt_flow_a_quantifier_in_a_tableau_property_keeps_the_order_rule() {
    refused("TempQuantTabStop", "TempQuant", "15:12", ORDER);
}

#[test]
fn opt_flow_a_sum_in_nat_is_refused() {
    refused(
        "SumNat",
        "SumNat",
        "10:18",
        "an infinite set (Nat, Int, STRING) meets a set of a declared sum or Option: it is never imaged",
    );
}

const UNLISTED: &str = "an Option value whose payload holds sets, tested against a set of a form that the import does not list (TLC stops on the model value of none in a SUBSET value, and a value of this form can be one)";

macro_rules! unlisted {
    ($test:ident, $cfg:literal, $root:literal, $place:literal) => {
        #[test]
        fn $test() {
            refused($cfg, $root, $place, UNLISTED);
        }
    };
}

unlisted!(
    opt_flow_a_union_of_two_subset_sets_is_refused,
    "OptSubTwo",
    "OptSub",
    "18:30"
);
unlisted!(
    opt_flow_a_function_value_is_refused,
    "OptRouteFam",
    "OptRoute",
    "16:16"
);
unlisted!(opt_flow_an_if_is_refused, "OptRouteIf", "OptRoute", "18:15");
unlisted!(
    opt_flow_a_case_is_refused,
    "OptRouteCase",
    "OptRoute",
    "19:17"
);
unlisted!(
    opt_flow_an_operator_call_is_refused,
    "OptRouteCall",
    "OptRoute",
    "20:17"
);
unlisted!(
    opt_flow_a_bound_name_is_refused,
    "OptRouteBound",
    "OptRoute",
    "22:42"
);
unlisted!(
    opt_flow_a_variable_is_refused,
    "OptRouteVar",
    "OptRoute",
    "28:16"
);
unlisted!(
    opt_flow_a_filter_over_subset_is_refused,
    "OptRouteFilter",
    "OptRoute",
    "30:19"
);
unlisted!(
    opt_flow_a_union_of_subset_is_refused,
    "OptRouteUnionSub",
    "OptRoute",
    "31:21"
);

#[test]
fn opt_flow_route_neighbours_are_refused() {
    refused(
        "OptRouteRg",
        "OptRoute",
        "10:13",
        "a read of a value of a declared Option type as a set",
    );
    refused(
        "OptRouteLit",
        "OptRoute",
        "7:10",
        "the model value NoSet is used as a value of a declared Option type (typing class T2, rule TY4)",
    );
    refused(
        "OptRouteLitMix",
        "OptRoute",
        "7:10",
        "the model value NoSet is used as a set (typing class T2, rule TY4)",
    );
    refused(
        "OptRouteSubseteq",
        "OptRoute",
        "32:19",
        "a read of a value of a declared Option type as a set",
    );
    refused(
        "OptRouteSetMap",
        "OptRoute",
        "29:19",
        "one value has two kinds: an integer and a set (typing class T2)",
    );
}
