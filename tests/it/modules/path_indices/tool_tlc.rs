use super::*;
use crate::support;

#[test]
fn the_index_of_a_shared_member_is_checked_on_tlc_and_z3() {
    let test = "the_index_of_a_shared_member_is_checked_on_tlc_and_z3";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        || support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
    {
        return;
    }
    let any = "choose i in 0..1 { cs[i].go }";
    let cases = [
        ("absent", "cs[0].c != cs[7].Red", "ToolError", "ToolError"),
        (
            "present",
            "cs[0].c != cs[0].Red",
            "Counterexample",
            "Counterexample",
        ),
        (
            "bound",
            "all j in 0..1 { cs[j].Red == cs.Red }",
            "Holds",
            "BoundedHolds",
        ),
    ];
    for (name, invariant, tlc, z3) in cases {
        let files = indexed(any, invariant, "");
        let name = format!("path-indices-tools-{name}");
        for (engine, arguments, expected) in [
            ("tlc", &["--engine", "tlc", "--workers", "1"][..], tlc),
            ("z3", &["--engine", "symbolic", "--length", "4"][..], z3),
        ] {
            let verdicts = run(&name, &borrowed(&files), arguments);
            assert_eq!(
                verdicts.get("p").map(String::as_str),
                Some(expected),
                "{name} {engine}"
            );
        }
    }
}

#[test]
fn a_binder_that_hides_no_name_of_the_index_set_keeps_the_verdict_on_tlc() {
    let test = "a_binder_that_hides_no_name_of_the_index_set_keeps_the_verdict_on_tlc";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    super::shadow::assert_controls(&["--engine", "tlc", "--workers", "1"]);
}
