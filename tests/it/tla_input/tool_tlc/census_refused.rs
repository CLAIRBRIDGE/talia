use super::forms15::{place, refused, refused_by_parser};
use super::*;

#[test]
fn refused_census_rows_are_refused_at_their_place() {
    let cases = [
        (
            "RefuseParamInst",
            "8:8",
            "a name through an INSTANCE with parameters or of a standard module (M!Op; census INST4)",
        ),
        ("RefuseReals", "3:19", "the module Reals (census MOD6)"),
        (
            "RefuseMutual",
            "8:1",
            "a recursive definition other than an operator that calls itself (census OP5, OP7 mutual recursion, OP8)",
        ),
        ("RefuseAssertAct", "7:24", "Assert (census TLC2, TLC3)"),
        ("RefuseAssertInv", "7:8", "Assert (census TLC2, TLC3)"),
        (
            "RefuseChooseFree",
            "7:16",
            "an unbounded quantifier or CHOOSE (census Q2, CH5)",
        ),
        (
            "RefuseQuantFree",
            "7:11",
            "an unbounded quantifier or CHOOSE (census Q2, CH5)",
        ),
        (
            "RefuseNatEnum",
            "7:17",
            "Nat, Int, Seq(S), STRING or [S -> T] as a domain (census SET12, FUN4)",
        ),
        (
            "RefuseRecIndex",
            "8:8",
            "a record read with r[f] (census REC5)",
        ),
        (
            "RefuseStrOp",
            "7:8",
            "one value has two kinds: a string and a sequence (typing class T2)",
        ),
        ("RefuseCdot", "7:23", "the operator \\cdot"),
        (
            "RefusePropFair",
            "8:9",
            "WF or SF inside a PROPERTY (census TMP10)",
        ),
        (
            "RefuseTempConj",
            "7:32",
            "a conjunct of the spec of this shape (census TMP4, TMP14)",
        ),
        (
            "RefuseTlcGet",
            "7:8",
            "TLCGet(\"level\"), the depth of the state in TLC's search: Talia does not give this value in an imported spec yet; write the depth as a variable of the spec",
        ),
        ("RefuseRandom", "7:8", "RandomElement (census TLC5)"),
        (
            "RefuseDefValue",
            "8:1",
            "a cfg value for an operator with parameters",
        ),
        (
            "RefuseEE",
            "8:9",
            "temporal \\AA or \\EE (hiding, census TMP13)",
        ),
        ("RefuseWhilePlus", "8:18", "the operator -+->"),
        (
            "RefusePrefixOp",
            "5:1",
            "a user prefix operator (census OP11)",
        ),
        (
            "RefuseRecFunTop",
            "5:1",
            "a recursive definition other than an operator that calls itself (census OP5, OP7 mutual recursion, OP8)",
        ),
        (
            "RefuseLetRecName",
            "12:17",
            "Down, a RECURSIVE LET definition, named without its arguments",
        ),
        (
            "PCalProc",
            "23:10",
            "the model value defaultInitValue is used as an integer (typing class T2, rule TY4)",
        ),
    ];
    for (spec, line_col, construct) in cases {
        refused(
            spec,
            &format!("{spec}.cfg"),
            &place(spec, line_col),
            construct,
        );
    }
}

#[test]
fn census_rows_that_tlc_rejects_are_refused_with_its_first_error() {
    let cases = [
        (
            "RefuseRealDiv",
            "7:10",
            "Could not find declaration or definition of symbol '/'.",
        ),
        (
            "RefuseAssumeState",
            "6:1",
            "Level error: assumptions must be level 0 (Constant), \nbut this one has level 1.",
        ),
        (
            "RefuseOpArgShape",
            "7:12",
            "The operator Inc requires 1 arguments.",
        ),
    ];
    for (spec, line_col, message) in cases {
        refused_by_parser(
            spec,
            &format!("{spec}.cfg"),
            &place(spec, line_col),
            message,
        );
    }
}

#[test]
fn a_scoped_substitution_of_a_module_reached_by_local_instance_is_refused() {
    refused(
        "RefuseScopeInner",
        "RefuseScopeInner.cfg",
        &format!("{}:1:10", fixture("RefuseScopeInner.cfg").display()),
        "a cfg substitution scoped to LocalHelp, which the spec does not instance",
    );
}

#[test]
fn a_scoped_cfg_value_for_a_constant_is_refused() {
    refused(
        "ScopedVal",
        "ScopedValConst.cfg",
        &format!("{}:5:3", fixture("ScopedValConst.cfg").display()),
        "a cfg value scoped to ScopedValM for S, which is not a definition of ScopedValM",
    );
}
