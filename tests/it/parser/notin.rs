use crate::support;

use std::time::Duration;
use talia::{
    ast::{DeclKind, Expr, ExprKind},
    backend, check, explore,
    format::format_checked,
    parser, symbolic, trace,
    trace::Actual,
};

const FIXTURE: &str = "tests/fixtures/contracts/notin.tal";

fn expression(source: &str) -> Expr {
    let declarations = parser::parse("notin-precedence.tal", &format!("const value = {source}\n"))
        .unwrap_or_else(|error| panic!("{source}: {error}"));
    let DeclKind::Const(value, _) = &declarations[0].kind else {
        unreachable!()
    };
    value.clone()
}

fn assert_left_membership(expression: &Expr, outer: &str) {
    let ExprKind::Binary(operator, left, _) = &expression.kind else {
        panic!("expected {outer}: {expression:#?}")
    };
    assert_eq!(operator, outer);
    assert!(
        matches!(&left.kind, ExprKind::Binary(operator, _, _) if operator == "notin"),
        "{expression:#?}"
    );
}

fn checked_fixture() -> (check::Checked, backend::Compilation) {
    let checked = check::check(support::parse_file(FIXTURE)).unwrap();
    let compilation = backend::compile(&checked, "NotIn").unwrap();
    (checked, compilation)
}

fn assert_membership_jobs(report: &trace::Report, expected: Actual) {
    for property in ["set_membership", "list_membership", "map_membership"] {
        let job = report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(job.actual, expected, "{property}: {job:#?}");
    }
}

#[test]
fn notin_has_comparison_precedence_and_does_not_chain() {
    assert_left_membership(&expression("x notin s && y"), "&&");
    assert_left_membership(&expression("x notin s || y"), "||");
    assert_left_membership(&expression("x notin s => y"), "=>");

    let error = parser::parse(
        "notin-chain.tal",
        "const value = x notin first notin second\n",
    )
    .unwrap_err();
    assert_eq!(
        error.message,
        "comparisons cannot be chained; write a == b && b == c, or (a == b) == c"
    );
}

#[test]
fn not_remains_an_identifier_and_notin_is_reserved() {
    parser::parse(
        "not-name.tal",
        "const not = 1\nconst value = not\nconst values = {not}\n",
    )
    .unwrap();
    let error = parser::parse("notin-name.tal", "const value = notin\n").unwrap_err();
    assert_eq!(
        error.message,
        "`notin` is a reserved keyword and cannot be used as a name"
    );

    assert!(parser::parse("two-word.tal", "const bad = x not in values\n").is_err());
    assert!(parser::parse("notin-binder.tal", "const bad = {x notin values | True}\n").is_err());
}

#[test]
fn negated_membership_warns_and_formats_only_that_expression() {
    let source = "const x = 2\nconst s = {1}\nconst y = True\nconst value = !(x in s) && y\nstate ready: Bool\ninit { ready = True }\nstep { next {} }\n";
    let checked = check::check(parser::parse("notin-warning.tal", source).unwrap()).unwrap();
    let warnings = check::warnings(&checked);
    assert_eq!(warnings.len(), 1, "{warnings:#?}");
    assert_eq!(
        warnings[0].kind,
        check::CheckWarningKind::NonCanonicalMembership
    );
    assert_eq!(warnings[0].message, "write x notin s");
    assert!(warnings[0].help.is_empty());

    let formatted = format_checked("notin-warning.tal", source).unwrap();
    let expected = "const x     = 2\nconst s     = {1}\nconst y     = True\nconst value = x notin s && y\nstate ready: Bool\ninit { ready = True }\nstep { next {} }\n";
    assert_eq!(formatted, expected);
    assert_eq!(
        format_checked("notin-warning.tal", &formatted).unwrap(),
        expected
    );
}

#[test]
fn formatter_does_not_fix_a_membership_type_error() {
    let source = "const value = !(1 in 2)\n";
    let error = format_checked("notin-error.tal", source)
        .expect_err("fmt must not rewrite an error")
        .to_string();
    assert!(
        error.contains("in needs a set, list, or map; this value is Int"),
        "{error}"
    );
}

#[test]
fn notin_reuses_membership_and_emits_tla_notin() {
    let (checked, compilation) = checked_fixture();
    assert!(
        compilation.artifacts.source.matches("\\notin").count() >= 3,
        "{}",
        compilation.artifacts.source
    );
    let apalache = backend::compile_apalache(&checked, "NotIn", Some(1)).unwrap();
    assert!(
        apalache.artifacts.source.matches("\\notin").count() >= 3,
        "{}",
        apalache.artifacts.source
    );

    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let warnings = native
        .warnings
        .iter()
        .filter(|warning| warning.kind == trace::WarningKind::NonCanonicalMembership)
        .collect::<Vec<_>>();
    assert_eq!(warnings.len(), 3, "{warnings:#?}");
    assert!(warnings.iter().all(|warning| {
        warning.message.starts_with("write value notin ") && !warning.message.contains("help:")
    }));
    assert_membership_jobs(&native, Actual::Holds);
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
