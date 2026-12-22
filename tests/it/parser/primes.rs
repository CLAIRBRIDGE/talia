use crate::support;

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use talia::{backend, check, explore, format::format_checked, parser, symbolic, trace::Actual};

fn checked(source: &str) -> check::Checked {
    check::check(parser::parse("prime-values.tal", source).unwrap()).unwrap()
}

fn diagnostic(source: &str) -> String {
    match parser::parse("prime-values.tal", source).and_then(check::check) {
        Ok(_) => panic!("source unexpectedly checked"),
        Err(error) => error.message,
    }
}

fn located_diagnostic(file: &str, source: &str) -> String {
    match parser::parse(file, source).and_then(check::check) {
        Ok(_) => panic!("source unexpectedly checked"),
        Err(error) => error.to_string(),
    }
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn prime_model(property: &str) -> String {
    format!(
        "state x: 0..2\nstate y: 0..2\ninit {{ x = 0\ny = 1 }}\naction advance {{ next {{ x' = 1\ny' = 2 }} }}\nstep {{ advance }}\nfn foo(value: Int) -> Int {{ x + value }}\ninvariant same {{ {property} }}\nspec main {{ expect Holds for same }}\n"
    )
}

fn lowered(property: &str) -> String {
    let checked = checked(&prime_model(property));
    backend::compile(&checked, "PrimeMeaning")
        .unwrap()
        .artifacts
        .source
}

const MODEL: &str = "type Cell { Cell(f: Int) }\nstate phase[0..1]: 0..2\nstate cells[0..1]: Cell\nderived baz = phase\ninit {\n  phase |-> 0\n  cells |-> Cell(f: 0)\n}\naction advance { next { phase'[0] = 1 } }\nstep { choose { advance\n  next {}\n} }\nfn foo(index: Int) -> Int { phase[index] }\ninvariant canonical { phase'[0] >= phase[0] && phase'.size == phase.size && baz'.size == baz.size }\ninvariant moved_index { phase[0]' >= phase[0] }\ninvariant moved_member { phase.size' == phase.size }\ninvariant moved_derived { baz.size' == baz.size }\ninvariant moved_parenthesized { (phase[0])' >= phase[0] }\ninvariant moved_chain { cells[0].f' == cells[0].f }\ninvariant stays_after_call { foo(0)' >= foo(0) }\ninvariant stays_after_expression { (phase[0] + 1)' >= phase[0] + 1 }\nspec main { expect Holds for canonical, moved_index, moved_member, moved_derived, moved_parenthesized, moved_chain, stays_after_call, stays_after_expression }\n";

#[test]
fn property_primes_accept_canonical_and_warn_with_each_rewrite() {
    let checked = checked(MODEL);
    let warnings = check::warnings(&checked)
        .into_iter()
        .map(|warning| warning.message)
        .collect::<Vec<_>>();
    assert_eq!(
        warnings,
        [
            "write phase'[0]",
            "write phase'.size",
            "write baz'.size",
            "write phase'[0]",
            "write cells'[0].f",
            "the prime applies to phase[0]; write phase'[0] + 1",
        ]
    );

    let compilation = backend::compile(&checked, "PrimeValues").unwrap();
    let tla = &compilation.artifacts.source;
    let moved_index = tla
        .split("def_moved_index ==")
        .nth(1)
        .unwrap()
        .split("\n\n")
        .next()
        .unwrap();
    let (binding, _) = moved_index
        .split_once(" == v_phase'")
        .expect("shared primed map");
    let map = binding.split_whitespace().last().unwrap();
    assert!(moved_index.contains(&format!("({map})[0]")), "{tla}");
    assert!(!tla.contains("(v_phase[0])'"), "{tla}");

    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for property in [
        "canonical",
        "moved_index",
        "moved_member",
        "moved_derived",
        "moved_parenthesized",
        "moved_chain",
        "stays_after_call",
        "stays_after_expression",
    ] {
        assert_eq!(
            report
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .actual,
            Actual::Holds,
            "{property}: {report:#?}"
        );
    }
}

#[test]
fn formatter_moves_only_primes_with_a_state_or_derived_name() {
    let source = "type Cell { Cell(f: Int) }\nstate phase[0..1]: 0..2\nstate cells[0..1]: Cell\nderived baz = phase\ninit { phase |-> 0\ncells |-> Cell(f: 0) }\nstep { next {} }\nfn foo(index: Int) -> Int { phase[index] }\ninvariant values { phase[0]' == phase'[0] && phase.size' == phase'.size && baz.size' == baz'.size && (phase[0])' == phase'[0] && cells[0].f' == cells'[0].f && foo(0)' == foo(0)' && (phase[0] + 1)' == (phase[0] + 1)' }\n";
    let expected = "type Cell { Cell(f: Int) }\nstate phase[0..1]: 0..2\nstate cells[0..1]: Cell\nderived baz = phase\ninit { phase |-> 0\ncells |-> Cell(f: 0) }\nstep { next {} }\nfn foo(index: Int) -> Int { phase[index] }\ninvariant values { phase'[0] == phase'[0] && phase'.size == phase'.size && baz'.size == baz'.size && phase'[0] == phase'[0] && cells'[0].f == cells'[0].f && foo(0)' == foo(0)' && phase'[0] + 1 == phase'[0] + 1 }\n";
    let formatted = format_checked("prime-format.tal", source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(
        format_checked("prime-format.tal", &formatted).unwrap(),
        expected
    );
}

#[test]
fn action_property_prime_table_warns_and_formats_to_explicit_reads() {
    let source = "const procs = 0..1\ntype Cell { Cell(f: Int) }\nstate x: 0..1\nstate y: 0..1\nstate phase[0..1]: 0..2\nstate cells[0..1]: Cell\nderived baz = x\ninit { x = 0\ny = 1\nphase |-> 0\ncells |-> Cell(f: 0) }\nstep { next {} }\nfn foo(value: Int) -> Int { x + value }\ninvariant forms { phase'[0] == phase'[x'] && phase'[x] == phase'[0] && x' + y' == 1 && foo(x')' >= 0 && foo(0)' >= 0 && baz' >= 0 && phase[0]' == phase'[0] && phase.size' == phase'.size && (x + y)' == x' + y' && (foo(0) + baz)' == foo(0)' + baz' && all p in procs { phase[p]' == phase'[p] && foo(p)' >= 0 } }\n";
    let checked = checked(source);
    assert_eq!(
        check::warnings(&checked)
            .into_iter()
            .map(|warning| warning.message)
            .collect::<Vec<_>>(),
        [
            "write phase'[0]",
            "write phase'.size",
            "the prime applies to x and y; write x' + y'",
            "the prime applies to foo(0) and baz; write foo(0)' + baz'",
            "write phase'[p]",
        ]
    );

    let formatted = format_checked("prime-table.tal", source).unwrap();
    assert!(formatted.contains("phase'[0] == phase'[0]"), "{formatted}");
    assert!(
        formatted.contains("phase'.size == phase'.size"),
        "{formatted}"
    );
    assert!(formatted.contains("x' + y' == x' + y'"), "{formatted}");
    assert!(
        formatted.contains("foo(0)' + baz' == foo(0)' + baz'"),
        "{formatted}"
    );
    assert!(
        formatted.contains("all p in procs { phase'[p] == phase'[p] && foo(p)' >= 0 }"),
        "{formatted}"
    );
    assert_eq!(
        format_checked("prime-table.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn trailing_call_prime_rejects_state_reading_arguments() {
    let prefix = "state x: 0..1\nstate y: 0..1\ninit { x = 0\ny = 1 }\nstep { next {} }\nfn foo(value: Int) -> Int { x + value }\nfn select(offset: Int) -> Int { x + offset }\n";
    assert_eq!(
        diagnostic(&format!("{prefix}invariant bad {{ foo(x)' >= 0 }}\n")),
        "foo(x)' is ambiguous: the prime also applies to x; write foo(x')' for the next x, or let i = x and write foo(i)' for the current x"
    );
    assert_eq!(
        diagnostic(&format!("{prefix}invariant bad {{ foo(x + y)' >= 0 }}\n")),
        "foo(x + y)' is ambiguous: the prime also applies to x and y; write foo(x' + y')' for the next x and y, or let i = x + y and write foo(i)' for the current x and y"
    );
    assert_eq!(
        diagnostic(&format!(
            "{prefix}derived selected = x\ninvariant bad {{ foo(selected)' >= 0 }}\n"
        )),
        "foo(selected)' is ambiguous: the prime also applies to selected; write foo(selected')' for the next selected, or let i = selected and write foo(i)' for the current selected"
    );
    assert_eq!(
        diagnostic(&format!(
            "{prefix}invariant bad {{ foo(select(0))' >= 0 }}\n"
        )),
        "foo(select(0))' is ambiguous: the prime also applies to select(0); write foo(select(0)')' for the next select(0), or let i = select(0) and write foo(i)' for the current select(0)"
    );
}

#[test]
fn trailing_call_prime_suggests_a_fresh_let_name() {
    let source = "state x: 0..1\ninit { x = 0 }\nstep { next {} }\nfn foo(value: Int) -> Int { x + value }\ninvariant bad {\n  let i = 0\n  foo(x)' >= i\n}\n";
    assert_eq!(
        diagnostic(source),
        "foo(x)' is ambiguous: the prime also applies to x; write foo(x')' for the next x, or let i2 = x and write foo(i2)' for the current x"
    );
}

#[test]
fn explicit_call_and_expression_primes_keep_the_same_tla_lowering() {
    let explicit_call = lowered("foo(x')' == 2");
    assert!(
        explicit_call.contains("(((v_x + v_x))' = 2)"),
        "{explicit_call}"
    );
    assert!(!explicit_call.contains("v_x''"), "{explicit_call}");

    assert_eq!(lowered("(x + y)' == 3"), lowered("x' + y' == 3"));
}

#[test]
fn trailing_prime_rejects_state_reading_indexes() {
    let prefix =
        "state x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\n";
    assert_eq!(
        diagnostic(&format!(
            "{prefix}invariant ambiguous {{ phase[x]' == phase'[x'] }}\n"
        )),
        "phase[x]' is ambiguous: the prime also applies to x; write phase'[x'] for the next x, or phase'[x] for the current x"
    );
    assert_eq!(
        diagnostic(&format!(
            "{prefix}invariant ambiguous {{ phase[x + 1]' == phase'[x + 1] }}\n"
        )),
        "phase[x + 1]' is ambiguous: the prime also applies to x + 1; write phase'[x' + 1] for the next x + 1, or phase'[x + 1] for the current x + 1"
    );
    assert_eq!(
        diagnostic(&format!(
            "{prefix}invariant ambiguous {{ phase[x:1]' == phase'[x:1] }}\n"
        )),
        "phase[x:1]' is ambiguous: the prime also applies to x; write phase'[x':1] for the next x, or phase'[x:1] for the current x"
    );
}

#[test]
fn trailing_prime_rejects_derived_and_function_indexes() {
    let prefix = "state x: 0..1\nstate phase[0..1]: 0..2\nderived selected = x\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\n";
    assert_eq!(
        diagnostic(&format!(
            "{prefix}invariant ambiguous {{ phase[selected]' == phase'[selected'] }}\n"
        )),
        "phase[selected]' is ambiguous: the prime also applies to selected; write phase'[selected'] for the next selected, or phase'[selected] for the current selected"
    );
    assert_eq!(
        diagnostic(&format!(
            "{prefix}fn selected_by(offset: Int) -> Int {{ x + offset }}\ninvariant ambiguous {{ phase[selected_by(0)]' == phase'[selected_by(0)'] }}\n"
        )),
        "phase[selected_by(0)]' is ambiguous: the prime also applies to selected_by(0); write phase'[selected_by(0)'] for the next selected_by(0), or phase'[selected_by(0)] for the current selected_by(0)"
    );
}

#[test]
fn trailing_prime_rejects_a_state_index_anywhere_in_a_chain() {
    let source = "type Cell { Cell(f: Int) }\nstate x: 0..1\nstate cells[0..1]: Cell\ninit { x = 0\ncells |-> Cell(f: 0) }\nstep { next {} }\ninvariant ambiguous { cells[x].f' == cells'[x'].f }\n";
    assert_eq!(
        diagnostic(source),
        "cells[x].f' is ambiguous: the prime also applies to x; write cells'[x'].f for the next x, or cells'[x].f for the current x"
    );
}

#[test]
fn quantifier_bound_indexes_still_warn_and_format() {
    let source = "const procs = 0..1\nstate phase[procs]: 0..2\ninit { phase |-> 0 }\nstep { next {} }\ninvariant values { all p in procs { phase[p]' == phase'[p] } }\n";
    let checked = checked(source);
    assert_eq!(
        check::warnings(&checked)
            .into_iter()
            .map(|warning| warning.message)
            .collect::<Vec<_>>(),
        ["write phase'[p]"]
    );
    let formatted = format_checked("prime-bound-format.tal", source).unwrap();
    assert!(
        formatted.contains("all p in procs { phase'[p] == phase'[p] }"),
        "{formatted}"
    );
}

#[test]
fn let_values_are_fixed_for_prime_warnings_and_formatting() {
    let source = "const procs = 0..1\nstate x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\nfn foo(index: Int) -> Int { phase[index] }\ninvariant values {\n  let i = x\n  phase[i]' == phase'[i] && foo(i)' >= 0 && (i + 1)' >= 0 && all p in procs { phase[p]' == phase'[p] }\n}\n";
    let checked = checked(source);
    assert_eq!(
        check::warnings(&checked)
            .into_iter()
            .map(|warning| warning.message)
            .collect::<Vec<_>>(),
        ["write phase'[i]", "write phase'[p]"]
    );

    let formatted = format_checked("prime-let-format.tal", source).unwrap();
    assert!(
        formatted.contains("phase'[i] == phase'[i] && foo(i)' >= 0 && (i + 1)' >= 0"),
        "{formatted}"
    );
    assert!(
        formatted.contains("all p in procs { phase'[p] == phase'[p] }"),
        "{formatted}"
    );
    assert_eq!(
        format_checked("prime-let-format.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn a_primed_let_name_points_to_the_written_out_next_expression() {
    let source = "state x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\ninvariant bad {\n  let i = phase[x] + 1\n  i' == 0\n}\n";
    assert_eq!(
        diagnostic(source),
        "i is a let value, fixed when it is computed; for the next value write phase'[x'] + 1, or declare derived i"
    );
    let located = located_diagnostic("prime-let-error.tal", source);
    assert!(located.contains("prime-let-error.tal:8:"), "{located}");

    let action = "state x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\naction advance {\n  let i = phase[x] + 1\n  next { x' = i' }\n}\nstep { advance }\n";
    assert_eq!(
        diagnostic(action),
        "i is a let value, fixed when it is computed; for the next value write phase'[x'] + 1, or declare derived i"
    );

    let function = "state x: 0..1\nstate phase[0..1]: 0..2\nfn bad() -> Int {\n  let i = phase[x] + 1\n  i'\n}\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\n";
    assert_eq!(
        diagnostic(function),
        "i is a let value, fixed when it is computed; for the next value write phase'[x'] + 1, or declare derived i"
    );

    let derived = "const procs = 0..0\nstate x: 0..1\nstate phase[0..1]: 0..2\nderived bad = all p in procs {\n  let i = phase[x] + 1\n  i' == p\n}\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\n";
    assert_eq!(
        diagnostic(derived),
        "i is a let value, fixed when it is computed; for the next value write phase'[x'] + 1, or declare derived i"
    );
}

#[test]
fn a_let_may_explicitly_read_the_next_state() {
    let source = "state x: 0..1\ninit { x = 0 }\naction advance { require x == 0\nnext { x' = 1 } }\nstep { choose { advance\nnext {} } }\ninvariant next_value {\n  let j = x'\n  j == 1\n}\nspec main { expect Holds for next_value }\n";
    let checked = checked(source);
    let compilation = backend::compile(&checked, "NextLetValue").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "next_value")
            .unwrap()
            .actual,
        Actual::Holds,
        "{report:#?}"
    );
}

#[test]
fn let_values_stay_fixed_under_a_prime_natively() {
    let declarations = support::parse_file("tests/fixtures/contracts/let_fixed_primes.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "LetFixedPrimes").unwrap();
    assert!(
        !compilation.artifacts.source.contains("LAMBDA"),
        "{}",
        compilation.artifacts.source
    );
    assert!(
        compilation
            .artifacts
            .source
            .contains("\\in {v_x} |-> (def_foo("),
        "{}",
        compilation.artifacts.source
    );
    assert!(
        compilation.artifacts.source.contains("))'])[v_x]"),
        "{}",
        compilation.artifacts.source
    );
    let apalache = backend::compile_apalache(&checked, "LetFixedPrimes", Some(1)).unwrap();
    assert!(
        !apalache.artifacts.source.contains("LAMBDA"),
        "{}",
        apalache.artifacts.source
    );
    assert!(
        apalache
            .artifacts
            .source
            .contains("\\in {v_x} |-> (def_foo("),
        "{}",
        apalache.artifacts.source
    );
    assert!(
        apalache.artifacts.source.contains("))'])[v_x]"),
        "{}",
        apalache.artifacts.source
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for (property, actual) in [
        ("fixed_call", Actual::Holds),
        ("fixed_index", Actual::Holds),
        ("reevaluated_index", Actual::Counterexample),
        ("explicit_next_let", Actual::Holds),
    ] {
        assert_eq!(
            report
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .actual,
            actual,
            "{property}: {report:#?}"
        );
    }
}

#[test]
fn formatter_refuses_an_ambiguous_prime() {
    let call = "state x: 0..1\ninit { x = 0 }\nstep { next {} }\nfn foo(value: Int) -> Int { x + value }\ninvariant ambiguous { foo(x)' >= 0 }\n";
    let error = format_checked("ambiguous-call-format.tal", call)
        .expect_err("an ambiguous call prime should not be rewritten")
        .to_string();
    assert_eq!(error, located_diagnostic("ambiguous-call-format.tal", call));
    assert!(
        error.ends_with("foo(x)' is ambiguous: the prime also applies to x; write foo(x')' for the next x, or let i = x and write foo(i)' for the current x"),
        "{error}"
    );

    let source = "state x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\ninvariant ambiguous { phase[x]' == phase'[x'] }\n";
    let error = format_checked("ambiguous-format.tal", source)
        .expect_err("ambiguous prime should not be rewritten")
        .to_string();
    assert_eq!(error, located_diagnostic("ambiguous-format.tal", source));
    assert!(
        error.ends_with("phase[x]' is ambiguous: the prime also applies to x; write phase'[x'] for the next x, or phase'[x] for the current x"),
        "{error}"
    );

    let compound = "state x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\nstep { next {} }\ninvariant ambiguous { (phase[x] + 1)' > 0 }\n";
    let error = format_checked("compound-ambiguous-format.tal", compound)
        .expect_err("an ambiguous read inside a compound expression should not be rewritten")
        .to_string();
    assert_eq!(
        error,
        located_diagnostic("compound-ambiguous-format.tal", compound)
    );
    assert!(
        error.ends_with("phase[x]' is ambiguous: the prime also applies to x; write phase'[x'] for the next x, or phase'[x] for the current x"),
        "{error}"
    );

    let function = "state x: 0..1\ninit { x = 0 }\nfn foo(value: Int) -> Int { x + value }\nstep { next {} }\ninvariant bad { foo'(0) == 0 }\n";
    let expected = located_diagnostic("prime-values.tal", function);
    let error = format_checked("prime-values.tal", function)
        .expect_err("a primed function should not be rewritten")
        .to_string();
    assert_eq!(error, expected);

    let zero_argument = "state x: 0..1\ninit { x = 0 }\nfn bar() -> Int { x }\nstep { next {} }\ninvariant bad { bar()' == 0 }\n";
    let expected = located_diagnostic("prime-values.tal", zero_argument);
    let error = format_checked("prime-values.tal", zero_argument)
        .expect_err("a zero-argument call should not be rewritten")
        .to_string();
    assert_eq!(error, expected);
}

#[test]
fn explicit_current_and_next_indexes_have_distinct_native_semantics() {
    let declarations = support::parse_file("tests/fixtures/contracts/prime_state_indexes.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "PrimeStateIndexes").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "next_index")
            .unwrap()
            .actual,
        Actual::Holds,
        "{report:#?}"
    );
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "different_indexes")
            .unwrap()
            .actual,
        Actual::Counterexample,
        "{report:#?}"
    );
}

#[test]
fn written_out_call_and_expression_primes_hold_natively() {
    let declarations = support::parse_file("tests/fixtures/contracts/prime_values.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "PrimeValues").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for property in ["call_written_out", "expression_written_out"] {
        assert_eq!(
            report
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .actual,
            Actual::Holds,
            "{property}: {report:#?}"
        );
    }
}

#[test]
fn function_and_next_diagnostics_point_to_the_canonical_spelling() {
    let prefix = "state phase[0..1]: 0..2\ninit { phase |-> 0 }\nfn foo(index: Int) -> Int { phase[index] }\n";
    assert_eq!(
        diagnostic(&format!(
            "{prefix}step {{ next {{}} }}\ninvariant bad {{ foo'(0) == 0 }}\n"
        )),
        "foo is a function and has no next state; only its result changes; write foo(0)'"
    );
    assert_eq!(
        diagnostic(&format!(
            "{prefix}fn bar() -> Int {{ phase[0] }}\nstep {{ next {{}} }}\ninvariant bad {{ bar()' == 0 }}\n"
        )),
        "bar() has no arguments, so it is not primed; declare derived bar = ... and write bar'"
    );
    assert_eq!(
        diagnostic(
            "state phase[0..1]: 0..2\ninit { phase |-> 0 }\nstep { next { phase[0]' = 1 } }\n"
        ),
        "an indexed write primes the state name; write phase'[0]"
    );
}

mod tool_tlc;
mod tool_z3;
