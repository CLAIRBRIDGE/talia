use crate::support;
use talia::{check, parser};

fn source(name: &str) -> String {
    std::fs::read_to_string(format!("tests/fixtures/correctness/{name}.tal")).unwrap()
}

#[test]
fn compile_time_list_indices_are_zero_based() {
    let model = source("c3");
    for index in [0, 1] {
        let input = model.replace("[0, 1][0]", &format!("[0, 1][{index}]"));
        check::check(parser::parse("index.tal", &input).unwrap()).unwrap();
    }
    for index in [-1, 2] {
        let input = model.replace("[0, 1][0]", &format!("[0, 1][{index}]"));
        let error = check::check(parser::parse("index.tal", &input).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert!(error.message.contains("compile-time values"), "{error}");
        assert_eq!(error.span.file, "index.tal");
    }
}

#[test]
fn minimum_integer_modulo_negative_one_is_a_located_diagnostic() {
    for operation in [
        "(-9223372036854775807 - 1) % -1",
        "int.mod((-9223372036854775807 - 1), -1)",
    ] {
        let input = source("c7").replace("(-9223372036854775807 - 1) % -1", operation);
        let error = check::check(parser::parse("modulo.tal", &input).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert!(error.message.contains("compile-time values"), "{error}");
        assert_eq!(
            (error.span.file.as_str(), error.span.line),
            ("modulo.tal", 5)
        );
    }
}

#[test]
fn infix_set_operations_are_available_to_fairness_constants() {
    for operation in [
        "{1} union {2}",
        "{1, 2, 3} intersect {1, 2}",
        "{1, 2, 3} - {3}",
    ] {
        let input = source("c8").replace("{1} union {2}", operation);
        check::check(parser::parse("sets.tal", &input).unwrap()).unwrap();
    }
}

#[test]
fn nested_constant_calls_do_not_count_as_recursion() {
    check::check(support::parse_file("tests/fixtures/correctness/c24.tal")).unwrap();
}

#[test]
fn structural_recursion_requires_a_proven_strict_shrink() {
    for argument in ["n - 0", "n - (-1)", "n - k", "n"] {
        let input = format!(
            "fn countdown(n: Int, k: Int) -> Int {{ if n == 0 {{ 0 }} else {{ countdown({argument}, k) }} }}\n"
        );
        let error = check::check(parser::parse("shrink.tal", &input).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert!(error.message.contains("must shrink a parameter"), "{error}");
        assert!(error.message.contains("n"), "{error}");
    }
    for body in [
        "if s == {} { 0 } else { count(s - t, t, x) }",
        "if s == {} { 0 } else { count(s - {x}, t, x) }",
        "if s == {} { 0 } else { let y = pick t\ncount(s - {y}, t, y) }",
        "if s == {} { 0 } else { case Some(1) {\nSome(y) -> count(s - {y}, t, y)\nNone -> 0\n} }",
    ] {
        let input = format!("fn count(s: Set(Int), t: Set(Int), x: Int) -> Int {{ {body} }}\n");
        let error = check::check(parser::parse("shrink.tal", &input).unwrap())
            .map(|_| ())
            .unwrap_err();
        assert!(error.message.contains("must shrink a parameter"), "{error}");
        assert!(error.message.contains("s"), "{error}");
    }
    for input in [
        "fn count(n: Int) -> Int { if n == 0 { 0 } else { count(n - 1) } }",
        "fn count(s: Set(Int)) -> Int { if s == {} { 0 } else { let x = pick s\ncount(s - {x}) } }",
        "fn count(s: Set(Int)) -> Bool { all x in s { count(s - {x}) } }",
        "fn count(s: Set(Int)) -> Int { if s == {} { 0 } else { count(s - {pick s}) } }",
    ] {
        let input = format!(
            "{input}\nstate unused: Int\ninit {{ unused = 0 }}\nstep {{ next {{}} }}\nspec main {{}}\n"
        );
        check::check(parser::parse("shrink.tal", &input).unwrap()).unwrap();
    }
}
