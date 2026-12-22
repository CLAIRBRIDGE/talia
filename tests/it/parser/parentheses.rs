use talia::{backend, check, format::format_checked, parser};

fn checked(source: &str) -> check::Checked {
    check::check(parser::parse("parentheses.tal", source).unwrap()).unwrap()
}

fn precedence_warnings(source: &str) -> Vec<String> {
    check::warnings(&checked(source))
        .into_iter()
        .filter(|warning| warning.kind == check::CheckWarningKind::NonCanonicalPrecedence)
        .map(|warning| warning.message)
        .collect()
}

#[test]
fn warns_and_formats_both_direct_conjunction_operands_of_disjunction() {
    let left = "const a = True\nconst b = True\nconst c = False\nconst value = a && b || c\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\n";
    assert_eq!(
        precedence_warnings(left),
        ["&& binds tighter than ||; write (a && b) || c"]
    );
    let right = "const a = True\nconst b = True\nconst c = False\nconst value = a || b && c\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\n";
    assert_eq!(
        precedence_warnings(right),
        ["&& binds tighter than ||; write a || (b && c)"]
    );

    let source = "const a = True\nconst b = True\nconst c = False\nconst d = False\nconst value = a && b || c && d\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\n";
    assert_eq!(
        precedence_warnings(source),
        ["&& binds tighter than ||; write (a && b) || (c && d)"]
    );

    let formatted = format_checked("parentheses.tal", source).unwrap();
    assert!(
        formatted.contains("const value = (a && b) || (c && d)"),
        "{formatted}"
    );
    assert_eq!(
        format_checked("parentheses.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn chained_implication_is_an_error_and_fmt_does_not_rewrite_it() {
    let source = "const p = True\nconst q = True\nconst r = False\nconst value = p => q => r\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\n";
    let parsed = parser::parse("implication-error.tal", source)
        .unwrap_err()
        .to_string();
    assert_eq!(
        parsed,
        "implication-error.tal:4:22: p => q => r is ambiguous; write p => (q => r) or (p => q) => r"
    );
    assert_eq!(
        format_checked("implication-error.tal", source)
            .unwrap_err()
            .to_string(),
        parsed
    );

    let nested = "const p = True\nconst q = True\nconst r = False\nconst value = !(p => q => r)\n";
    assert_eq!(
        parser::parse("nested-implication.tal", nested)
            .unwrap_err()
            .message,
        "p => q => r is ambiguous; write p => (q => r) or (p => q) => r"
    );
}

#[test]
fn keeps_authored_parentheses_and_leaves_unambiguous_precedence_alone() {
    let source = "const a = 1\nconst b = 2\nconst c = 3\nconst p = True\nconst q = False\nconst r = True\nconst arithmetic = a + b * c\nconst comparison = a > 0 && b > 0\nconst implication = p => q && r\nconst disjunction = p || q || r\nconst conjunction = p && q && r\nconst grouped_and = (p && q) || r\nconst grouped_left = (p => q) => r\nconst grouped_right = p => (q => r)\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\n";
    assert!(precedence_warnings(source).is_empty());

    let formatted = format_checked("parentheses.tal", source).unwrap();
    for expected in [
        "a + b * c",
        "a > 0 && b > 0",
        "p => q && r",
        "p || q || r",
        "p && q && r",
        "(p && q) || r",
        "(p => q) => r",
        "p => (q => r)",
    ] {
        assert!(
            formatted.contains(expected),
            "missing {expected}:\n{formatted}"
        );
    }
}

#[test]
fn finds_mixes_in_every_expression_body() {
    let source = "const a = True\nconst b = True\nconst c = False\nderived mixed = a && b || c\nderived selected = {x in {1} | a && b || c}\nfn mixed_fn() -> Bool { a && b || c }\nstate flag: Bool\ninit { flag = False }\naction guarded {\n  require a && b || c\n  next { flag' = flag }\n}\nstep { guarded }\ninvariant property { a && b || c }\ninvariant let_block {\n  let mixed = a && b || c\n  mixed\n}\n";
    assert_eq!(precedence_warnings(source).len(), 6);

    let formatted = format_checked("parentheses.tal", source).unwrap();
    assert_eq!(formatted.matches("(a && b) || c").count(), 6, "{formatted}");
    assert_eq!(
        format_checked("parentheses.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn formats_spec_fairness_arguments() {
    let source = "const a = True\nconst b = True\nconst c = False\nstate flag: Bool\ninit { flag = False }\naction work(value: Bool) { require value\nnext { flag' = value } }\nstep { work(True) }\nspec main { fair work(a || b && c) }\n";
    assert_eq!(
        precedence_warnings(source),
        ["&& binds tighter than ||; write a || (b && c)"]
    );
    let formatted = format_checked("scenario-spec-parentheses.tal", source).unwrap();
    assert!(
        formatted.contains("spec main { fair work(a || (b && c)) }"),
        "{formatted}"
    );
    assert_eq!(
        format_checked("scenario-spec-parentheses.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn nested_mix_keeps_the_authors_outer_grouping() {
    let source = "const a = True\nconst b = True\nconst c = False\nconst d = False\nconst value = a && (b || c && d)\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\n";
    assert_eq!(
        precedence_warnings(source),
        ["&& binds tighter than ||; write b || (c && d)"]
    );
    let formatted = format_checked("parentheses.tal", source).unwrap();
    assert!(
        formatted.contains("const value = a && (b || (c && d))"),
        "{formatted}"
    );
}

#[test]
fn formatter_refuses_a_type_error_before_returning_a_rewrite() {
    let source = "const value = 1 && True || False\n";
    let error = format_checked("parentheses-error.tal", source)
        .expect_err("fmt must not rewrite an error")
        .to_string();
    assert!(
        error.contains("incompatible types: Bool and Int"),
        "{error}"
    );
}

#[test]
fn formatting_preserves_the_lowered_tla() {
    let source = "const a = True\nconst b = True\nconst c = False\nstate flag: Bool\ninit { flag = False }\nstep { next {} }\ninvariant mixed { a && b || c }\n";
    let before = backend::compile(&checked(source), "Parentheses").unwrap();
    let formatted = format_checked("parentheses.tal", source).unwrap();
    let after = backend::compile(&checked(&formatted), "Parentheses").unwrap();
    assert_eq!(before.artifacts.source, after.artifacts.source);
}

#[test]
fn option_narrowing_looks_through_parentheses() {
    let source = r#"
const keys = {0, 1}
state current: Int?
state parent[keys]: Int?
init {
  current = Some(1)
  parent |-> None
}
action keep {
  require (current != None)
  next { current' = Some(current.value) }
}
step { keep }
invariant implication { (current != None) => (current).value == 1 }
invariant conjunction { (option.has_value(current) && (parent[0]) != None) && parent[0].value == 1 }
invariant disjunction { (current == None) || current.value == 1 }
invariant conditional {
  if (option.has_value(current)) { current.value == 1 } else { True }
}
spec main {}
"#;
    check::check(parser::parse("narrowing.tal", source).unwrap()).unwrap();
}

#[test]
fn coalesce_and_conjunction_mixes_share_one_warning_kind_and_one_fmt_pass() {
    let source = "const a = True\nconst b = True\nconst c = False\nstate value: Int?\ninit { value = None }\nstep { next {} }\ninvariant mixed { a && b || (value ?? 1 + 2) == 3 }\nspec main {}\n";
    assert_eq!(
        precedence_warnings(source),
        [
            "&& binds tighter than ||; write (a && b) || (value ?? 1 + 2) == 3",
            "+ binds tighter than ??; write value ?? (1 + 2)",
        ]
    );
    let formatted = format_checked("parentheses.tal", source).unwrap();
    assert!(
        formatted.contains("invariant mixed { (a && b) || (value ?? (1 + 2)) == 3 }"),
        "{formatted}"
    );
    assert!(precedence_warnings(&formatted).is_empty());
    assert_eq!(
        format_checked("parentheses.tal", &formatted).unwrap(),
        formatted
    );
}

#[test]
fn grouped_coalesce_operands_are_not_mixes() {
    let source = "const a = True\nstate value: Int?\ninit { value = None }\nstep { next {} }\ninvariant grouped { ((value ?? 1) == 1 || a) && (value ?? (1 + 2)) > 0 }\nspec main {}\n";
    assert!(precedence_warnings(source).is_empty());

    let ambiguous = "const a = True\nstate value: Int?\ninit { value = None }\nstep { next {} }\ninvariant bad { a || (value ?? 1 == 1) }\nspec main {}\n";
    let error = check::check(parser::parse("ambiguous.tal", ambiguous).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert_eq!(
        error.message,
        "value ?? 1 == 1 is ambiguous; write (value ?? 1) == 1 or value ?? (1 == 1)"
    );
}
