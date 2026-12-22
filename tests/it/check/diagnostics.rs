use crate::support;
use support::*;
use talia::parser;

#[test]
fn incompatible_types_report_the_expected_type_before_the_found_type() {
    let base = "state x: Int\ninit { x = 0 }\nstep { next {} }\n";
    let action = "action a(v: Int) { next { x' = v } }\n";
    let map = "map.from_keys({1}, fn (v: Int) -> Int { v })";
    let cases = [
        (
            "constant annotation",
            "const bad: Int = True\n",
            "Int",
            "Bool",
        ),
        (
            "function argument",
            "fn f(v: Int) -> Int { v }\nconst bad = f(True)\n",
            "Int",
            "Bool",
        ),
        (
            "indirect function argument",
            "fn f(g: fn (Int) -> Int) -> Int { g(True) }\n",
            "Int",
            "Bool",
        ),
        (
            "lambda result",
            "const f = fn () -> Int { True }\n",
            "Int",
            "Bool",
        ),
        ("set membership", "const bad = True in {1}\n", "Int", "Bool"),
        (
            "list shape",
            "const bad = list.append(1, True)\n",
            "List(Bool)",
            "Int",
        ),
        (
            "list element",
            "const bad = list.append([1], True)\n",
            "Int",
            "Bool",
        ),
        ("Boolean set", "const bad = all({1})\n", "Bool", "Int"),
        ("Boolean list", "const bad = all([1])\n", "Bool", "Int"),
        (
            "deferred membership",
            "fn f(v) { True in v }\nfn g() { f({1}) }\n",
            "Int",
            "Bool",
        ),
        (
            "case pattern",
            "type Color {\n Red\n Blue\n}\nconst bad = case Red {\n True -> 1\n _ -> 0\n}\n",
            "Color",
            "Bool",
        ),
    ];
    let assert_order = |label, source: &str, expected, found| {
        let declarations = parser::parse("type-order.tal", source).unwrap();
        let error = talia::check::check(declarations).map(|_| ()).unwrap_err();
        assert_eq!(
            error.message,
            format!("incompatible types: {expected} and {found}"),
            "{label}"
        );
    };
    for (label, source, expected, found) in cases {
        assert_order(label, &format!("{source}{base}"), expected, found);
    }
    for (label, source) in [
        ("map membership", format!("const bad = True in {map}\n{base}")),
        ("map lookup", format!("const bad = {map}[True]\n{base}")),
        ("deferred map lookup", format!("fn f(v) {{ v[True] }}\nfn g() {{ f({map}) }}\n{base}")),
        ("enabled action", format!("{base}{action}invariant p {{ enabled a(True) }}\n")),
        ("fair action", format!("{base}{action}spec main {{ fair a(True) }}\n")),
        ("update argument", "state x: Int\ninit { x = 0 }\nupdate put(v: Int) { x' = v }\nstep { next { put(True) } }\n".into()),
    ] {
        assert_order(label, &source, "Int", "Bool");
    }
    for (name, expected) in [
        (
            "invalid/guard-not-boolean",
            "incompatible types: Bool and Int",
        ),
        (
            "invalid/action-argument-type",
            "incompatible types: Int and Bool",
        ),
        (
            "invalid/fixed-domain-value-type",
            "incompatible types: Bool and Int",
        ),
        (
            "invalid/record-field-type",
            "incompatible types: Bool and Int",
        ),
    ] {
        let error = talia::check::check(fixture(name)).map(|_| ()).unwrap_err();
        assert_eq!(error.message, expected, "{name}");
    }
}

#[test]
fn malformed_update_body_is_a_located_error_instead_of_a_panic() {
    let source = "update preserve(){{}}\naction advance{}";
    let declarations = parser::parse("malformed-update.tal", source).unwrap();
    let error = talia::check::check(declarations).map(|_| ()).unwrap_err();
    assert_eq!(error.span.file, "malformed-update.tal");
    assert!(!error.message.is_empty());
}

#[test]
fn unknown_names_point_to_the_authored_identifier() {
    let error = compile(fixture("invalid/unknown-name"))
        .map(|_| ())
        .unwrap_err();
    assert!(error.message.contains("unknown"));
    assert!(
        error
            .span
            .file
            .ends_with("fixtures/invalid/unknown-name.tal")
    );
    assert_eq!((error.span.line, error.span.column), (4, 11));
}

fn source_named(file: &str) -> talia::emit::Build {
    let source = include_str!("../../compiler/fixtures/valid/named-action.tal");
    compile(parser::parse(file, source).unwrap()).unwrap()
}

#[test]
fn action_names_and_provenance_survive_arbitrary_filenames() {
    let build = source_named("unrelated-name.tal");
    assert!(build.source.contains("action_announce("));
    assert!(
        build
            .mappings
            .iter()
            .any(|(_, name, span)| name == "announce" && span.file == "unrelated-name.tal")
    );
}

#[test]
fn filenames_cannot_inject_tla_statements() {
    let file = "odd\nASSUME FALSE\nname.tal";
    let build = source_named(file);
    assert!(!build.source.contains("\nASSUME FALSE\n"));
    assert_eq!(build.declarations[0].2.file, file);
}

#[test]
fn raw_string_control_characters_get_source_diagnostics() {
    let source = "state value\ninit { value = \"a\0b\" }\nstep { next {} }\n";
    let error = compile(parser::parse("control.tal", source).unwrap())
        .map(|_| ())
        .unwrap_err();
    assert!(
        error
            .message
            .contains("string character U+0000 is unsupported")
    );
    assert_eq!((error.span.line, error.span.column), (2, 16));
}

#[test]
fn unicode_source_paths_stay_in_metadata_and_are_escaped_in_target_diagnostics() {
    let source = include_str!("../../fixtures/contracts/modulo_zero.tal");
    let name = "模型\u{007f}.tal";
    let build = compile(parser::parse(name, source).unwrap()).unwrap();
    assert!(
        build
            .declarations
            .iter()
            .all(|(_, _, span)| span.file == name)
    );
    assert!(build.source.is_ascii());
    assert!(build.source.contains("u{6a21}"));
}

#[test]
fn fragment_overlap_reports_both_write_locations() {
    let error = compile(fixture("invalid/fragment-overlap"))
        .map(|_| ())
        .unwrap_err();
    assert_eq!((error.span.line, error.span.column), (3, 20));
    assert!(error.message.contains("first write at"));
    assert!(error.message.contains(":6:5"));
}

#[test]
fn checker_errors_point_at_the_authored_construct() {
    for (name, line, column, message) in [
        (
            "case-unknown-pattern",
            11,
            5,
            "unknown case constructor Missing",
        ),
        ("case-arm-type", 11, 14, "incompatible types"),
        ("duplicate-case", 7, 2, "duplicate case pattern"),
        (
            "wildcard-not-last",
            6,
            2,
            "wildcard must be the last case arm",
        ),
        (
            "nonexhaustive-case",
            9,
            3,
            "non-exhaustive case; missing Done",
        ),
        ("duplicate-constructor", 1, 1, "ambiguous constructor Ready"),
        ("duplicate-let", 4, 3, "duplicate local binding count"),
        ("nested-binder-shadow", 5, 40, "duplicate local binding id"),
        (
            "choose-binder-shadows-parameter",
            5,
            10,
            "duplicate local binding id",
        ),
        ("duplicate-parameter", 1, 22, "duplicate parameter"),
        (
            "builtin-arity-before-arguments",
            4,
            21,
            "wrong argument count for min",
        ),
        (
            "function-value",
            5,
            18,
            "function values cannot be compared",
        ),
        (
            "empty-set-untyped",
            1,
            1,
            "cannot infer a complete type for items",
        ),
        (
            "recursive-helper",
            1,
            26,
            "recursive call to `loop` must shrink a parameter",
        ),
        ("builtin-map-key", 5, 21, "incompatible types"),
        ("set-mismatched-elements", 1, 13, "incompatible types"),
        ("fixed-domain-value-type", 2, 8, "incompatible types"),
        ("index-scalar-state", 3, 15, "incompatible types"),
        ("record-field-type", 5, 44, "incompatible types"),
        (
            "record-unknown-field",
            6,
            50,
            "unknown field code for record Reply",
        ),
        (
            "record-access-unknown-field",
            7,
            16,
            "unknown field code on record Reply",
        ),
        (
            "record-missing-field",
            6,
            16,
            "missing record fields for Reply",
        ),
        ("list-append-type", 3, 24, "incompatible types"),
        ("list-mismatched-elements", 2, 17, "incompatible types"),
        ("guard-not-boolean", 4, 11, "incompatible types"),
        ("choose-domain-not-set", 4, 19, "incompatible types"),
        ("update-constant", 4, 15, "limit is not state"),
        ("branch-wrong-arity", 8, 8, "wrong argument count for pick"),
        ("action-argument-type", 6, 15, "incompatible types"),
        ("missing-next", 3, 1, "needs a transition"),
        ("empty-action", 3, 1, "needs a transition"),
        ("empty-branch", 3, 1, "needs a transition"),
        ("empty-inline-action", 5, 5, "needs a transition"),
        ("sequential-next", 5, 3, "multiple transitions on one path"),
        ("unguarded-choice", 5, 5, "needs action { ... }"),
        ("duplicate-write", 6, 5, "first write at"),
        ("whole-map-overlap", 6, 5, "first write at"),
        ("inconsistent-update", 3, 15, "incompatible types"),
        ("init-choice-domain-not-set", 3, 18, "incompatible types"),
        ("init-duplicate-path", 7, 5, "assigned more than once"),
        ("fair-property", 6, 8, "is not an action"),
        ("fairness-unknown", 5, 8, "unknown name absent"),
        (
            "fairness-wrong-arity",
            6,
            8,
            "wrong argument count for advance",
        ),
        ("unknown-allow", 5, 3, "unknown allow value Explosion"),
        (
            "spec-expectation-unknown",
            5,
            3,
            "unknown property missing_property",
        ),
        (
            "spec-expectation-conflict",
            7,
            3,
            "conflicting expectations",
        ),
        ("wrong-outcome", 7, 3, "incompatible with the property kind"),
        ("scenario-wrong-type", 5, 28, "incompatible types"),
        ("scenario-set-wrong-type", 7, 26, "incompatible types"),
        (
            "scenario-unknown-constructor",
            7,
            27,
            "unknown enum constructor PerQueri",
        ),
        ("scenario-missing", 5, 1, "missing required parameter count"),
    ] {
        let error = compile(fixture(&format!("invalid/{name}")))
            .map(|_| ())
            .expect_err(name);
        assert!(error.message.contains(message), "{name}: {error}");
        assert!(
            error.span.file.ends_with(&format!("invalid/{name}.tal")),
            "{name}: {error}"
        );
        assert_eq!(
            (error.span.line, error.span.column),
            (line, column),
            "{name}: {error}"
        );
    }
}

fn native_error(path: &str) -> String {
    let source = std::fs::read_to_string(path).unwrap();
    let checked = talia::check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    let report = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    report.jobs[0].error.clone().unwrap()
}

#[test]
fn runtime_assertions_point_at_the_authored_update_in_both_engines() {
    for (fixture, expected) in [
        (
            "indexed_domain_violation",
            "Talia tests/fixtures/contracts/indexed_domain_violation.tal:3:15: indexed update is outside the fixed domain",
        ),
        (
            "dynamic_overlap",
            "Talia tests/fixtures/contracts/dynamic_overlap.tal:6:5: indexed update targets overlap; first write at tests/fixtures/contracts/dynamic_overlap.tal:5:5",
        ),
        (
            "missing_initial_key",
            "Talia tests/fixtures/contracts/missing_initial_key.tal:2:8: flags does not have its declared fixed key set",
        ),
        (
            "replacement_removes_key",
            "Talia tests/fixtures/contracts/replacement_removes_key.tal:3:15: flags does not have its declared fixed key set",
        ),
        (
            "fixed_domain_replacement_violation",
            "Talia tests/fixtures/contracts/fixed_domain_replacement_violation.tal:6:21: d does not have its declared fixed key set",
        ),
    ] {
        let path = format!("tests/fixtures/contracts/{fixture}.tal");
        assert_eq!(native_error(&path), expected);
        let build = compile(parse_file(&path)).unwrap();
        let message = expected.trim_start_matches("Talia ");
        assert!(
            build.source.contains(&format!("\"Talia {message}\"")),
            "{fixture}: generated Assert message"
        );
    }
}
