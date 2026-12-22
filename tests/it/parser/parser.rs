use std::{fs, path::Path};
use talia::{ast::*, parser};

#[test]
fn executable_grammar_parses_readable_valid_fixtures() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for directory in ["tests/compiler/fixtures/valid", "tests/fixtures/contracts"] {
        for entry in fs::read_dir(root.join(directory)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|extension| extension == "tal") {
                parser::parse(&path.to_string_lossy(), &fs::read_to_string(&path).unwrap())
                    .unwrap();
            }
        }
    }
    for name in ["precedence", "layout", "quantifiers", "binder-linebreak"] {
        let path = root.join(format!("tests/compiler/fixtures/grammar/{name}.tal"));
        parser::parse(name, &fs::read_to_string(path).unwrap()).unwrap();
    }
}

#[test]
fn case_arrow_diagnostic_ignores_hash_comments() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/grammar/comment-arrow.tal");
    let source = fs::read_to_string(&path).unwrap();
    parser::parse(&path.to_string_lossy(), &source).unwrap();

    let trailing = "state x: Int # x -> {1, 2}\ninit { x = 0 }\nstep { next {} }\n";
    parser::parse("trailing-comment-arrow.tal", trailing).unwrap();
}

#[test]
fn executable_grammar_rejects_documented_layout_errors() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for name in ["comma-updates", "keyword-binding", "pipeline", "semicolon"] {
        let path = root.join(format!("tests/compiler/fixtures/grammar/{name}.tal"));
        assert!(
            parser::parse(name, &fs::read_to_string(path).unwrap()).is_err(),
            "{name}"
        );
    }
}

#[test]
fn parse_errors_use_user_facing_messages() {
    for (source, message, location) in [
        (
            "state count: Int\ninit { ! }\n",
            "unexpected `!`, expected an expression or `choose`",
            (2, 8),
        ),
        (
            "const value =\n",
            "unexpected end of input, expected an expression",
            (2, 1),
        ),
        (
            "wat value = 1\n",
            "unexpected `wat`, expected a declaration",
            (1, 1),
        ),
        (
            "state count: Int\ninit { count = 0 }\nstep { choose ! {} }\n",
            "unexpected `!`, expected `{` or a binder",
            (3, 15),
        ),
        (
            "state count: Int\ninit { count = 0\n",
            "unexpected end of input, expected `}`",
            (3, 1),
        ),
        (
            "const value = 1 ! 2\n",
            "unexpected `!`, expected `'`, `(`, `[`, `.`, `<=>`, or ...",
            (1, 17),
        ),
    ] {
        let error = parser::parse("broken.tal", source).unwrap_err();
        assert_eq!(error.message, message, "{source}");
        assert_eq!((error.span.line, error.span.column), location, "{source}");
    }
}

#[test]
fn generated_parse_errors_do_not_leak_pest_rule_names() {
    fn assert_readable(source: &str, label: &str) {
        let message = parser::parse(label, source).unwrap_err().message;
        let leaked = message
            .split(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
            .find(|word| {
                word.contains('_')
                    || matches!(
                        *word,
                        "EOI" | "WHITESPACE" | "COMMENT" | "prefix" | "postfix" | "program"
                    )
            });
        assert_eq!(leaked, None, "{label}: {message}");
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (fixture, marker) in [
        (
            "tests/compiler/fixtures/grammar/precedence.tal",
            "const implication     = (False =>",
        ),
        (
            "tests/compiler/fixtures/valid/message-patterns.tal",
            "Promise(",
        ),
        ("tests/fixtures/contracts/swap.tal", "  next {"),
        (
            "tests/compiler/fixtures/valid/guarded-choice.tal",
            "  choose {",
        ),
    ] {
        let source = fs::read_to_string(root.join(fixture)).unwrap();
        let end = source.find(marker).unwrap() + marker.len();
        assert_readable(&source[..end], fixture);
    }

    for (index, source) in [
        "state count\ninit { ! }\nstep { next {} }\n",
        "const value = 1 ? 2\n",
        "type Flag { ? }\n",
        "scenario main { @ }\n",
        "step { choose ! {} }\n",
    ]
    .into_iter()
    .enumerate()
    {
        assert_readable(source, &format!("stray-{index}.tal"));
    }
}

#[test]
fn chained_implication_names_both_groupings() {
    let error =
        parser::parse("precedence.tal", "const result = False => True => False\n").unwrap_err();
    assert_eq!(
        error.message,
        "False => True => False is ambiguous; write False => (True => False) or (False => True) => False"
    );
}

#[test]
fn coalescing_is_right_associative_and_tighter_than_comparisons() {
    let declarations = parser::parse(
        "coalesce.tal",
        "const chain = a ?? b ?? c\nconst compared = o ?? d == root\n",
    )
    .unwrap();
    let DeclKind::Const(chain, _) = &declarations[0].kind else {
        unreachable!()
    };
    assert!(matches!(
        &chain.kind,
        ExprKind::Binary(operator, _, right)
            if operator == "??"
                && matches!(&right.kind, ExprKind::Binary(operator, _, _) if operator == "??")
    ));
    let DeclKind::Const(compared, _) = &declarations[1].kind else {
        unreachable!()
    };
    assert!(matches!(
        &compared.kind,
        ExprKind::Binary(operator, left, _)
            if operator.ends_with("==")
                && matches!(&left.kind, ExprKind::Binary(operator, _, _) if operator == "??")
    ));
}

#[test]
fn constructor_puns_preserve_calls_until_the_constructor_is_known() {
    let declarations = parser::parse(
        "puns.tal",
        "const all_bare = Accepted(acceptor, ballot, value)\nconst mixed = Accepted(acceptor, ballot: ballot, value)\n",
    )
    .unwrap();
    let DeclKind::Const(all_bare, _) = &declarations[0].kind else {
        panic!("all-bare constructor")
    };
    assert!(matches!(
        &all_bare.kind,
        ExprKind::Call(callee, arguments)
            if matches!(&callee.kind, ExprKind::Name(name) if name == "Accepted")
                && arguments.len() == 3
    ));
    let DeclKind::Const(mixed, _) = &declarations[1].kind else {
        panic!("mixed constructor")
    };
    let ExprKind::Record { fields, .. } = &mixed.kind else {
        panic!("mixed form desugars while parsing")
    };
    assert!(matches!(&fields[0].1.kind, ExprKind::Name(name) if name == "acceptor"));
    assert!(matches!(&fields[2].1.kind, ExprKind::Name(name) if name == "value"));
}

#[test]
fn equivalence_is_weaker_than_implication_and_arrows_remain_distinct() {
    let declarations = parser::parse(
        "operators.tal",
        "const p = True <=> False => True || False\nconst q = 1 <= 2\n",
    )
    .unwrap();
    let DeclKind::Const(value, _) = &declarations[0].kind else {
        panic!()
    };
    let ExprKind::Binary(op, _, right) = &value.kind else {
        panic!()
    };
    assert_eq!(op, "<=>");
    assert!(matches!(&right.kind, ExprKind::Binary(op, _, _) if op == "=>"));
    assert!(parser::parse("old.tal", "const p = True implies False").is_err());
    assert!(parser::parse("name.tal", "const implies = True").is_ok());
}

#[test]
fn spans_use_utf16_offsets_for_editor_protocols() {
    let source = "const label = \"😀\"\nstate count";
    let declarations = parser::parse("unicode.tal", source).unwrap();
    let byte_start = source.find("state").unwrap();
    assert_eq!(
        declarations[1].span.start,
        source[..byte_start].encode_utf16().count()
    );
    assert_eq!(declarations[1].span.line, 2);
    assert_eq!(declarations[1].span.column, 1);
}

#[test]
fn precedence_preserves_arithmetic_logic_and_indexing() {
    let source = include_str!("../../compiler/fixtures/grammar/precedence.tal");
    let declarations = parser::parse("precedence.tal", source).unwrap();
    let constants: std::collections::BTreeMap<_, _> = declarations
        .iter()
        .filter_map(|decl| {
            if let DeclKind::Const(value, _) = &decl.kind {
                Some((decl.name.as_str(), value))
            } else {
                None
            }
        })
        .collect();
    for (name, operator, inner, on_left) in [
        ("arithmetic", "+", "*", false),
        ("domain", "..", "+", false),
        ("subtraction", "-", "-", true),
        ("implication", "=>", "=>", true),
        ("conjunction", "||", "&&", false),
    ] {
        let ExprKind::Binary(op, left, right) = &constants[name].kind else {
            panic!("{name}")
        };
        assert_eq!(op, operator, "{name}");
        let child = if on_left { left } else { right };
        let child = match &child.kind {
            ExprKind::Parenthesized(inner) => inner.as_ref(),
            _ => child.as_ref(),
        };
        assert!(
            matches!(&child.kind, ExprKind::Binary(op, _, _) if op == inner),
            "{name}"
        );
    }
    assert!(
        matches!(&constants["negative_lookup"].kind, ExprKind::Unary(op, value)
        if op == "-" && matches!(&value.kind, ExprKind::Index(_, _)))
    );
}

#[test]
fn reserved_words_in_value_positions_are_rejected_by_name() {
    for (source, column) in [
        ("const value = next", 15),
        ("const value = f(in)", 17),
        ("invariant p { require }", 15),
    ] {
        let error = parser::parse("reserved.tal", source).unwrap_err();
        assert!(
            error
                .message
                .contains("is a reserved keyword and cannot be used as a name"),
            "{source}: {error}"
        );
        assert_eq!(
            (error.span.line, error.span.column),
            (1, column),
            "{source}"
        );
    }
}

#[test]
fn callback_arguments_may_break_after_the_parenthesis() {
    parser::parse(
        "callback.tal",
        "const value = any(\n  ids,\n  fn(id) { True },\n)\n",
    )
    .unwrap();
}

#[test]
fn earlier_draft_forms_are_rejected() {
    for source in [
        "spec main { initially(init) }\n",
        "spec main(state as trace) {}\n",
        "const value = state[0]\n",
        "const value = True --> False\n",
        "@expect Holds\ninvariant ready { True }\n",
        "@allow Deadlock\nspec main {}\n",
        "scenario small main {}\n",
        "branch group { next {} }\n",
        "state x: Int\ninit { x = 0 }\naction go { next { x = 1 } }\nstep { go }\n",
        "state x: Int\ninit { x = 0 }\naction go { next(x: 1) }\nstep { go }\n",
        "const value = fair(work)\n",
    ] {
        assert!(parser::parse("draft.tal", source).is_err(), "{source}");
    }
    let source = "const bad = strong_fair(work)\nstate count: Int\ninit { count = 0 }\nstep { next {} }\nspec main {}\n";
    let declarations = parser::parse("draft.tal", source).unwrap();
    assert!(talia::check::check(declarations).is_err());
}

#[test]
fn declaration_keywords_are_not_values() {
    for keyword in ["state", "init", "step"] {
        let source = format!("const value = {keyword}\n");
        let error = parser::parse("keyword.tal", &source).unwrap_err();
        assert_eq!(
            error.message,
            format!("{keyword} is a keyword, not a value")
        );
    }
}

#[test]
fn strings_end_at_the_line_boundary() {
    let error = parser::parse("string.tal", "const value = \"first\nsecond\"\n").unwrap_err();
    assert_eq!(error.message, "string not closed on this line");
}

#[test]
fn comparisons_cannot_be_chained() {
    for operator in ["==", "!=", "<", ">", "<=", ">=", "in", "subseteq"] {
        let source = format!("const value = a {operator} b {operator} c\n");
        let error = parser::parse("comparison.tal", &source).unwrap_err();
        assert_eq!(
            error.message,
            "comparisons cannot be chained; write a == b && b == c, or (a == b) == c",
            "{operator}"
        );
    }
    parser::parse("grouped.tal", "const value = (a == b) == c\n").unwrap();
}

#[test]
fn braces_after_case_arrows_are_blocks() {
    let error = parser::parse(
        "case.tal",
        "const value = case True {\n  True -> {1, 2}\n  False -> { {} }\n}\n",
    )
    .unwrap_err();
    assert_eq!(
        error.message,
        "braces after -> start a block; for a set, write { {1, 2} }"
    );
    parser::parse(
        "case.tal",
        "const value = case True {\n  True -> { {1, 2} }\n  False -> { {} }\n}\n",
    )
    .unwrap();
}

#[test]
fn comprehension_pipe_is_a_set_filter() {
    let declarations =
        parser::parse("filter.tal", "const positive = {x in values | x > 0}\n").unwrap();
    let DeclKind::Const(
        Expr {
            kind: ExprKind::SetFilter { .. },
            ..
        },
        _,
    ) = &declarations[0].kind
    else {
        panic!("set filter")
    };
}

#[test]
fn quantifier_braces_are_body_blocks() {
    let declarations = parser::parse(
        "quantifier.tal",
        "const value = all item in items { {1, 2} }\n",
    )
    .unwrap();
    let DeclKind::Const(
        Expr {
            kind: ExprKind::Quant { value, .. },
            ..
        },
        _,
    ) = &declarations[0].kind
    else {
        panic!("quantifier")
    };
    assert!(matches!(
        &value.value.kind,
        ExprKind::Call(callee, arguments)
            if matches!(&callee.kind, ExprKind::Member(_, member) if member == "of")
                && arguments.len() == 2
    ));
}

#[test]
fn filtered_set_images_keep_their_predicate_with_the_image() {
    let declarations = parser::parse(
        "image.tal",
        "const values = {item + 1 for item in items | item > 0}\n",
    )
    .unwrap();
    let DeclKind::Const(
        Expr {
            kind: ExprKind::SetMap {
                binders, predicate, ..
            },
            ..
        },
        _,
    ) = &declarations[0].kind
    else {
        panic!("set image")
    };
    assert_eq!(binders.len(), 1);
    assert!(predicate.is_some());
}

#[test]
fn binder_lists_desugar_quantifiers_and_preserve_tuple_key_forms() {
    let declarations = parser::parse(
        "binders.tal",
        "const value = all left, right in values, later in 1..left { right == later }\n",
    )
    .unwrap();
    let DeclKind::Const(
        Expr {
            kind: ExprKind::Quant { value, .. },
            ..
        },
        _,
    ) = &declarations[0].kind
    else {
        panic!("outer quantifier")
    };
    let ExprKind::Quant { value, .. } = &value.value.kind else {
        panic!("grouped second quantifier")
    };
    assert!(matches!(value.value.kind, ExprKind::Quant { .. }));

    let filter = parser::parse(
        "filter.tal",
        "const pairs = {left in {1}, right in {2} | left < right}\n",
    )
    .unwrap();
    let DeclKind::Const(
        Expr {
            kind: ExprKind::SetFilter { binders, .. },
            ..
        },
        _,
    ) = &filter[0].kind
    else {
        panic!("set filter")
    };
    assert_eq!(binders.len(), 2);

    let map = parser::parse(
        "map.tal",
        "const pairs = {left in {1}, right in {2} |-> left + right}\n",
    )
    .unwrap();
    let DeclKind::Const(
        Expr {
            kind: ExprKind::Map { binders, .. },
            ..
        },
        _,
    ) = &map[0].kind
    else {
        panic!("map from keys")
    };
    assert_eq!(binders.len(), 2);
}

#[test]
fn value_quantifiers_accept_collection_expressions_and_filters() {
    for source in [
        "const value = all flags\n",
        "const value = any [True, False]\n",
        "const value = all {flag[node] for node in nodes}\n",
        "const value = any {flag in flags | flag}\n",
    ] {
        let declarations = parser::parse("values.tal", source).unwrap();
        let DeclKind::Const(
            Expr {
                kind: ExprKind::Call(_, arguments),
                ..
            },
            _,
        ) = &declarations[0].kind
        else {
            panic!("value quantifier: {source}")
        };
        assert_eq!(arguments.len(), 1, "{source}");
    }
}

#[test]
fn earlier_draft_binder_quantifiers_are_rejected() {
    for source in [
        "const value = all(n in nodes | p)\n",
        "const value = any(Pair(left, right) in pairs | left != right)\n",
    ] {
        assert!(parser::parse("draft.tal", source).is_err(), "{source}");
    }
}
