use talia::{
    ast::{DeclKind, ExprKind, StmtKind},
    parser,
};

fn text_at(text: &str, span: &talia::ast::Span) -> String {
    String::from_utf16(&text.encode_utf16().collect::<Vec<_>>()[span.start..span.end]).unwrap()
}

#[test]
fn qualified_names_and_balanced_chains_keep_utf16_spans() {
    let source = "# 😀é\nspace.value";
    let expr = parser::parse_expression("names.tal", source).unwrap();
    let ExprKind::Member(namespace, _) = &expr.kind else {
        panic!("member")
    };
    assert_eq!(text_at(source, &namespace.span), "space");
    assert_eq!((namespace.span.line, namespace.span.column), (2, 1));

    let source = "# 😀é\nTrue && False && True && False";
    let expr = parser::parse_expression("chain.tal", source).unwrap();
    assert_eq!(
        text_at(source, &expr.span),
        "True && False && True && False"
    );
    let ExprKind::Binary(_, left, right) = &expr.kind else {
        panic!("binary")
    };
    assert_eq!(text_at(source, &left.span), "True && False");
    assert_eq!(text_at(source, &right.span), "True && False");
}

#[test]
fn qualified_indexed_write_targets_keep_utf16_spans() {
    let source = "# 😀é\nstep { next { space.values'[0] = 1 } }\n";
    let declarations = parser::parse("target.tal", source).unwrap();
    let DeclKind::Step(body) = &declarations[0].kind else {
        panic!("step")
    };
    let StmtKind::Next(next) = &body[0].kind else {
        panic!("next")
    };
    let target = &next.updates[0].target;
    assert_eq!(text_at(source, &target.span), "space.values'[0]");
    let ExprKind::Index(member, key) = &target.kind else {
        panic!("index")
    };
    assert_eq!(text_at(source, &key.span), "0");
    let ExprKind::Member(namespace, _) = &member.kind else {
        panic!("member")
    };
    assert_eq!(text_at(source, &namespace.span), "space");
}

#[test]
fn keyword_references_are_rejected_inside_grouping_and_after() {
    for source in [
        "(state)",
        "((init))",
        "(step)'",
        "((state))'",
        "True && (step)",
    ] {
        let error = parser::parse_expression("keyword.tal", source).unwrap_err();
        assert!(
            error.message.contains("is a keyword, not a value"),
            "{source}: {error}"
        );
    }
    parser::parse_expression("value.tal", "(value)'").unwrap();
}

#[test]
fn deep_grouping_ignores_hash_comments_and_preserves_floor_division() {
    for value in ["1", "8 // 2", "\"(not a delimiter)\""] {
        let source = format!(
            "{}{value} # {}\n{}",
            "(".repeat(65),
            ")".repeat(65),
            ")".repeat(65)
        );
        let expr = parser::parse_expression("deep.tal", &source).unwrap();
        let ExprKind::Parenthesized(inner) = &expr.kind else {
            panic!("group")
        };
        let expected = parser::parse_expression("plain.tal", value).unwrap();
        assert_eq!(
            std::mem::discriminant(&inner.kind),
            std::mem::discriminant(&expected.kind)
        );
        assert_eq!(expr.span.end, source.encode_utf16().count());
    }
}
