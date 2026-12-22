use super::*;

#[test]
fn adjacent_units_keep_bodies_spans_and_projection() {
    for (body, expected, bodies) in [
        (
            "W == 4 H == 5\nUse == <<W, H>>",
            vec!["W", "H", "Use"],
            vec![("W", "4"), ("H", "5")],
        ),
        (
            "A == 1 B == A C == B\nUse == C",
            vec!["A", "B", "C", "Use"],
            vec![("A", "1"), ("B", "A"), ("C", "B")],
        ),
        (
            "Id(p) == p Answer == Id(TRUE)\nUse == Answer",
            vec!["Id", "Answer", "Use"],
            vec![("Id", "p"), ("Answer", "Id(TRUE)")],
        ),
        (
            "VARIABLE x Identity == x\nUse == Identity",
            vec!["var:x", "Identity", "Use"],
            vec![("Identity", "x")],
        ),
        (
            "A == LET B == TRUE C == B IN C\n  D == (A)\nUse == D",
            vec!["A", "D", "Use"],
            vec![("A", "LET B == TRUE C == B IN C"), ("D", "(A)")],
        ),
    ] {
        let source = raw(
            "Adjacent",
            &format!("---- MODULE Adjacent ----\n{body}\n====\n"),
        );
        let module = &source.modules[0];
        assert_eq!(order(module), expected);
        for (name, body) in bodies {
            assert_eq!(source.slice(&definition(module, name).body.span), body);
        }
        spans(&source, module);
        compatible(&source);
    }
}

#[test]
fn semantic_columns_preserve_byte_ranges_and_executable_columns() {
    let text = "---- MODULE Columns ----\nBad ==\t(* 😀 *) Missing\n====\n";
    let ordinary = raw("Columns", text);
    let semantic = RawSource::parse_semantic("Columns.tla", text).unwrap();
    let original = ordinary
        .tokens
        .iter()
        .find(|t| t.token.is_word("Missing"))
        .unwrap();
    let measured = semantic
        .tokens
        .iter()
        .find(|t| t.token.is_word("Missing"))
        .unwrap();
    assert_eq!(original.span.bytes, measured.span.bytes);
    assert_eq!(
        ordinary.slice(&original.span),
        semantic.slice(&measured.span)
    );
    assert_eq!(original.span.at.col, 16);
    assert_eq!(measured.span.at.col, 18);
    compatible(&ordinary);
}

#[test]
fn boundaries_and_spans() {
    let text = "(* λ before source *)\r\n---- MODULE Spans ----\r\n\
        CONSTANT C\r\n\
        A == \"λ \\\" text\" \\* trailing comment  \r\n\
        B == (* nested (* P:: X!1 *) *) (P:: C)\r\n\
        THEOREM T == TRUE BY DEF A\r\n\
        After == TRUE\r\n====\r\n";
    let source = raw("Spans", text);
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        ["const:C", "A", "B", "THEOREM:T", "proof", "After"]
    );
    let label = &definition(module, "B").body.labels[0];
    assert_eq!(source.slice(&label.header), "P::");
    assert_eq!(source.slice(&label.body), "C");
    assert!(definition(module, "B").body.selectors.is_empty());
    assert_eq!(source.slice(&module.units[4].span), "BY DEF A");
    for token in &source.tokens {
        assert!(source.text.is_char_boundary(token.span.bytes.start));
        assert!(source.text.is_char_boundary(token.span.bytes.end));
        assert!(!source.slice(&token.span).is_empty());
        let prefix = &text[..token.span.bytes.start];
        assert_eq!(
            token.span.at.line,
            prefix.bytes().filter(|b| *b == b'\n').count() + 1
        );
        assert_eq!(
            token.span.at.col,
            prefix.rsplit('\n').next().unwrap().chars().count() + 1
        );
        if let crate::tla_input::lexer::Tok::Comment(body) = &token.token.tok {
            assert_eq!(source.slice(&token.span), format!("\\*{body}"));
        }
    }
    assert_eq!(
        source.slice(&definition(module, "A").body.span),
        "\"λ \\\" text\""
    );
    spans(&source, module);
    compatible(&source);
}

#[test]
fn nested_blocks_and_let_recursive_headers() {
    let text = "---- MODULE Outer ----\nCONSTANT N\n\
        ---- MODULE Inner ----\nVARIABLE x\n\
        ---- MODULE Deep ----\nCONSTANT Op(_)\n====\n\
        Inside == x\n====\n\
        F == LET RECURSIVE Sum(_), Pair(_, _)\n\
          Sum(n) == n\n  Pair(n, m) == n\n  IN Sum(N)\n\
        LOCAL INSTANCE L\n\
        After == TRUE\n====\n";
    let source = raw("Outer", text);
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        ["const:N", "module:Inner", "F", "INSTANCE", "After"]
    );
    let RawUnitKind::InnerModule(inner) = &module.units[1].kind else {
        panic!()
    };
    assert_eq!(order(inner), ["var:x", "module:Deep", "Inside"]);
    let RawUnitKind::InnerModule(deep) = &inner.units[1].kind else {
        panic!()
    };
    assert_eq!(order(deep), ["const:Op"]);
    let header = &definition(module, "F").body.recursive[0];
    assert_eq!(source.slice(&header.span), "RECURSIVE Sum(_), Pair(_, _)");
    assert_eq!(
        header.names.iter().map(|d| d.arity).collect::<Vec<_>>(),
        [1, 2]
    );
    assert!(module.units[3].local);
    spans(&source, module);
    compatible(&source);
}

#[test]
fn selectors_keep_arguments_and_nested_shapes() {
    let text = "---- MODULE Selectors ----\n\
        Pick == I(0)!Op(1, 2)!1!2\n\
        Statement == Thm!:\n\
        TupleStep == Base!<<\n\
        Body == [r EXCEPT !.a = @]\n====\n";
    let source = raw("Selectors", text);
    let module = &source.modules[0];
    let selector = &definition(module, "Pick").body.selectors[0];
    assert_eq!(source.slice(&selector.span), "I(0)!Op(1, 2)!1!2");
    assert_eq!(source.slice(selector.arguments.as_ref().unwrap()), "(0)");
    assert_eq!(
        selector
            .steps
            .iter()
            .map(|s| s.spelling.as_str())
            .collect::<Vec<_>>(),
        ["Op", "1", "2"]
    );
    assert_eq!(
        source.slice(selector.steps[0].arguments.as_ref().unwrap()),
        "(1, 2)"
    );
    assert_eq!(
        definition(module, "Statement").body.selectors[0].steps[0].spelling,
        ":"
    );
    assert_eq!(
        definition(module, "TupleStep").body.selectors[0].steps[0].spelling,
        "<<"
    );
    assert!(definition(module, "Body").body.selectors.is_empty());
    compatible(&source);
}

#[test]
fn proof_steps_and_opaque_statement_boundaries() {
    let source = raw(
        "Proofs",
        "---- MODULE Proofs ----\n\
        THEOREM First == TRUE\n<1>1. TRUE\n  BY Missing\n<1> QED\n  OBVIOUS\n\
        THEOREM Second == ASSUME\nNEW CONSTANT c,\nASSUME NEW d PROVE d = d\nPROVE c = c\n\
        PROOF OMITTED\n\
        ASSUME Named == TRUE\nTail == TRUE\n====\n",
    );
    let module = &source.modules[0];
    assert_eq!(
        order(module),
        [
            "THEOREM:First",
            "proof",
            "THEOREM:Second",
            "proof",
            "ASSUME:Named",
            "Tail"
        ]
    );
    assert_eq!(
        source.slice(&module.units[1].span),
        "<1>1. TRUE\n  BY Missing\n<1> QED\n  OBVIOUS"
    );
    let RawUnitKind::Theorem(statement) = &module.units[2].kind else {
        panic!()
    };
    assert!(statement.opaque);
    assert_eq!(
        source.slice(&statement.body.span),
        "ASSUME\nNEW CONSTANT c,\nASSUME NEW d PROVE d = d\nPROVE c = c"
    );
    assert_eq!(source.slice(&module.units[3].span), "PROOF OMITTED");
    assert!(module.units.iter().all(|u| !matches!(&u.kind,
        RawUnitKind::Definition(d) if d.name.text == "Missing")));
    spans(&source, module);
    compatible(&source);
}

#[test]
fn prefix_postfix_and_local_declaration_headers() {
    let source = raw(
        "Headers",
        "---- MODULE Headers ----\n\
        CONSTANT -. _, _ \\prec _, _ ^+\n\
        LOCAL VARIABLE x\n\
        a \\prec b == TRUE\na ^+ == a\n-. a == a\n====",
    );
    let module = &source.modules[0];
    let RawUnitKind::Declaration { names, .. } = &module.units[0].kind else {
        panic!()
    };
    assert_eq!(
        names
            .iter()
            .map(|d| (d.name.text.as_str(), d.arity))
            .collect::<Vec<_>>(),
        [("-.", 1), ("\\prec", 2), ("^+", 1)]
    );
    assert!(module.units[1].local);
    assert_eq!(definition(module, "\\prec").form, DefinitionForm::Infix);
    assert_eq!(definition(module, "^+").form, DefinitionForm::Postfix);
    assert_eq!(definition(module, "-.").form, DefinitionForm::Prefix);
    compatible(&source);
}

#[test]
fn expression_tails_cannot_become_definition_headers() {
    for (body, expected, bodies) in [
        (
            "VARIABLE x\nBad == (x')'\nRng == [i \\in {TRUE} |-> TRUE]",
            vec!["var:x", "Bad", "Rng"],
            vec![("Bad", "(x')'"), ("Rng", "[i \\in {TRUE} |-> TRUE]")],
        ),
        (
            "THEOREM T == TRUE\nASSUME T!:\nBefore == /\\ T!:\n          /\\ T!:\n\nAfter == TRUE",
            vec!["THEOREM:T", "ASSUME:", "Before", "After"],
            vec![("Before", "/\\ T!:\n          /\\ T!:"), ("After", "TRUE")],
        ),
        (
            "VARIABLE x\nBefore == x'\n-. a == a\nAfter == TRUE",
            vec!["var:x", "Before", "-.", "After"],
            vec![("Before", "x'"), ("-.", "a")],
        ),
        (
            "Before == TRUE\na (+) b == a\nAfter == TRUE",
            vec!["Before", "(+)", "After"],
            vec![("Before", "TRUE"), ("(+)", "a")],
        ),
        (
            "VARIABLE x\nBefore == LET K(p) == p' Rng == [i \\in {TRUE} |-> TRUE]\nIN Rng\nAfter == TRUE",
            vec!["var:x", "Before", "After"],
            vec![(
                "Before",
                "LET K(p) == p' Rng == [i \\in {TRUE} |-> TRUE]\nIN Rng",
            )],
        ),
    ] {
        let source = raw("Tails", &format!("---- MODULE Tails ----\n{body}\n====\n"));
        let module = &source.modules[0];
        assert_eq!(order(module), expected);
        for (name, expected) in bodies {
            assert_eq!(source.slice(&definition(module, name).body.span), expected);
        }
        let r = Reader::new(&source);
        let mut parser = r.parser();
        for unit in &module.units {
            parser.at = r.sig.iter().position(|i| *i == unit.tokens.start).unwrap();
            let consumed = parser.retained_unit().unwrap();
            assert_eq!(
                r.range(consumed.tokens.start, consumed.tokens.end),
                unit.tokens
            );
            if let RawUnitKind::Definition(d) = &unit.kind {
                assert_eq!(
                    r.range(consumed.body.unwrap(), consumed.tokens.end),
                    d.body.tokens
                );
            }
        }
        spans(&source, module);
        compatible(&source);
    }
}

#[test]
fn nested_let_units_use_recursive_parser_consumption() {
    let source = raw(
        "LetRanges",
        "---- MODULE LetRanges ----\nVARIABLE x\nOuter == LET K(p) == p' Rng == LET Id(q) == q IN Id(TRUE) IN Rng\n====\n",
    );
    let r = Reader::new(&source);
    let mut parser = r.parser();
    let outer = definition(&source.modules[0], "Outer");
    parser.at = r
        .sig
        .iter()
        .position(|i| *i == outer.body.tokens.start)
        .unwrap();
    parser.expr().unwrap();
    let syntax = parser.retained.as_ref().unwrap();
    assert_eq!(syntax.lets.len(), 2);
    let (_, units, body, _) = syntax
        .lets
        .iter()
        .find(|(at, _, _, _)| r.word(*at, "LET") && r.word(*at + 1, "K"))
        .unwrap();
    assert_eq!(units.len(), 2);
    let first = r.parsed_unit(&units[0]);
    let RawUnitKind::Definition(k) = &first.kind else {
        panic!()
    };
    assert_eq!(k.name.text, "K");
    assert_eq!(source.slice(&k.body.span), "p'");
    let second = r.parsed_unit(&units[1]);
    let RawUnitKind::Definition(rng) = &second.kind else {
        panic!()
    };
    assert_eq!(rng.name.text, "Rng");
    assert_eq!(source.slice(&rng.body.span), "LET Id(q) == q IN Id(TRUE)");
    assert!(r.word(*body, "Rng"));
    compatible(&source);
}

#[test]
fn let_ranges_keep_the_enclosing_bullet_fence() {
    let source = raw(
        "LetFence",
        "---- MODULE LetFence ----\nOuter == /\\ LET A == TRUE IN A\n         /\\ FALSE\nAfter == TRUE\n====\n",
    );
    let r = Reader::new(&source);
    let (_, units, body, end) = &source.syntax.lets[0];
    assert_eq!(units.len(), 1);
    assert_eq!(source.slice(&r.span(*body, *end)), "A");
    assert_eq!(order(&source.modules[0]), ["Outer", "After"]);
    compatible(&source);
}

#[test]
fn operator_actuals_end_before_adjacent_units() {
    for symbol in ["~", "'", "-."] {
        let source = raw(
            "ActualRanges",
            &format!(
                "---- MODULE ActualRanges ----\nINSTANCE L WITH Op <- {symbol} Tail == TRUE\n====\n"
            ),
        );
        assert_eq!(order(&source.modules[0]), ["INSTANCE", "Tail"]);
        let r = Reader::new(&source);
        let actual = &source.syntax.actuals[0];
        assert_eq!(
            source.slice(&r.span(actual.tokens.start, actual.tokens.end)),
            symbol
        );
        assert!(r.word(actual.name, "Op"));
        compatible(&source);
    }
}
