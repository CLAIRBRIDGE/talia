use super::*;

#[test]
fn higher_order_minima_links_and_leibniz() {
    let (_, g, l) = model("HigherOrder");
    clean(&l);
    let use_op = g.symbol(symbol(&g, "Use")).formals[0];
    assert_eq!(
        summary(&g, &l, "Use").parameter_minima[&ParameterPosition {
            operator: use_op,
            argument: 0
        }],
        Level::Temporal
    );
    for name in ["Link", "Wrap"] {
        let formals = &g.symbol(symbol(&g, name)).formals;
        assert!(
            summary(&g, &l, name)
                .parameter_links
                .contains(&ParameterLink {
                    position: ParameterPosition {
                        operator: formals[0],
                        argument: 0
                    },
                    parameter: formals[1],
                })
        );
    }
    let (_, _, bad) = model("HigherOrderBad");
    assert_eq!(bad.diagnostics.len(), 2, "{:?}", bad.diagnostics);
    diagnostic(
        &bad,
        LevelRule::L4,
        (6, 15),
        "Level error in applying operator Use:\nThe permitted level of argument 1 of the operator argument 1 \nmust be at least 3.",
    );
    diagnostic(&bad, LevelRule::L2, (7, 12), &ceiling("Link", 2));

    let folder = Folder::new();
    let path = folder.module("Propagation", "CONSTANT C\nLink(Op(_), p) == Op(p)\nP(p) == p'\nEq(p) == p = TRUE\nExternal(p) == Link(Eq, p)\nContaminated == Link(P, C)\nMin(Op(_)) == Op([]TRUE)\nForward(Op(_)) == Min(Op)\nLambdaUse == Link(LAMBDA z : z, C)");
    let (_, g, l) = produce(&path);
    clean(&l);
    let p = g.symbol(symbol(&g, "External")).formals[0];
    assert_eq!(summary(&g, &l, "External").maxima[&p], Level::Action);
    let c = g.symbols.iter().find(|s| s.name == "C").unwrap().id;
    assert!(summary(&g, &l, "Contaminated").non_leibniz.contains(&c));
    let op = g.symbol(symbol(&g, "Forward")).formals[0];
    assert_eq!(
        summary(&g, &l, "Forward").parameter_minima[&ParameterPosition {
            operator: op,
            argument: 0
        }],
        Level::Temporal
    );
    assert!(summary(&g, &l, "LambdaUse").contributing.contains(&c));

    let path = folder.module("FreeLinks", "CONSTANT O(_), C\nUse(p) == O(p)\nRaised == Use([]TRUE)\nWithFree(Op(_)) == Op(C)\nEq(p) == p = TRUE\nApplied == WithFree(Eq)\nIgnored(Op(_)) == TRUE");
    let (_, g, l) = produce(&path);
    clean(&l);
    let o = g.symbols.iter().find(|s| s.name == "O").unwrap().id;
    let c = g.symbols.iter().find(|s| s.name == "C").unwrap().id;
    assert_eq!(
        summary(&g, &l, "Raised").minima[&ParameterPosition {
            operator: o,
            argument: 0
        }],
        Level::Constant
    );
    assert_eq!(summary(&g, &l, "Applied").upper_bounds[&c], Level::Action);
    let op = g.symbol(symbol(&g, "Ignored")).formals[0];
    assert_eq!(
        summary(&g, &l, "Ignored").parameter_minima[&ParameterPosition {
            operator: op,
            argument: 0
        }],
        Level::Constant
    );
    let path = folder.module(
        "LanguageArgument",
        "Use(Op(_)) == Op(TRUE)\nValue == Use(ENABLED)",
    );
    let (_, g, l) = produce(&path);
    clean(&l);
    let enabled = g.expressions.iter().find(|e| e.children.is_empty() && matches!(e.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Language(id))) if super::super::language::name(id) == "ENABLED")).unwrap();
    assert!(!l.expressions[enabled.id.0].exact().unwrap().is_leibniz());
}

#[test]
fn ignored_actual_ceilings_and_all_bodies() {
    let (_, _, l) = model("ExpressionCeilingsBad");
    assert_eq!(l.diagnostics.len(), 3, "{:?}", l.diagnostics);
    diagnostic(&l, LevelRule::L2, (6, 8), &ceiling("'", 1));
    diagnostic(&l, LevelRule::L2, (8, 11), &ceiling("'", 1));
    diagnostic_extent(&l, (6, 8, 6, 12), &ceiling("'", 1));
    diagnostic_extent(&l, (8, 11, 8, 24), &ceiling("'", 1));
    diagnostic(
        &l,
        LevelRule::L2,
        (7, 8),
        "Level error in applying operator $FcnConstructor:\nThe level of the range for the bounded variable line 7, col 9 to line 7, col 9 of module ExpressionCeilingsBad \nexceeds the maximum level allowed by the operator.",
    );
    diagnostic_extent(
        &l,
        (7, 8, 7, 30),
        "Level error in applying operator $FcnConstructor:\nThe level of the range for the bounded variable line 7, col 9 to line 7, col 9 of module ExpressionCeilingsBad \nexceeds the maximum level allowed by the operator.",
    );
    let folder = Folder::new();
    let path = folder.module("Ignored", "VARIABLE x\nK(p) == UNCHANGED p\nDiscard(p) == 0\nBad == K(x')\nBadNested == Discard((x')')\nHidden == IF FALSE THEN (x')' ELSE TRUE\nUnusedLet == LET Q == (x')' IN TRUE");
    let (_, g, l) = produce(&path);
    diagnostic(&l, LevelRule::L2, (5, 8), &ceiling("K", 1));
    assert_eq!(l.diagnostics.len(), 4, "{:?}", l.diagnostics);
    for (line, start, end) in [(6, 22, 26), (7, 25, 29), (8, 23, 27)] {
        diagnostic_extent(&l, (line, start, line, end), &ceiling("'", 1));
    }
    assert_eq!(summary(&g, &l, "UnusedLet").level, Level::Constant);
    let k = summary(&g, &l, "K");
    assert!(k.weights.values().all(|w| !w));
    assert!(k.maxima.values().all(|m| *m == Level::State));
}

#[test]
fn except_preceding_updates_ranges_and_constructor_ceilings() {
    let folder = Folder::new();
    let path = folder.module("ExceptRanges", "CONSTANT C, D\nE(p, q) == [p EXCEPT ![0] = q, ![1] = @]\nEarlier == [C EXCEPT ![0] = D, ![1] = @]\nRange(p) == [i \\in p |-> TRUE]\nGoodLet == LET Q == C' IN TRUE\nRec == [a |-> []TRUE]\nSet == {C}\nApply == C[D]\nFair == WF_C(C')\nLetLeibniz == LET Q == TRUE IN C'");
    let (_, g, l) = produce(&path);
    clean(&l);
    let c = g.symbols.iter().find(|s| s.name == "C").unwrap().id;
    let d = g.symbols.iter().find(|s| s.name == "D").unwrap().id;
    let earlier = g.symbol(symbol(&g, "Earlier")).body.unwrap();
    let at = g
        .expressions
        .iter()
        .find(|e| {
            matches!(
                e.syntax.as_ref().map(|e| &e.kind),
                Some(crate::tla_input::ast::Kind::At)
            ) && e.span.at.line == g.expressions[earlier.0].span.at.line
        })
        .unwrap();
    let at = l.expressions[at.id.0].exact().unwrap();
    assert!(at.contributing.contains(&c) && at.contributing.contains(&d));
    for p in &g.symbol(symbol(&g, "E")).formals {
        assert_eq!(summary(&g, &l, "E").maxima[p], Level::Action);
        assert!(summary(&g, &l, "E").weights[p]);
    }
    let let_s = summary(&g, &l, "GoodLet");
    assert_eq!(let_s.level, Level::Constant);
    assert_eq!(let_s.upper_bounds[&c], Level::State);
    assert_eq!(summary(&g, &l, "Rec").level, Level::Temporal);
    assert!(summary(&g, &l, "LetLeibniz").non_leibniz.is_empty());
    let fair = summary(&g, &l, "Fair");
    assert_eq!(fair.upper_bounds[&c], Level::State);
    assert!(fair.non_leibniz.contains(&c));
    let bad = folder.module("ConstructorErrors", "VARIABLE x\nA == ENABLED []TRUE\nB == {[]TRUE}\nC == (([]TRUE) = TRUE)\nD == [0 EXCEPT ![0] = []TRUE]\nE == [0 EXCEPT ![[]TRUE] = 0]\nF == CHOOSE i \\in []TRUE : TRUE\nG == [0 EXCEPT ![0][[]TRUE, 0] = 0]");
    let (_, _, bad) = produce(&bad);
    assert_eq!(bad.diagnostics.len(), 7, "{:?}", bad.diagnostics);
    for (line, start, end, op, arg) in [
        (3, 6, 19, "ENABLED", 1),
        (4, 6, 13, "$SetEnumerate", 1),
        (5, 7, 21, "=", 1),
        (6, 6, 29, "$Except", 2),
        (7, 16, 28, "$Seq", 1),
        (9, 32, 32, "$Tuple", 1),
    ] {
        diagnostic_extent(&bad, (line, start, line, end), &ceiling(op, arg));
    }
    diagnostic_extent(
        &bad,
        (8, 6, 8, 31),
        "Level error in applying operator $BoundedChoose:\nThe level of the range for the bounded variable line 8, col 13 to line 8, col 13 of module ConstructorErrors \nexceeds the maximum level allowed by the operator.",
    );
    assert!(
        bad.diagnostics
            .iter()
            .any(|d| d.message == ceiling("$Except", 2))
    );
    assert!(
        bad.diagnostics
            .iter()
            .any(|d| d.message == ceiling("$Seq", 1))
    );
    assert!(bad.diagnostics.iter().any(|d| {
        d.message
            .contains("$BoundedChoose:\nThe level of the range")
    }));
    let tuple = bad
        .diagnostics
        .iter()
        .find(|d| d.span.at.line == 9 && d.message == ceiling("$Tuple", 1))
        .unwrap();
    let line = "G == [0 EXCEPT ![0][[]TRUE, 0] = 0]";
    assert_eq!(tuple.span.at.col, line.rfind('=').unwrap() + 1);
    assert_eq!(tuple.span.bytes.end - tuple.span.bytes.start, 1);
    let gap = folder.module("ReferenceIndex", "Gap == [0 EXCEPT ![0][0][0][0, 0] = 0]");
    let (_, g, l) = produce(&gap);
    clean(&l);
    assert!(matches!(
        l.definitions[symbol(&g, "Gap").0],
        SourceLevel::RetainedGap(_)
    ));
    assert!(
        l.gaps
            .iter()
            .any(|g| g.reason.contains("tuple-location index exceeds"))
    );
}
