use super::*;

#[test]
fn temporal_immediate_alias_logical_and_bounded_shapes() {
    let (_, _, l) = model("TemporalShape");
    clean(&l);
    let (_, g, bad) = model("TemporalShapeBad");
    assert_eq!(bad.diagnostics.len(), 5, "{:?}", bad.diagnostics);
    for (name, line, col, message) in [
        ("Alias", 5, 10, "[] followed by action not of form [A]_v."),
        (
            "AliasEv",
            6,
            12,
            "<> followed by action not of form <<A>>_v.",
        ),
        (
            "Leads",
            7,
            10,
            "Action used where only temporal formula or state predicate allowed.",
        ),
        (
            "Mixed",
            8,
            10,
            "\\land has both temporal formula and action as arguments.",
        ),
        (
            "Bound",
            9,
            19,
            "Action-level bound of quantified temporal formula.",
        ),
    ] {
        diagnostic(&bad, LevelRule::L12, (line, col), message);
        let body = g.symbol(symbol(&g, name)).body.unwrap();
        assert!(bad.expression_correct[body.0]);
    }
    diagnostic_extent(
        &bad,
        (9, 19, 9, 22),
        "Action-level bound of quantified temporal formula.",
    );
    assert!(
        bad.has_errors(),
        "diagnostics must override successful flags"
    );
    assert!(
        bad.diagnostics
            .iter()
            .all(|d| d.severity == Severity::Error && !d.path.is_empty())
    );
    let mut fault = LevelGraph {
        expression_correct: vec![false],
        ..LevelGraph::default()
    };
    fault.audit_flags();
    assert_eq!(fault.internal_faults.len(), 1);
    assert!(fault.has_errors());
    let folder = Folder::new();
    let path = folder.module("TemporalMore", "VARIABLE x\nA == x' = x\nMix == /\\ A\n       /\\ []TRUE\nWhile == A -+-> TRUE\nHidden == \\AA v : []TRUE\nImmediateLet == [] (LET Q == TRUE IN A)\nParts == /\\ [UNCHANGED x]_x\n         /\\ (UNCHANGED x)\nViewGood == []Parts!1\nViewBad == []Parts!2");
    let (_, g, l) = produce(&path);
    assert_eq!(l.diagnostics.len(), 4, "{:?}", l.diagnostics);
    assert!(l.diagnostics.iter().any(
        |d| d.message == "Conjunction list has both temporal formula and action as arguments."
    ));
    assert!(l.diagnostics.iter().any(
        |d| d.message == "Action used where only temporal formula or state predicate allowed."
    ));
    assert!(
        l.diagnostics
            .iter()
            .any(|d| d.message == "[] followed by action not of form [A]_v.")
    );
    assert_eq!(summary(&g, &l, "Hidden").level, Level::Temporal);
    assert!(
        l.definitions[symbol(&g, "ImmediateLet").0]
            .exact()
            .is_some()
    );
}

#[test]
fn recursive_two_round_reset_and_local_definition_places() {
    let (_, g, l) = model("RecursiveRounds");
    clean(&l);
    assert_eq!(l.recursive_rounds.len(), 2);
    let middle = symbol(&g, "Middle");
    assert_eq!(
        l.recursive_rounds[0]
            .summaries
            .iter()
            .find(|(s, _)| *s == middle)
            .unwrap()
            .1
            .exact()
            .unwrap()
            .level,
        Level::Constant
    );
    assert_eq!(summary(&g, &l, "Middle").level, Level::State);
    assert_eq!(l.recursive_rounds[1].round, 2);
    for name in ["F", "G"] {
        let s = summary(&g, &l, name);
        assert!(s.maxima.values().all(|l| *l <= Level::Action));
        assert!(s.weights.values().all(|w| *w));
    }
    let (_, g, bad) = model("RecursiveRoundsBad");
    assert_eq!(bad.diagnostics.len(), 1, "{:?}", bad.diagnostics);
    diagnostic(
        &bad,
        LevelRule::L14,
        (3, 1),
        "Argument 1 of recursive operator F is primed",
    );
    let f = g.symbol(symbol(&g, "F"));
    assert_eq!((f.name_span.at.line, f.name_span.at.col), (3, 7));
    assert_eq!(f.original.span.at.col, 1);
    let folder = Folder::new();
    let path = folder.module("LetRounds", "VARIABLE x\nGood == LET RECURSIVE F(_), G(_) F(p) == G(p) M == 0 G(q) == IF TRUE THEN x ELSE F(q) IN M\nBad == LET RECURSIVE H(_) H(p) == IF TRUE THEN p' ELSE H(p) IN TRUE");
    let (_, g, l) = produce(&path);
    assert_eq!(l.recursive_rounds.len(), 4);
    assert_eq!(summary(&g, &l, "Good").level, Level::State);
    assert_eq!(summary(&g, &l, "Bad").level, Level::Constant);
    assert_eq!(l.diagnostics.len(), 1, "{:?}", l.diagnostics);
    assert_eq!(
        l.diagnostics[0].message,
        "Argument 1 of recursive operator H is primed"
    );
    let path = folder.module("NestedRounds", "VARIABLE x\nRECURSIVE F(_), G(_)\nF(p) == LET Inner == 0 IN G(p)\nG(q) == IF TRUE THEN x ELSE F(q)\nSelf[i \\in {0}] == IF TRUE THEN 0 ELSE Self[i]");
    let (_, g, l) = produce(&path);
    clean(&l);
    let inner = g.symbol(symbol(&g, "Inner"));
    assert!(!inner.recursive_recheck);
    assert_eq!(summary(&g, &l, "Inner").level, Level::State);
    let self_id = symbol(&g, "Self");
    assert!(
        summary(&g, &l, "Self")
            .contributing
            .iter()
            .all(|p| g.symbol(*p).name != "Self")
    );
    assert!(l.definitions[self_id.0].exact().is_some());
}

#[test]
fn assume_diagnostic_authority_and_no_added_constant_ceiling() {
    let folder = Folder::new();
    folder.module("L", "VARIABLE v\nASSUME v = v");
    let root = folder.module("Root", "INSTANCE L WITH v <- TRUE\nCONSTANT C\nASSUME C");
    let (source, g, l) = produce(&root);
    assert_eq!(l.diagnostics.len(), 1, "{:?}", l.diagnostics);
    diagnostic(
        &l,
        LevelRule::L13,
        (3, 1),
        "Level error: assumptions must be level 0 (Constant), \nbut this one has level 1.",
    );
    assert!(l.diagnostics[0].span.at.file.ends_with("L.tla"));
    let c = g.symbols.iter().find(|s| s.name == "C").unwrap().id;
    let statement = g
        .statements
        .iter()
        .find(|s| {
            s.expression
                .is_some_and(|e| g.expressions[e.0].written_module == source.root.unwrap())
        })
        .unwrap();
    assert!(
        !l.expressions[statement.expression.unwrap().0]
            .exact()
            .unwrap()
            .upper_bounds
            .contains_key(&c)
    );
    folder.module("ConstantL", "CONSTANT C\nASSUME C");
    let root = folder.module("ConstantRoot", "I == INSTANCE ConstantL WITH C <- []TRUE");
    let (_, g, r2) = produce(&root);
    clean(&r2);
    let c = g.symbols.iter().find(|s| s.name == "C").unwrap().id;
    let assume = g.statements.iter().find_map(|s| s.expression).unwrap();
    assert!(
        !r2.expressions[assume.0]
            .exact()
            .unwrap()
            .upper_bounds
            .contains_key(&c)
    );
    assert!(!r2.pending_instances.is_empty());
    assert!(
        g.checked_instances
            .iter()
            .all(|i| matches!(i.coverage, Coverage::RetainedGap(_)))
    );
}

#[test]
fn pending_instance_signatures_and_retained_facts() {
    let (source, scope, levels) = produce(&fixture("semantic/instances/LevelHoles/Hole.tla"));
    clean(&levels);
    assert_eq!(
        levels.pending_instances.len(),
        scope
            .checked_instances
            .iter()
            .map(|i| i.pending_levels.len())
            .sum::<usize>()
    );
    for copy in &scope.instance_copies {
        assert!(matches!(
            levels.definitions[copy.copy.0],
            SourceLevel::RetainedGap(_)
        ));
    }
    assert!(levels.pending_instances.iter().all(|p| !p.gaps.is_empty()));
    assert!(levels.known_level_facts.iter().any(|f| match f.subject {
        LevelSubject::Expression(e) =>
            source.module(scope.expressions[e.0].written_module).name == "HoleLib",
        _ => false,
    }));
    let (_, scope, levels) = produce(&fixture("semantic/instances/PrivateCopy/Loc.tla"));
    let a = scope
        .symbols
        .iter()
        .find(|s| s.name == "a" && s.original.span.at.file.ends_with("LocMid.tla"))
        .unwrap();
    assert_eq!((a.original.span.at.line, a.original.span.at.col), (3, 1));
    assert_eq!((a.name_span.at.line, a.name_span.at.col), (3, 7));
    assert!(levels.internal_faults.is_empty());
    let folder = Folder::new();
    let path = folder.module(
        "Retained",
        "---- MODULE Inner ----\n====\nINSTANCE Inner\nIndependent == TRUE",
    );
    let (_, scope, levels) = produce(&path);
    let body = scope.symbol(symbol(&scope, "Independent")).body.unwrap();
    assert!(matches!(
        levels.expressions[body.0],
        SourceLevel::RetainedGap(_)
    ));
    assert!(
        levels
            .known_level_facts
            .iter()
            .any(|f| f.subject == LevelSubject::Expression(body)
                && f.summary.level == Level::Constant)
    );
}
