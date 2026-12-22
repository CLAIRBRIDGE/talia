use super::*;

#[test]
fn named_formals_defaults_and_let_capture() {
    let f = Folder::new();
    f.module("L", "CONSTANTS a, Op(_)\nGood(v) == Op(v) = a");
    let (s, g) = produce(&f.module("R", "I(a, Op(_)) == INSTANCE L"));
    clean(&g);
    let i = site(&s, &g, "R", "L");
    assert_eq!(i.formals.len(), 2);
    for (name, formal) in ["a", "Op"].into_iter().zip(&i.formals) {
        assert_eq!(actual_symbol(&g, actual(&g, i, name)), Some(*formal));
        assert_eq!(g.lookup(i.site, name), Some(*formal));
        assert_eq!(g.symbol(*formal).kind, SymbolKind::Formal);
    }
    let good = g.symbol(kept(&s, &g, "R", "I!Good"));
    assert_eq!(good.arity, 3);
    assert_eq!(&good.formals[..2], &i.formals);
    assert_eq!(g.symbol(good.formals[2]).name, "v");
    assert!(g.lookup(module(&s, &g, "R").context, "a").is_none());
    assert!(g.lookup(module(&s, &g, "R").context, "Op").is_none());
    f.module("L", "CONSTANT a\nGood == a");
    let (s, g) = produce(&f.module("R", "F(a) == LET I == INSTANCE L IN I!Good"));
    clean(&g);
    let i = site(&s, &g, "R", "L");
    let formal = g.symbol(kept(&s, &g, "R", "F")).formals[0];
    assert_eq!(actual_symbol(&g, actual(&g, i, "a")), Some(formal));
    assert!(g.lookup(module(&s, &g, "R").context, "I!Good").is_none());
    assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id))) if g.symbol(id).name == "I!Good")));
    let (s, g) = produce(&f.module("R", "F(k) == LET I == INSTANCE L WITH a <- k IN I!Good"));
    clean(&g);
    let i = site(&s, &g, "R", "L");
    let a = actual(&g, i, "a");
    assert_eq!(a.origin, ActualOrigin::Explicit);
    assert_eq!(
        actual_symbol(&g, a),
        Some(g.symbol(kept(&s, &g, "R", "F")).formals[0])
    );
    let (s, g) = produce(&fixture("LetInst.tla"));
    clean(&g);
    let sites: Vec<_> = g
        .checked_instances
        .iter()
        .filter(|i| s.module(i.target).name == "LetInstM")
        .collect();
    assert_eq!(sites.len(), 2);
    let defaults: Vec<_> = sites.iter().flat_map(|i| &i.actuals).collect();
    assert_eq!(
        defaults
            .iter()
            .filter(|a| a.origin == ActualOrigin::Default)
            .count(),
        1
    );
    assert_eq!(
        defaults
            .iter()
            .filter(|a| a.origin == ActualOrigin::Explicit)
            .count(),
        1
    );
    for a in defaults {
        assert!(actual_symbol(&g, a).is_some());
    }
}

#[test]
fn symbol_insertion_locality_and_private_bodies() {
    let f = Folder::new();
    f.module("L", "LOCAL Hidden == TRUE\nGood == Hidden");
    f.module("M", "LOCAL INSTANCE L\nPublic == Good");
    let (s, g) = produce(&f.module("R", "I == INSTANCE M"));
    clean(&g);
    assert!(g.lookup(module(&s, &g, "R").context, "I!Good").is_none());
    assert!(g.lookup(module(&s, &g, "R").context, "I!Hidden").is_none());
    let i = site(&s, &g, "R", "M");
    let good = kept(&s, &g, "M", "Good");
    let hidden = kept(&s, &g, "L", "Hidden");
    assert!(i.private_dependencies.contains(&good));
    assert!(i.private_dependencies.contains(&hidden));
    assert!(
        i.copies
            .iter()
            .filter(|c| c.private)
            .all(|c| !module(&s, &g, "R").exports.contains(&c.copy))
    );
    f.module("L", "Good == TRUE");
    let (_, g) = produce(&f.module("R", "Good == FALSE\nLOCAL INSTANCE L"));
    clean(&g);
    assert_eq!(g.diagnostics.len(), 1);
    let (s, g) = produce(&f.module("R", "INSTANCE L\nGood == FALSE"));
    error(
        &g,
        ScopeRule::S4,
        "Operator Good already defined or declared.",
    );
    assert_eq!(original_module(&s, &g, kept(&s, &g, "R", "Good")), "L");
    let (s, g) = produce(&f.module("R", "INSTANCE L\nINSTANCE L"));
    clean(&g);
    assert!(g.diagnostics.is_empty());
    assert_eq!(kept(&s, &g, "R", "Good"), kept(&s, &g, "L", "Good"));
    let (s, g) = produce(&f.module("R", "LOCAL I == INSTANCE L\nView == I!Good"));
    clean(&g);
    for name in ["I", "I!Good"] {
        let id = kept(&s, &g, "R", name);
        assert_eq!(g.symbol(id).visibility, Visibility::Local);
        assert!(!module(&s, &g, "R").exports.contains(&id));
    }
    let (_, g) = produce(&f.module("R", "I == INSTANCE L\nBad == I"));
    error(&g, ScopeRule::S9, "Operator name I is incomplete.");
    f.module("M", "I == INSTANCE L");
    let (s, g) = produce(&f.module("R", "J == INSTANCE M\nValue == J!I!Good"));
    clean(&g);
    assert_eq!(
        g.symbol(kept(&s, &g, "R", "J!I")).kind,
        SymbolKind::Instance
    );
    assert_eq!(original_module(&s, &g, kept(&s, &g, "R", "J!I!Good")), "L");
    f.module("Other", "I == TRUE");
    let (_, g) = produce(&f.module("R", "EXTENDS M, Other"));
    clean(&g);
    assert_eq!(g.diagnostics.len(), 1);
    assert_eq!(g.diagnostics[0].rule, ScopeRule::S2);
    assert!(
        g.diagnostics[0]
            .message
            .starts_with("Warning: the definition of 'I' conflicts")
    );
    let (_, g) = produce(&f.module("R", "J == INSTANCE M\nJ == INSTANCE M"));
    clean(&g);
    assert_eq!(
        g.diagnostics.len(),
        1,
        "only the freshly declared J marker warns"
    );
    assert!(
        g.diagnostics[0]
            .message
            .starts_with("Multiple declarations or definitions for symbol J.")
    );
}

#[test]
fn explicit_actuals_lambda_duplicates_and_illegal_targets() {
    let f = Folder::new();
    f.module("L", "CONSTANTS a, Op(_)\nGood == Op(a)");
    let (s, g) = produce(&f.module(
        "R",
        "CONSTANT b\nI == INSTANCE L WITH a <- b, Op <- LAMBDA v : v",
    ));
    clean(&g);
    let i = site(&s, &g, "R", "L");
    assert_eq!(i.actuals.len(), 2);
    assert_eq!(
        actual_symbol(&g, actual(&g, i, "a")),
        Some(kept(&s, &g, "R", "b"))
    );
    let op = actual(&g, i, "Op");
    assert!(matches!(op.value, ActualValue::Lambda(_)));
    assert_eq!(op.actual_arity, Some(1));
    assert!(i.actuals.iter().all(|a| a.origin == ActualOrigin::Explicit));
    let (s, g) = produce(&f.module(
        "R",
        "I == INSTANCE L WITH a <- 0, a <- 1, Op <- LAMBDA v : v",
    ));
    error(
        &g,
        ScopeRule::S10,
        "Multiple substitutions for symbol 'a' in substitution.",
    );
    let a = actual(&g, site(&s, &g, "R", "L"), "a");
    let ActualValue::Expression(e) = a.value else {
        panic!("scalar actual")
    };
    assert!(
        matches!(g.expressions[e.0].syntax.as_ref().map(|e| &e.kind),
        Some(crate::tla_input::ast::Kind::Num(n)) if *n == 0)
    );
    let (_, g) = produce(&f.module("R", "INSTANCE L WITH a <- 0, Op <- 1"));
    assert_eq!(
        g.errors()
            .filter(|d| d.message.starts_with("Arity 1 operator"))
            .count(),
        1
    );
    assert_eq!(g.errors().filter(|d| d.rule == ScopeRule::S10).count(), 2);
    error(
        &g,
        ScopeRule::S10,
        "Arity 1 operator (not an expression) is expected \nto substitute for CONSTANT 'Op'.",
    );
    let (_, g) = produce(&f.module("R", "INSTANCE L WITH Good <- 0, a <- 0, Op <- LAMBDA v : v"));
    error(
        &g,
        ScopeRule::S10,
        "Identifier 'Good' is not a legal target of a substitution. \nA legal target must be a declared CONSTANT or VARIABLE in the module being instantiated. \n(Also, check for warnings about multiple declarations of this same identifier.)",
    );
    f.module("E", "CONSTANT a\nGood == a");
    f.module("L", "EXTENDS E\nCONSTANT Op(_)\nCall == Op(a)");
    let (s, g) = produce(&f.module("R", "I == INSTANCE L WITH a <- 0, Op <- LAMBDA v : v"));
    clean(&g);
    assert_eq!(site(&s, &g, "R", "L").actuals.len(), 2);
    for name in ["I!a", "I!Op"] {
        assert!(g.lookup(module(&s, &g, "R").context, name).is_none());
    }
}

#[test]
fn recursive_defaults_and_instanced_assumption_membership() {
    let f = Folder::new();
    f.module("L", "CONSTANT F(_)\nGood == F(0)");
    let (s, g) = produce(&f.module("R", "RECURSIVE F(_)\nINSTANCE L\nF(v) == v"));
    clean(&g);
    let a = actual(&g, site(&s, &g, "R", "L"), "F");
    let f = kept(&s, &g, "R", "F");
    assert_eq!(actual_symbol(&g, a), Some(f));
    assert!(g.symbol(f).recursive && g.symbol(f).defined);
    let folder = Folder::new();
    folder.module("L", "ASSUME Named == TRUE\nASSUME TRUE\nTHEOREM T == TRUE");
    folder.module("E", "ASSUME Extended == TRUE");
    let (s, g) = produce(&folder.module("R", "EXTENDS E\nI == INSTANCE L\nASSUME Own == TRUE"));
    clean(&g);
    for name in ["I!Named", "I!T"] {
        assert_eq!(
            g.symbol(kept(&s, &g, "R", name)).kind,
            SymbolKind::Statement
        );
    }
    let root = module(&s, &g, "R");
    assert_eq!(root.statements.len(), 1);
    assert_eq!(
        g.statements[root.statements[0].0].symbol,
        Some(kept(&s, &g, "R", "Own"))
    );
    assert_eq!(module(&s, &g, "L").statements.len(), 3);
    assert_eq!(module(&s, &g, "E").statements.len(), 1);
    assert!(
        !site(&s, &g, "R", "L")
            .exports
            .contains(&kept(&s, &g, "R", "Extended"))
    );
}

#[test]
fn inner_target_boundary_stays_retained() {
    let (s, g) = produce(&fixture("ModNest.tla"));
    clean(&g);
    assert_eq!(g.instances.len(), 1);
    assert!(g.checked_instances.is_empty());
    let i = &g.instances[0];
    assert!(i.target.is_none());
    assert!(matches!(i.coverage, Coverage::RetainedGap(_)));
    assert!(g.gaps.iter().any(|g| g.rule == ScopeRule::S12));
    assert!(g.module(s.root.unwrap()).is_some());
    let f = Folder::new();
    f.module("L", "CONSTANT a\nGood == a");
    let (s, g) = produce(&f.module(
        "R",
        "---- MODULE Inner ----\na == 0\n====\nINSTANCE Inner\nINSTANCE L",
    ));
    clean(&g);
    let i = site(&s, &g, "R", "L");
    assert!(matches!(
        actual(&g, i, "a").value,
        ActualValue::Unresolved(_)
    ));
    assert!(matches!(i.binding_coverage, Coverage::RetainedGap(_)));
}
