use super::*;

#[test]
fn first_export_and_reverse_order() {
    for (name, first, value) in [
        ("FirstExport", "L", true),
        ("ReverseFirstExport", "M", false),
    ] {
        let (s, g) = model(name, "R");
        clean(&g);
        let good = kept(&s, &g, "R", "I!Good");
        assert_eq!(original_module(&s, &g, good), first);
        assert!(
            matches!(g.expressions[g.symbol(good).body.unwrap().0].syntax.as_ref()
            .map(|e| &e.kind), Some(crate::tla_input::ast::Kind::Bool(b)) if *b == value)
        );
        assert_eq!(original_module(&s, &g, kept(&s, &g, "R", "I!Other")), "M");
        let sites: Vec<_> = g
            .checked_instances
            .iter()
            .filter(|i| g.instances[i.id.0].owner == s.root.unwrap())
            .collect();
        assert_eq!(sites.len(), 2);
        assert!(sites[1].exports.contains(&good));
        assert!(sites[1].exports.contains(&kept(&s, &g, "R", "I")));
        let marker = kept(&s, &g, "R", "I");
        assert_eq!(g.symbol(marker).kind, SymbolKind::Instance);
        assert_eq!(sites[0].marker, Some(marker));
        assert_ne!(sites[1].marker, Some(marker));
        assert_eq!(g.lookup(sites[0].site, "I!Good"), None);
        assert_eq!(g.lookup(sites[1].site, "I!Good"), Some(good));
        assert!(g.lookup(sites[1].site, "Inv").is_none());
        let warnings: Vec<_> = g
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .collect();
        assert_eq!(warnings.len(), 2);
        for (d, symbol) in warnings.iter().zip(["I!Good", "I"]) {
            assert_eq!(d.rule, ScopeRule::S3);
            assert_eq!((d.span.at.line, d.span.at.col), (6, 1));
            assert_eq!(
                d.message,
                format!(
                    "Multiple declarations or definitions for symbol {symbol}.  \nThis duplicates the one at line 5, col 1 to line 5, col 15 of module R."
                )
            );
            assert_ne!(d.kept, d.ignored);
        }
        if name == "FirstExport" {
            let t = measured(name);
            for d in &warnings {
                assert!(t.contains(&d.message));
            }
            holds_one(name);
        } else {
            assert!(measured(name).starts_with("PREDICTION:"));
        }
    }
}

#[test]
fn default_operator_arity_is_deferred_explicit_is_checked() {
    let (s, g) = model("DefaultArity", "R");
    clean(&g);
    let i = site(&s, &g, "R", "L");
    let a = actual(&g, i, "Op");
    assert_eq!(a.origin, ActualOrigin::Default);
    assert_eq!((a.declared_arity, a.actual_arity), (1, Some(2)));
    assert_eq!(a.arity, ActualArity::DeferredArity);
    assert_eq!(actual_symbol(&g, a), Some(kept(&s, &g, "R", "Op")));
    assert_eq!(a.coverage, Coverage::Exact);
    assert!(
        i.pending_levels
            .iter()
            .any(|p| p.declaration == Some(a.declaration))
    );
    let probe = g.symbol(kept(&s, &g, "R", "Probe"));
    let source_probe = kept(&s, &g, "L", "Probe");
    assert_eq!(probe.body, g.symbol(source_probe).body);
    assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id))) if id == a.declaration)));
    holds_one("DefaultArity");
    let (_, g) = model("ExplicitArity", "R");
    error(
        &g,
        ScopeRule::S10,
        "Expected arity 1 but found operator of arity 2.",
    );
    error(
        &g,
        ScopeRule::S10,
        "An operator must be substituted for symbol 'Op', and it must have arity 1.",
    );
    assert!(measured("ExplicitArity").starts_with("PREDICTION:"));
    let f = Folder::new();
    f.module("L", "CONSTANT a\nGood == a");
    let (_, g) = produce(&f.module("R", "a(v) == v\nINSTANCE L WITH a <- 0"));
    error(
        &g,
        ScopeRule::S10,
        "Wrong number of arguments (0) given to operator 'a', \nwhich requires 1 arguments.",
    );
    let (_, g) = produce(&f.module("R", "CONSTANT a(_)\nINSTANCE L"));
    error(
        &g,
        ScopeRule::S10,
        "Operator used with the wrong number of arguments.",
    );
    let (s, g) = produce(&f.module("R", "I(a(_)) == INSTANCE L"));
    clean(&g);
    let i = site(&s, &g, "R", "L");
    let a = actual(&g, i, "a");
    assert_eq!(actual_symbol(&g, a), Some(i.formals[0]));
    assert_eq!(a.actual_arity, Some(0));
    assert_eq!(g.symbol(i.formals[0]).arity, 1);
}

#[test]
fn extends_binding_stays_and_missing_actual_does_not_leak_from_root() {
    let (s, g) = model("ExtendsFirst", "R");
    clean(&g);
    let a = kept(&s, &g, "Mid", "a");
    assert_eq!(original_module(&s, &g, a), "E");
    assert_eq!(g.symbol(a).visibility, Visibility::Public);
    let i = site(&s, &g, "Mid", "L");
    assert_eq!(actual_symbol(&g, actual(&g, i, "a")), Some(a));
    assert_eq!(g.diagnostics.len(), 1);
    let d = &g.diagnostics[0];
    assert_eq!(d.severity, Severity::Warning);
    assert_eq!((d.span.at.line, d.span.at.col), (3, 1));
    assert_eq!(
        d.message,
        "Multiple declarations or definitions for symbol a.  \nThis duplicates the one at line 2, col 1 to line 2, col 6 of module E."
    );
    assert!(measured("ExtendsFirst").contains(&d.message));
    assert!(
        measured("ExtendsFirst").contains("Model checking completed. No error has been found.")
    );
    let (s, g) = model("MissingActual", "R");
    let text = "Substitution missing for symbol a declared at line 2, col 10 to line 2, col 10 of module L \nand instantiated in module Mid.";
    error(&g, ScopeRule::S10, text);
    let d = g.errors().find(|d| d.rule == ScopeRule::S10).unwrap();
    assert_eq!((d.span.at.line, d.span.at.col), (2, 1));
    assert_eq!(s.module(site(&s, &g, "Mid", "L").target).name, "L");
    assert!(measured("MissingActual").contains(text));
    assert!(measured("MissingActual").contains("Error: Parsing or semantic analysis failed."));
    assert!(matches!(
        actual(&g, site(&s, &g, "Mid", "L"), "a").value,
        ActualValue::Unresolved(_)
    ));
}

#[test]
fn private_defaults_and_local_instance_composition() {
    let (s, g) = model("PrivateCopy", "Loc");
    clean(&g);
    let a = kept(&s, &g, "LocMid", "a");
    let inner = site(&s, &g, "LocMid", "LocLib");
    assert_eq!(actual_symbol(&g, actual(&g, inner, "a")), Some(a));
    assert_eq!(g.symbol(a).visibility, Visibility::Local);
    assert!(inner.private_dependencies.contains(&a));
    let outer = site(&s, &g, "Loc", "LocMid");
    assert!(outer.private_dependencies.contains(&a));
    assert!(!module(&s, &g, "LocMid").exports.contains(&a));
    assert!(g.lookup(module(&s, &g, "Loc").context, "M!a").is_none());
    assert!(
        outer.copies.iter().any(|c| c.source == a
            && c.private
            && g.symbol(c.copy).visibility == Visibility::Local)
    );
    holds_one("PrivateCopy");
    for (root, mid, target) in [
        ("Round3LocInstance", "Round3LocInstanceMid", "Round3LocLib"),
        (
            "Round6LocalNamedInstance",
            "Round6LocalNamedInstanceMid",
            "Round3LocLib",
        ),
    ] {
        let (s, g) = produce(&fixture(&format!("{root}.tla")));
        clean(&g);
        let a = actual_symbol(&g, actual(&g, site(&s, &g, mid, target), "a")).unwrap();
        assert_eq!(original_module(&s, &g, a), "Round3LocExport");
        assert_eq!(g.symbol(a).visibility, Visibility::Local);
        assert!(site(&s, &g, root, mid).private_dependencies.contains(&a));
        let text = fs::read_to_string(fixture("semantic/instances/local-mirrors.txt")).unwrap();
        assert!(text.contains(&format!("=== TLC {root}")));
        assert_eq!(text.matches("1 distinct states found").count(), 2);
        assert_eq!(
            text.matches("Model checking completed. No error has been found.")
                .count(),
            2
        );
    }
    for name in ["g1", "g2", "g3"] {
        let (s, g) = model(name, "R");
        clean(&g);
        let (owner, origin) = if name == "g3" {
            ("Mid", "E")
        } else {
            ("R", "R")
        };
        let i = site(&s, &g, owner, "L");
        let a = actual_symbol(&g, actual(&g, i, "a")).unwrap();
        assert_eq!(original_module(&s, &g, a), origin);
        if name == "g3" {
            assert_eq!(g.symbol(a).visibility, Visibility::Local);
            assert!(site(&s, &g, "R", "Mid").private_dependencies.contains(&a));
        } else {
            assert_eq!(g.symbol(a).kind, SymbolKind::Variable);
        }
        holds_one(name);
    }
}

#[test]
fn hole_actuals_stop_before_source_levels() {
    for (root, mid, op, origin) in [
        ("Hole", "HoleMid", "B", ActualOrigin::Explicit),
        ("Hole2", "Hole2Mid", "Op", ActualOrigin::Default),
    ] {
        let (s, g) = model("LevelHoles", root);
        clean(&g);
        let i = site(&s, &g, mid, "HoleLib");
        let a = actual(&g, i, "Op");
        assert_eq!(a.origin, origin);
        assert_eq!(actual_symbol(&g, a), Some(kept(&s, &g, mid, op)));
        assert_eq!((a.declared_arity, a.actual_arity), (1, Some(1)));
        let outer = site(&s, &g, root, mid);
        for name in ["a", "b"] {
            let a = actual(&g, outer, name);
            assert_eq!(a.origin, ActualOrigin::Explicit);
            assert_eq!(actual_symbol(&g, a), Some(kept(&s, &g, root, "x")));
            let ActualValue::Expression(e) = a.value else {
                panic!("expression actual required")
            };
            assert_eq!(g.expressions[e.0].written_module, s.root.unwrap());
        }
        assert!(matches!(i.coverage, Coverage::RetainedGap(_)));
        for rule in [
            InstanceLevelRule::L7Ceiling,
            InstanceLevelRule::L8Capability,
            InstanceLevelRule::L9Links,
            InstanceLevelRule::L10Composition,
            InstanceLevelRule::L11Constancy,
        ] {
            assert!(i.pending_levels.iter().any(|p| p.rule == rule));
        }
        let t = measured("LevelHoles");
        assert!(t.contains(&format!("=== TLC {root}")));
        assert!(t.contains("Level error in instantiating module 'HoleLib':"));
        assert!(t.contains("must be at most 0."));
    }
}
