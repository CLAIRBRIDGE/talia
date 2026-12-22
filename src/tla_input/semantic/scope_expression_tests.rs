use super::*;

#[test]
fn formals_domains_and_calls() {
    let (_, g) = inline("a == 0\nF(a) == a");
    assert!(g.errors().any(|d| d.rule == ScopeRule::S3));
    let (s, g) = inline("F(a) == a\na == 0");
    clean(&g);
    let formal = g.symbol(kept(&s, &g, "F")).formals[0];
    assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id))) if id == formal)));
    let (_, g) = inline("Inv == \\A i \\in {0}, j \\in {i} : TRUE");
    error(&g, ScopeRule::S1, "Unknown operator: `i'.");
    let (_, g) = inline("Inv == \\A i \\in {0}, j \\in {0} : i = j");
    clean(&g);
    let (_, g) = inline("F(p) == p\nUnused == F(0, 0)");
    error(&g, ScopeRule::S5, "The operator F requires 1 arguments.");
    let (_, g) = inline("CONSTANT F(_)\nUnused == F(0, 0)");
    error(&g, ScopeRule::S5, "The operator F requires 1 arguments.");
    let (_, g) = inline("Id(p) == p\nUse(Op(_)) == Op(0)\nGood == Use(Id)");
    clean(&g);
    let (_, g) = inline("Use(Op(_)) == Op(TRUE)\nGood == Use(~)");
    clean(&g);
    let (_, g) = inline("Id(p) == p\nBad == Id(LAMBDA q : q)");
    error(
        &g,
        ScopeRule::S5,
        "LAMBDA expression used where an expression is required.",
    );
    let tokens = crate::tla_input::lexer::lex("R", "Id(+)").unwrap();
    assert_eq!(tokens.len(), 2);
    assert!(tokens[1].is_op("(+)"));
    let (_, g) = inline("EXTENDS Naturals\nId(p) == p\nBad == Id(+)");
    clean(&g);
    assert!(
        g.expressions
            .iter()
            .any(|e| e.constructor == "RetainedSyntax")
    );
    let (_, g) = inline("EXTENDS Naturals\nId(p) == p\nBad == Id( + )");
    error(
        &g,
        ScopeRule::S5,
        "Unsupported expression type `N_GenInfixOp'.",
    );
    let (_, g) = inline("Use(Op(_)) == Op(0)\nBad == Use(TRUE)");
    error(
        &g,
        ScopeRule::S5,
        "Expected arity 1 but found operator of arity 0.",
    );
    let (_, g) = inline("F(p) == F(p)");
    error(&g, ScopeRule::S1, "Unknown operator: `F'.");
    let (_, g) = inline("f[n \\in {0}] == IF n = 0 THEN 0 ELSE f[n]");
    clean(&g);
    let (_, g) = inline("f[n \\in f] == n");
    error(&g, ScopeRule::S1, "Unknown operator: `f'.");
    let (_, g) = inline("a == 0\nUse(Op(_)) == Op(0)\nUnused == Use(LAMBDA a : a)");
    assert!(g.errors().any(|d| d.rule == ScopeRule::S3));
    let (_, g) = inline("Use(Op(_)) == Op(0)\nGood == Use(LAMBDA a : a)\na == 0");
    clean(&g);
    let (_, g) = inline("Good == CHOOSE a \\in {0} : a = 0\na == 0");
    clean(&g);
    let (_, g) = inline("a == 0\nBad == {a \\in {0} : TRUE}");
    assert!(g.errors().any(|d| d.rule == ScopeRule::S3));
}

#[test]
fn let_order_and_recursion() {
    let (_, g) = inline("Unused == LET A == B B == TRUE IN A");
    error(&g, ScopeRule::S1, "Unknown operator: `B'.");
    let (_, g) = inline("Good == LET A == TRUE B == A IN B");
    clean(&g);
    assert!(g.gaps.is_empty(), "{:?}", g.gaps);
    let (s, g) = inline("RECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE F(n)");
    clean(&g);
    let f = kept(&s, &g, "F");
    assert!(g.symbol(f).recursive && g.symbol(f).defined);
    assert_eq!(g.symbols.iter().filter(|s| s.name == "F").count(), 1);
    let (_, g) = inline("RECURSIVE F(_)\nCONSTANT N\nF(n) == IF n = 0 THEN 0 ELSE F(n)");
    error(
        &g,
        ScopeRule::S11,
        "A declaration may not appear within a recursive definition section.",
    );
    let (_, g) = inline("RECURSIVE F(_)");
    error(
        &g,
        ScopeRule::S11,
        "Symbol F declared in RECURSIVE statement but not defined.",
    );
    let (_, g) = inline("RECURSIVE F(_)\nF == 0");
    error(
        &g,
        ScopeRule::S11,
        "Definition of F has different arity than its RECURSIVE declaration.",
    );
    for body in [
        "RECURSIVE F(_, _)\nF(Op(_), n) == F(Op, n)",
        "Good == LET RECURSIVE F(_, _) F(Op(_), n) == n IN TRUE",
        "RECURSIVE F\nF == 0",
        "RECURSIVE f\nf[n \\in {0}] == n",
    ] {
        let (_, g) = inline(body);
        clean(&g);
    }
    for body in [
        "RECURSIVE F(_, _)\nF(n, Op(_)) == n",
        "RECURSIVE F(_)\nF(Op(_), n) == n",
        "Bad == LET RECURSIVE F(_, _) F(n, Op(_)) == n IN TRUE",
    ] {
        let (_, g) = inline(body);
        error(
            &g,
            ScopeRule::S11,
            "Definition of F has different arity than its RECURSIVE declaration.",
        );
    }
    let (_, g) = inline("RECURSIVE f(_)\nf[n \\in {0}] == n");
    error(
        &g,
        ScopeRule::S11,
        "Function f has operator arguments in its RECURSIVE declaration.",
    );
    let (_, g) = inline("Good == LET RECURSIVE F(_) F(n) == IF n = 0 THEN 0 ELSE F(n) IN F(0)");
    clean(&g);
    assert!(g.gaps.is_empty(), "{:?}", g.gaps);
    let (_, g) = inline("Bad == LET A == F(0) RECURSIVE F(_) F(n) == n IN A");
    error(&g, ScopeRule::S1, "Unknown operator: `F'.");
    let (_, g) = inline("RECURSIVE F(_)\nBad == LET F(n) == n IN F(0)");
    error(
        &g,
        ScopeRule::S11,
        "Recursive operator F defined at wrong LET/IN level.",
    );
    let folder = Folder::new();
    folder.module("L", "A == TRUE");
    let (_, g) = produce(&folder.module("R", "RECURSIVE F(_)\nINSTANCE L\nF(n) == n"));
    clean(&g);
    assert_eq!(g.instances.len(), 1);
    for (unit, message) in [
        ("VARIABLE x", "A VARIABLE declaration"),
        ("THEOREM T == TRUE", "A THEOREM"),
        ("ASSUME TRUE", "An ASSUME"),
        ("PROOF OMITTED", "A proof"),
        ("USE TRUE", "A USE or HIDE"),
        ("---- MODULE Inner ----\n====", "A MODULE "),
    ] {
        let (_, g) = inline(&format!("RECURSIVE F(_)\n{unit}\nF(n) == n"));
        error(
            &g,
            ScopeRule::S11,
            &format!("{message} may not appear within a recursive definition section."),
        );
    }
}

#[test]
fn label_identity_sets() {
    let tokens = crate::tla_input::lexer::lex("R", "TRUE /\\ FALSE /\\ TRUE").unwrap();
    let mut parser = crate::tla_input::parser::Parser::new("R", tokens);
    let default = parser.expr().unwrap();
    assert!(
        matches!(&default.kind, crate::tla_input::ast::Kind::Junction(_, xs)
        if xs.len() == 3)
    );
    let (_, g) = inline("Inv == \\A i \\in {0} : P:: i = 0");
    error(
        &g,
        ScopeRule::S13,
        "Label P must contain formal parameter `i'.",
    );
    let (_, g) = inline("Inv == \\A i \\in {0} : P(i):: i = 0");
    clean(&g);
    assert_eq!(g.labels.len(), 1);
    assert_eq!(g.labels[0].params, g.labels[0].active_binders);
    let (_, g) = inline("F(p) == P:: p = p");
    clean(&g);
    assert!(g.labels[0].active_binders.is_empty());
    let (_, g) = inline("F(p) == P(p):: p = p");
    error(
        &g,
        ScopeRule::S13,
        "Label P declares extra parameter(s)  p  ",
    );
    let (_, g) = inline("Inv == \\A i \\in {0} : P(i,i):: TRUE");
    error(
        &g,
        ScopeRule::S13,
        "Repeated formal parameter i \nin label `P'.",
    );
    let (s, g) = inline("a == 0\nInv == P(a):: TRUE");
    error(&g, ScopeRule::S13, "Illegal parameter a of label `P'.");
    error(
        &g,
        ScopeRule::S13,
        "Label P declares extra parameter(s)  a  ",
    );
    assert_eq!(g.errors().count(), 2);
    let dummy = g.labels[0].params[0];
    assert_ne!(dummy, kept(&s, &g, "a"));
    assert_eq!(g.symbol(dummy).kind, SymbolKind::Formal);
    let (_, g) = inline("Inv == (P:: TRUE) /\\ (P:: FALSE)");
    error(&g, ScopeRule::S13, "Duplicate label `P'.");
    assert_eq!(g.labels.len(), 2);
    assert_eq!(g.labels[0].set, g.labels[1].set);
    let (_, g) = inline("Inv == (P:: (TRUE /\\ FALSE)) /\\ (Q:: TRUE)");
    clean(&g);
    assert_eq!(g.labels.len(), 2);
    assert_eq!(g.labels[0].set, g.labels[1].set);
    assert_eq!(g.expressions[g.labels[0].body.0].children.len(), 2);
    let (_, g) = inline("Inv == (P:: TRUE) /\\ (\\A i \\in {0} : Q(i):: i = 0)");
    clean(&g);
    assert_eq!(g.labels[0].set, g.labels[1].set);
    assert_eq!(g.labels[1].params, g.labels[1].active_binders);
    let (_, g) = inline("Inv == P:: (P:: TRUE)");
    clean(&g);
    assert_ne!(g.labels[0].set, g.labels[1].set);
    let (_, g) = inline("f == [a |-> 0]\nInv == [f EXCEPT !.a = P:: 1]");
    error(
        &g,
        ScopeRule::S13,
        "Labels inside EXCEPT clauses are not yet implemented.",
    );
    let (_, g) = inline("ASSUME P:: TRUE");
    error(&g, ScopeRule::S13, "Label not in definition or proof step.");
    let (_, g) = inline("ASSUME A == P:: TRUE");
    clean(&g);
}

#[test]
fn operator_argument_positions() {
    let (_, g) = inline("EXTENDS Sequences\nGood == SelectSeq(<<0>>, LAMBDA q : q = 0)");
    clean(&g);
    let (_, g) = inline("Bad == UNION(LAMBDA q : q)");
    error(
        &g,
        ScopeRule::S5,
        "LAMBDA expression used where an expression is required.",
    );
    let (_, g) = inline("Use(Op(_)) == Op(0)\nBad == Use(LAMBDA p, q : p)");
    error(
        &g,
        ScopeRule::S5,
        "Lambda expression with arity 2 used as argument 1 of operator `Use', \nbut an operator of arity 1 is required.",
    );
    let (_, g) = inline("Use(Op(_)) == Op(0)\nBad == Use(Missing)");
    error(&g, ScopeRule::S1, "Unknown operator: `Missing'.");
    assert_eq!(g.errors().count(), 2);
    let folder = Folder::new();
    folder.module("L", "Id(p) == p\nUse(Op(_)) == Op(0)");
    let (_, g) = produce(&folder.module(
        "R",
        "LOCAL INSTANCE L\nGood == Use(LAMBDA q : q)\nAlso == Use(~)",
    ));
    clean(&g);
    let lambda = g
        .expressions
        .iter()
        .find(|e| e.constructor == "LAMBDA")
        .unwrap();
    assert!(matches!(lambda.coverage, Coverage::RetainedGap(_)));
    assert_eq!(lambda.binders.len(), 1);
    assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id))) if id == lambda.binders[0])));
    let (_, g) = produce(&folder.module(
        "R",
        "Use(Op(_)) == Op(0)\nLOCAL INSTANCE L\nGood == Use(Id)",
    ));
    clean(&g);
    assert!(
        g.expressions
            .iter()
            .any(|e| matches!(e.occurrence, Some(OccurrenceBinding::PendingInstances(_))))
    );
    let (_, g) = produce(&folder.module(
        "R",
        "Id(p) == p\nLOCAL INSTANCE L\nBad == Use(LAMBDA q : Id(LAMBDA r : r))",
    ));
    error(
        &g,
        ScopeRule::S5,
        "LAMBDA expression used where an expression is required.",
    );
    let (s, g) =
        produce(&folder.module("R", "I(Op(_)) == INSTANCE L\nGood == I(LAMBDA q : q)!Id(0)"));
    clean(&g);
    assert_eq!(g.instances.len(), 1);
    assert!(g.expressions.iter().any(|e| matches!(
        e.occurrence,
        Some(OccurrenceBinding::RetainedSelector { .. })
    )));
    let complete = ScopeGraph::produce_instances(&s);
    clean(&complete);
    let good = complete.symbol(kept(&s, &complete, "Good")).body.unwrap();
    let call = &complete.expressions[good.0];
    assert_eq!(call.children.len(), 2);
    assert_eq!(
        complete.expressions[call.children[0].0].constructor,
        "LAMBDA"
    );
    assert!(matches!(call.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id)))
        if id == kept(&s, &complete, "I!Id")));
}

#[test]
fn functions_temporal_and_postfix() {
    let (_, g) = inline("f[a \\in {0}, b \\in {0}] == a\nBad == f[0,0,0]");
    error(
        &g,
        ScopeRule::S5,
        "Function 'f' is defined with 2 parameters, but is applied to 3 arguments.",
    );
    let (_, g) = inline("f[a \\in {0}, b \\in {0}] == a\nGood == f[<<0,0>>]");
    clean(&g);
    let (_, g) = inline("Hide == \\EE y : y = y");
    clean(&g);
    assert!(g.gaps.is_empty(), "{:?}", g.gaps);
    let y = g.symbols.iter().find(|s| s.name == "y").unwrap();
    assert_eq!(y.declared_level, Some(DeclaredLevel::State));
    assert!(
        g.expressions
            .iter()
            .any(|e| e.constructor == "TemporalQuantifier")
    );
    let raw = crate::tla_input::raw::RawSource::parse(
        "R",
        "---- MODULE R ----\na ^+ == a\nValue == TRUE ^+\n====",
    )
    .unwrap();
    let projected = raw.project().unwrap();
    assert!(
        matches!(&projected.units.last().unwrap(), crate::tla_input::ast::Unit::Def(d)
        if matches!(&d.body, crate::tla_input::ast::DefBody::Expr(e) if matches!(e.kind, crate::tla_input::ast::Kind::Unsupported(_))))
    );
    let (_, g) = inline("a ^+ == a\nValue == TRUE ^+");
    clean(&g);
    assert!(g.gaps.is_empty(), "{:?}", g.gaps);
    let (_, g) = inline("Bad == Missing ^+");
    error(
        &g,
        ScopeRule::S1,
        "Could not find declaration or definition of symbol '^+'.",
    );
    error(
        &g,
        ScopeRule::S1,
        "Couldn't resolve postfix operator symbol `^+'.",
    );
}

#[test]
fn nested_label_and_instance_boundaries() {
    let (_, g) = inline("f[n \\in P:: {0}] == n");
    error(&g, ScopeRule::S13, "Label not in definition or proof step.");
    let (_, g) = inline("Good == LET f[n \\in P:: {0}] == n IN f[0]");
    clean(&g);
    let (_, g) = inline("Good == LET A == P:: TRUE IN P:: A");
    clean(&g);
    assert_ne!(g.labels[0].set, g.labels[1].set);

    let (_, g) = inline("f == [a |-> 0]\nBad == [f EXCEPT !.a = LET Q == P:: TRUE IN Q]");
    error(
        &g,
        ScopeRule::S13,
        "Labels inside EXCEPT clauses are not yet implemented.",
    );
    let (_, g) = inline("Use(Op(_)) == Op(0)\nGood == Use(LAMBDA a : P(a):: a)");
    clean(&g);
    assert_eq!(g.labels[0].params, g.labels[0].active_binders);
    let folder = Folder::new();
    folder.module("L", "CONSTANT c\nValue == c");
    let (s, g) = produce(&folder.module(
        "R",
        "Outer(p) == LET I(r) == INSTANCE L WITH c <- p IN TRUE\nLater == TRUE",
    ));
    clean(&g);
    let site = g
        .instances
        .iter()
        .find(|i| i.owner == s.root.unwrap())
        .unwrap();
    assert_eq!(site.name.as_deref(), Some("I"));
    assert_eq!(site.formals[0].name.text, "r");
    assert!(g.lookup(site.site, "p").is_some());
    assert!(g.lookup(site.site, "r").is_none());
    assert!(g.lookup(site.site, "Later").is_none());
    assert!(g.lookup(site.site, "Outer").is_none());
}
