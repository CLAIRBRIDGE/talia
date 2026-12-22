use super::*;

fn model() -> core::Model {
    let source = "type Phase { Ready\nDone }\nstate phase: Phase\ninit { phase = Ready }\nfn seed(expected: Phase) -> Bool { phase == expected }\naction finish { require seed(Ready)\nnext { phase' = Done } }\nstep { finish }\n";
    let checked =
        crate::check::check(crate::parser::parse("view-dag.tal", source).unwrap()).unwrap();
    resolve::resolve(&checked).unwrap()
}

fn expression(
    model: &mut core::Model,
    kind: core::ExprKind,
    prototype: core::ExprId,
) -> core::ExprId {
    let mut value = model.expression(prototype).clone();
    value.kind = kind;
    let id = core::ExprId(model.expressions.len());
    model.expressions.push(value);
    id
}

#[test]
fn dag_view_helpers_and_parameter_subtrees_keep_the_same_constraint() {
    let mut model = model();
    let seed = model
        .definitions
        .iter()
        .find(|definition| model.symbol(definition.symbol).source_name == "seed")
        .unwrap()
        .symbol;
    let mut root = core::ExprId(
        model
            .expressions
            .iter()
            .position(
                |value| matches!(&value.kind, core::ExprKind::Call(symbol, _) if *symbol == seed),
            )
            .unwrap(),
    );
    for i in 0..40 {
        let symbol = core::SymbolId(model.symbols.len() + i);
        let body = expression(
            &mut model,
            core::ExprKind::Binary(core::Binary::And, root, root),
            root,
        );
        let mut definition = model
            .definitions
            .iter()
            .find(|definition| definition.symbol == seed)
            .unwrap()
            .clone();
        definition.symbol = symbol;
        definition.kind = core::DefinitionKind::Function {
            parameters: Vec::new(),
            body,
        };
        model.definitions.push(definition);
        root = expression(&mut model, core::ExprKind::Call(symbol, Vec::new()), root);
    }
    let variants = BTreeSet::from(["Ready".into(), "Done".into()]);
    let constraint = resolved_constrained_variants(
        &model,
        &Expander::new(&model),
        &[root],
        "phase",
        &variants,
        &variants::KeyMatch::Any,
    )
    .unwrap();
    assert_eq!(constraint.values, BTreeSet::from(["Ready".into()]));
    assert_eq!(constraint.qualifier, None);

    let symbol = core::SymbolId(model.symbols.len() + 40);
    let parameter = core::SymbolId(model.symbols.len() + 41);
    let name = expression(&mut model, core::ExprKind::Name(parameter), root);
    let body = expression(
        &mut model,
        core::ExprKind::Binary(core::Binary::And, name, name),
        root,
    );
    let mut definition = model.definitions[0].clone();
    definition.symbol = symbol;
    definition.kind = core::DefinitionKind::Function {
        parameters: vec![parameter],
        body,
    };
    model.definitions.push(definition);
    for _ in 0..40 {
        root = expression(&mut model, core::ExprKind::Call(symbol, vec![root]), root);
    }
    let constraint = resolved_constrained_variants(
        &model,
        &Expander::new(&model),
        &[root],
        "phase",
        &variants,
        &variants::KeyMatch::Any,
    )
    .unwrap();
    assert_eq!(constraint.values, BTreeSet::from(["Ready".into()]));
    let left = Expander::new(&model).expression(root);
    let right = Expander::new(&model).expression(root);
    assert!(expression_equality::equal(&left, &right));
}

#[test]
fn dag_view_cache_keeps_recursive_context_and_distinct_substitutions() {
    let mut model = model();
    let prototype = core::ExprId(0);
    let a = core::SymbolId(model.symbols.len());
    let b = core::SymbolId(model.symbols.len() + 1);
    let call_a = expression(&mut model, core::ExprKind::Call(a, Vec::new()), prototype);
    let call_b = expression(&mut model, core::ExprKind::Call(b, Vec::new()), prototype);
    for (symbol, body) in [(a, call_b), (b, call_a)] {
        let mut definition = model.definitions[0].clone();
        definition.symbol = symbol;
        definition.kind = core::DefinitionKind::Function {
            parameters: Vec::new(),
            body,
        };
        model.definitions.push(definition);
    }
    let expander = Expander::new(&model);
    assert!(
        matches!(expander.expression(call_a).as_ref(), AnalyzedExpr::Call(symbol, _) if *symbol == a)
    );
    assert!(
        matches!(expander.expression(call_b).as_ref(), AnalyzedExpr::Call(symbol, _) if *symbol == b)
    );
}

#[test]
fn dag_view_substitutions_have_distinct_cache_keys() {
    let mut model = model();
    let seed = model
        .definitions
        .iter()
        .find(|definition| model.symbol(definition.symbol).source_name == "seed")
        .unwrap()
        .symbol;
    let ready = core::ExprId(model.expressions.iter().position(|value| matches!(&value.kind, core::ExprKind::Literal(core::Literal::Enum { variant, .. }) if variant == "Ready")).unwrap());
    let done = core::ExprId(model.expressions.iter().position(|value| matches!(&value.kind, core::ExprKind::Literal(core::Literal::Enum { variant, .. }) if variant == "Done")).unwrap());
    let a = expression(&mut model, core::ExprKind::Call(seed, vec![ready]), ready);
    let b = expression(&mut model, core::ExprKind::Call(seed, vec![done]), ready);
    let expander = Expander::new(&model);
    let variants = BTreeSet::from(["Ready".into(), "Done".into()]);
    let mut cache = BTreeMap::new();
    for (id, expected) in [(a, "Ready"), (b, "Done"), (a, "Ready")] {
        let value = expander.expression(id);
        let constraint = variants::resolved_expression_variants(
            &model,
            &value,
            "phase",
            None,
            &variants,
            &variants::KeyMatch::Any,
            &mut cache,
        )
        .unwrap();
        assert_eq!(constraint.values, BTreeSet::from([expected.into()]));
    }
}
