use super::*;
use crate::{backend, check, parser};

#[test]
fn compiled_deep_expression_build_evaluate_and_drop_are_stack_safe() {
    let checked = crate::check::check(
        crate::parser::parse(
            "deep-compiled.tal",
            "state x: Bool\ninit { x = True }\nstep { next {} }\nspec main { allow Deadlock }\n",
        )
        .unwrap(),
    )
    .unwrap();
    let mut model = crate::backend::resolve::resolve(&checked).unwrap();
    let mut root = ExprId(
        model
            .expressions
            .iter()
            .position(|e| matches!(e.kind, ExprKind::Literal(Literal::Bool(true))))
            .unwrap(),
    );
    for _ in 0..32768 {
        let mut expression = model.expression(root).clone();
        expression.kind = ExprKind::Unary(Unary::Not, root);
        root = ExprId(model.expressions.len());
        model.expressions.push(expression);
    }
    let arena = ValueArena::default();
    let compiled = Explorer::new(&model, &checked, &arena);
    assert_eq!(
        compiled
            .eval(root, None, &mut Environment::new(model.symbols.len()))
            .unwrap(),
        Value::Bool(true),
    );
    drop(compiled);
}

#[test]
fn action_relation_is_generated_once_for_twenty_targets_and_properties() {
    let source = r#"
state x: Int
init { x = 0 }
action select { choose i in 1..20 { next { x' = i } } }
step { select }
invariant first { select }
invariant second { select }
spec main {}
"#;
    let checked = check::check(parser::parse("relations.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let mut environment = explorer.scenario_environment("").unwrap();
    let before = State(vec![Value::Int(0)]);
    for target in 1..=21 {
        let after = State(vec![Value::Int(target)]);
        for name in ["first", "second"] {
            assert_eq!(
                explorer
                    .eval_step_bool(
                        model
                            .definitions
                            .iter()
                            .find_map(|d| {
                                if model.symbol(d.symbol).source_name == name
                                    && let DefinitionKind::Value(body) = d.kind
                                {
                                    Some(body)
                                } else {
                                    None
                                }
                            })
                            .unwrap(),
                        &before,
                        &after,
                        &mut environment
                    )
                    .unwrap(),
                target <= 20
            );
        }
    }
    let tables = explorer.action_relations.lock().unwrap();
    assert_eq!(tables.generations, 1);
}

#[test]
fn compiled_nested_reads_borrow_state_and_parameter_elements() {
    let source = r#"
fn lookup(values: Map(Int, Map(Int, String)), key: Int) -> String { values[key + 1][2] }
state values: Map(Int, Map(Int, String))
init { values = {1: {2: "kept"}} }
step { next {} }
invariant correct { values[1][2] == lookup(values, 0) }
spec main {}
"#;
    let checked = check::check(parser::parse("borrowed.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let arena = crate::explore::ValueArena::default();
    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
    explorer.no_read_owned = true;
    explorer.compiled = compile(&explorer);
    let nested = Value::Map(
        [(
            Value::Int(1),
            Value::Map(
                [(Value::Int(2), Value::String(arena.string("kept")))]
                    .into_iter()
                    .collect_map(&arena),
            ),
        )]
        .into_iter()
        .collect_map(&arena),
    );
    let state = State(vec![nested]);
    let mut environment = Environment::new(explorer.model.symbols.len());
    let mut cache = EvalCache::default();
    let (parameters, body) = explorer
        .model
        .definitions
        .iter()
        .find_map(|definition| {
            if let DefinitionKind::Function { parameters, body } = &definition.kind {
                Some((parameters, *body))
            } else {
                None
            }
        })
        .unwrap();
    environment[parameters[0].0] = Some(nested);
    environment[parameters[1].0] = Some(Value::Int(0));
    let borrowed = explorer
        .eval_read(body, Some(&state), &mut environment, &mut cache)
        .unwrap();
    let Value::Map(map) = environment[parameters[0].0].as_ref().unwrap() else {
        unreachable!()
    };
    let Value::Map(inner) = map.get(&Value::Int(1)).unwrap() else {
        unreachable!()
    };
    assert!(std::ptr::eq(
        borrowed.get(&explorer, Some(&state), &environment),
        inner.get(&Value::Int(2)).unwrap()
    ));
    let state_index = explorer
        .model
        .expressions
        .iter()
        .enumerate()
        .find_map(|(id, expression)| {
            let ExprKind::Index(base, _) = expression.kind else {
                return None;
            };
            let ExprKind::Index(root, _) = explorer.model.expression(base).kind else {
                return None;
            };
            let ExprKind::Name(symbol) = explorer.model.expression(root).kind else {
                return None;
            };
            explorer.state_indices[symbol.0].map(|_| ExprId(id))
        })
        .unwrap();
    let borrowed = explorer
        .eval_read(state_index, Some(&state), &mut environment, &mut cache)
        .unwrap();
    let Value::Map(map) = &state.0[0] else {
        unreachable!()
    };
    let Value::Map(inner) = map.get(&Value::Int(1)).unwrap() else {
        unreachable!()
    };
    assert!(std::ptr::eq(
        borrowed.get(&explorer, Some(&state), &environment),
        inner.get(&Value::Int(2)).unwrap()
    ));
    assert_eq!(cache.expression_depth, 0);
}
