use super::*;
use crate::{backend, check, parser};

fn body(model: &core::Model, name: &str) -> ExprId {
    model
        .definitions
        .iter()
        .find_map(|definition| {
            if model.symbol(definition.symbol).source_name != name {
                return None;
            }
            match definition.kind {
                DefinitionKind::Value(id) | DefinitionKind::Reach(id) => Some(id),
                _ => None,
            }
        })
        .unwrap()
}

fn evaluations(explorer: &Explorer<'_>) -> usize {
    explorer
        .constants
        .derived
        .tables
        .lock()
        .unwrap()
        .evaluations
}

#[test]
fn derived_diamond_depth_24_is_linear_across_checks_and_transition() {
    let mut source = String::from("state x: Int\nderived d0 = x\n");
    for depth in 1..=24 {
        source.push_str(&format!(
            "derived d{depth} = (d{} + d{}) % 2\n",
            depth - 1,
            depth - 1
        ));
    }
    source.push_str(
        r#"
derived unused_error = 1 // (x - x)
init { x = 1 }
action advance { require d24 == 0
    next { x' = d24 } }
step { advance }
invariant first { d24 == 0 }
invariant second { d24 + d24 == 0 }
spec main { allow Deadlock }
"#,
    );
    let checked = check::check(parser::parse("diamond.tal", &source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let state = State(vec![Value::Int(1)]);
    let mut environment = explorer.scenario_environment("").unwrap();
    let start = crate::clock::Instant::now();
    let before = evaluations(&explorer);
    for name in ["first", "second"] {
        assert!(
            explorer
                .eval_bool(body(&model, name), Some(&state), &mut environment)
                .unwrap()
        );
    }
    let transitions = explorer.successors("", &state).unwrap();
    assert_eq!(transitions.len(), 1);
    assert_eq!(transitions[0].successor, State(vec![Value::Int(0)]));
    assert_eq!(
        evaluations(&explorer) - before,
        25,
        "one evaluation per derived symbol"
    );
    let elapsed = start.elapsed();
    eprintln!("depth 24: 25 derived evaluations, {elapsed:?}");
    assert!(elapsed < Duration::from_secs(5));
}

#[test]
fn derived_contexts_separate_scenarios_states_and_successor_bindings() {
    let source = r#"
param n: Int
state x: Int
derived d = x + n
init { x = 0 }
step { next { x' = x + 1 } }
invariant value { d == x + n }
scenario small { n = 2 }
scenario large { n = 7 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("contexts.tal", source).unwrap()).unwrap();
    let mut model = backend::resolve::resolve(&checked).unwrap();
    let name = model.expressions.iter().position(|expression| {
        matches!(expression.kind, ExprKind::Name(symbol) if model.symbol(symbol).source_name == "d")
    }).map(ExprId).unwrap();
    let mut after_expression = model.expression(name).clone();
    after_expression.kind = ExprKind::After(name);
    let after = ExprId(model.expressions.len());
    model.expressions.push(after_expression);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let mut state = State(vec![Value::Int(1)]);
    for (scenario, n) in [("small", 2), ("large", 7), ("small", 2)] {
        let mut environment = explorer.scenario_environment(scenario).unwrap();
        for x in [1, 3, 1] {
            state.0[0] = Value::Int(x);
            assert_eq!(
                explorer.eval(name, Some(&state), &mut environment).unwrap(),
                Value::Int(x + n)
            );
            for next in [5, 8, 5] {
                environment[model.states[0].0] = Some(Value::Int(next));
                assert_eq!(
                    explorer
                        .eval(after, Some(&state), &mut environment)
                        .unwrap(),
                    Value::Int(next + n)
                );
                assert_eq!(
                    explorer.eval(name, Some(&state), &mut environment).unwrap(),
                    Value::Int(x + n)
                );
            }
        }
    }
}

#[test]
fn generated_derived_captures_follow_binding_and_restoration() {
    let source = r#"
fn identity(local: Int) -> Int { local }
state x: Int
derived captured = x
init { x = 0 }
step { next {} }
invariant value { captured == identity(x) }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("captures.tal", source).unwrap()).unwrap();
    let mut model = backend::resolve::resolve(&checked).unwrap();
    let (local, local_body) = model
        .definitions
        .iter()
        .find_map(|definition| {
            if let DefinitionKind::Function { parameters, body } = &definition.kind {
                Some((parameters[0], *body))
            } else {
                None
            }
        })
        .unwrap();
    let symbol = model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "captured")
        .map(SymbolId)
        .unwrap();
    model
        .definitions
        .iter_mut()
        .find(|definition| definition.symbol == symbol)
        .unwrap()
        .kind = DefinitionKind::Value(local_body);
    let name = model
        .expressions
        .iter()
        .position(|expression| matches!(expression.kind, ExprKind::Name(id) if id == symbol))
        .map(ExprId)
        .unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let state = State(vec![Value::Int(0)]);
    let mut environment = explorer.scenario_environment("").unwrap();
    environment[local.0] = Some(Value::Int(3));
    assert_eq!(
        explorer.eval(name, Some(&state), &mut environment).unwrap(),
        Value::Int(3)
    );
    let mark = environment.mark();
    environment.bind(local.0, Some(Value::Int(7)));
    assert_eq!(
        explorer.eval(name, Some(&state), &mut environment).unwrap(),
        Value::Int(7)
    );
    environment.truncate(mark);
    assert_eq!(
        explorer.eval(name, Some(&state), &mut environment).unwrap(),
        Value::Int(3)
    );
}

#[test]
fn derived_errors_remain_lazy_and_keep_the_body_location() {
    let source = r#"
state x: Int
derived bad = 1 // x
init { x = 0 }
step { next {} }
invariant lazy { True || bad == 0 }
invariant used { bad == 0 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("lazy.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let mut environment = explorer.scenario_environment("").unwrap();
    let zero = State(vec![Value::Int(0)]);
    assert!(
        explorer
            .eval_bool(body(&model, "lazy"), Some(&zero), &mut environment)
            .unwrap()
    );
    let expected = explorer
        .eval(body(&model, "bad"), Some(&zero), &mut environment)
        .unwrap_err();
    for _ in 0..2 {
        let actual = explorer
            .eval_bool(body(&model, "used"), Some(&zero), &mut environment)
            .unwrap_err();
        assert_eq!(actual.message, expected.message);
        assert_eq!(actual.source, expected.source);
    }
    let one = State(vec![Value::Int(1)]);
    assert!(
        !explorer
            .eval_bool(body(&model, "used"), Some(&one), &mut environment)
            .unwrap()
    );
    assert!(
        explorer
            .eval_bool(body(&model, "used"), Some(&zero), &mut environment)
            .is_err()
    );
}

#[test]
fn derived_table_isolated_between_explorers_and_threads() {
    let source = "state x: Int\nderived d = x\ninit { x = 0 }\nstep { next {} }\ninvariant p { d == x }\nspec main {}\n";
    let checked = check::check(parser::parse("owners.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let other = Explorer::new(&model, &checked, &arena);
    let state = State(vec![Value::Int(2)]);
    std::thread::scope(|scope| {
        for explorer in [&explorer, &explorer, &other] {
            let model = &model;
            let state = &state;
            scope.spawn(move || {
                explorer.constants.derived.with_worker(|| {
                    let mut environment = explorer.scenario_environment("").unwrap();
                    assert!(
                        explorer
                            .eval_bool(body(model, "p"), Some(state), &mut environment)
                            .unwrap()
                    );
                });
            });
        }
    });
    for (explorer, expected) in [(&explorer, 1), (&other, 1), (&explorer, 0)] {
        let mut environment = explorer.scenario_environment("").unwrap();
        let before = evaluations(explorer);
        assert!(
            explorer
                .eval_bool(body(&model, "p"), Some(&state), &mut environment)
                .unwrap()
        );
        assert_eq!(evaluations(explorer) - before, expected);
    }
}

#[test]
fn compound_derived_cache_is_cleared_at_the_collection_safepoint() {
    let source = r#"
state xs: List(Int)
derived appended = list.append(xs, 2)
init { xs = [1] }
step { next {} }
invariant correct { list.length(appended) == 2 }
spec main {}
"#;
    let checked = check::check(parser::parse("derived-gc.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "DerivedGc").unwrap();
    let arena = ValueArena::default();
    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
    explorer.value_collection = true;
    let prepared = search_setup::prepare(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        &Options::default(),
        Instant::now(),
        None,
    )
    .unwrap_or_else(|_| panic!("prepare must succeed"));
    for _ in 0..3 {
        {
            let state = prepared.initial_frontier[0].1.decode(&arena);
            let mut environment = explorer.scenario_environment("main").unwrap();
            assert!(
                explorer
                    .eval_bool(
                        body(&compilation.source, "correct"),
                        Some(&state),
                        &mut environment,
                    )
                    .unwrap()
            );
        }
        assert!(
            !explorer
                .constants
                .derived
                .tables
                .lock()
                .unwrap()
                .values()
                .is_empty()
        );
        explorer.next_value_collection.store(0, Ordering::Relaxed);
        // Only encoded state bytes and registered graph roots survive here.
        unsafe {
            explorer.collect_value_garbage(&prepared.graph, &[]);
        }
        assert!(
            explorer
                .constants
                .derived
                .tables
                .lock()
                .unwrap()
                .values()
                .is_empty()
        );
    }
}
