use super::*;
use crate::{backend, check, parser};

fn property(model: &core::Model, name: &str) -> ExprId {
    model
        .definitions
        .iter()
        .find_map(|definition| {
            if model.symbol(definition.symbol).source_name == name
                && let DefinitionKind::Value(body) = definition.kind
            {
                return Some(body);
            }
            None
        })
        .unwrap()
}

#[test]
fn repeated_dynamic_calls_and_properties_share_body_and_validation() {
    let source = r#"
fn total(m: Map(Int, 0..100)) -> 0..100 { m[0] + m[1] }
state m: Map(Int, Int)
init { m = {0: 1, 1: 2} }
step { next {} }
invariant first { all i in 1..24 { total(m) == 3 } }
invariant second { total(m) == 3 }
spec main {}
"#;
    let checked = check::check(parser::parse("dynamic-memo.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let state = State(vec![Value::Map(ValueMap::new(
        &arena,
        [
            (Value::Int(0), Value::Int(1)),
            (Value::Int(1), Value::Int(2)),
        ],
    ))]);
    let mut environment = explorer.scenario_environment("").unwrap();
    let mut cache = EvalCache::default();
    for name in ["first", "second"] {
        assert!(
            explorer
                .eval_bool_cached(
                    property(&model, name),
                    Some(&state),
                    &mut environment,
                    &mut cache
                )
                .unwrap()
        );
    }
    assert_eq!(cache.body_evaluations, 1);
    assert_eq!(
        cache.validations.len(),
        2,
        "one argument and one result certificate"
    );
    let changed = State(vec![Value::Map(ValueMap::new(
        &arena,
        [
            (Value::Int(0), Value::Int(2)),
            (Value::Int(1), Value::Int(2)),
        ],
    ))]);
    assert!(
        !explorer
            .eval_bool(property(&model, "second"), Some(&changed), &mut environment)
            .unwrap()
    );
}

#[test]
fn decreases_diamond24_carries_each_frame_measure() {
    let source = r#"
fn walk(n: Int) -> Int
  requires n >= 0
  decreases n + 0
{ if n == 0 { 1 } else { walk(n - 1) + walk(n - 1) } }
state x: Int
init { x = 0 }
step { next {} }
invariant correct { walk(24) == 16777216 }
spec main {}
"#;
    let checked = check::check(parser::parse("measures.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let mut environment = explorer.scenario_environment("").unwrap();
    let mut cache = EvalCache::default();
    assert!(
        explorer
            .eval_bool_cached(
                property(&model, "correct"),
                Some(&State(vec![Value::Int(0)])),
                &mut environment,
                &mut cache
            )
            .unwrap()
    );
    assert_eq!(cache.body_evaluations, 25);
    assert_eq!(
        cache.measure_evaluations, 49,
        "root once and one callee check per edge"
    );
    assert!(cache.measures.is_empty());
    assert_eq!(cache.recursion_depth, 0);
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
                    .eval_step_bool(property(&model, name), &before, &after, &mut environment)
                    .unwrap(),
                target <= 20
            );
        }
    }
    let tables = explorer.action_relations.lock().unwrap();
    assert_eq!(tables.generations, 1);
}

#[test]
fn map_memo_key_hash_work_is_constant_for_large_shared_arguments() {
    #[derive(Default)]
    struct Count(usize);
    impl Hasher for Count {
        fn finish(&self) -> u64 {
            0
        }
        fn write(&mut self, bytes: &[u8]) {
            self.0 += bytes.len();
        }
    }
    let arena = ValueArena::default();
    let mut counts = Vec::new();
    for size in [1, 100, 10000] {
        let map = Value::Map(ValueMap::new(
            &arena,
            (0..size).map(|i| (Value::Int(i), Value::Int(i + 1))),
        ));
        let key = EvalCacheKey {
            symbol: SymbolId(0),
            arguments: vec![map],
            captures: vec![],
        };
        let mut count = Count::default();
        for _ in 0..24 {
            key.hash(&mut count);
        }
        counts.push(count.0);
    }
    assert_eq!(counts[0], counts[1]);
    assert_eq!(counts[1], counts[2]);
}

#[test]
fn certified_map_updates_validate_changed_cells_across_24_states() {
    let entries = (0..100)
        .map(|i| format!("{i}: 0"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        r#"
param limit: Int
state cells[0..99]: 0..limit
state plain: Map(Int, Int)
state tick: Int
init {{
  cells = {{{entries}}}
  plain = {{{entries}}}
  tick = 0
}}
action advance {{ require tick < 24
  next {{
    cells'[0] = cells[0] + 1
    plain'[0] = plain[0] + 1
    tick' = tick + 1
  }}
}}
step {{ advance }}
scenario large {{ limit = 100 }}
scenario small {{ limit = 2 }}
spec main {{}}
"#
    );
    let checked =
        check::check(parser::parse("incremental-validation.tal", &source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let type_start = value_types::TYPE_VISITS.with(|count| count.get());
    let range_start = refinements::REFINEMENT_VISITS.with(|count| count.get());
    let mut state = explorer.initial_states("large").unwrap().remove(0);
    let mut environment = explorer.scenario_environment("large").unwrap();
    assert!(explorer.structural(&state, &mut environment).unwrap());
    for _ in 0..24 {
        state = explorer
            .successors("large", &state)
            .unwrap()
            .remove(0)
            .successor;
        assert!(explorer.structural(&state, &mut environment).unwrap());
    }
    let type_visits = value_types::TYPE_VISITS.with(|count| count.get()) - type_start;
    let range_visits = refinements::REFINEMENT_VISITS.with(|count| count.get()) - range_start;
    assert!(type_visits < 700, "type visits: {type_visits}");
    assert!(range_visits < 300, "range visits: {range_visits}");
    assert_eq!(explorer.state_validation.lock().unwrap().domains.len(), 1);
    state.0[2] = Value::Int(0);
    let error = explorer.successors("small", &state).unwrap_err();
    assert_eq!(error.message, "cells is outside its declared range");
}

#[test]
fn evaluation_value_caches_clear_before_each_sweep() {
    let source = r#"
state xs: List(0..10)
init { xs = [1] }
action hold { next {} }
step { hold }
invariant correct { hold }
spec main {}
"#;
    let checked = check::check(parser::parse("evaluation-gc.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "EvaluationGc").unwrap();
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
    .unwrap_or_else(|_| panic!("prepare"));
    for _ in 0..3 {
        {
            let state = prepared.initial_frontier[0].1.decode(&arena);
            let mut environment = explorer.scenario_environment("main").unwrap();
            assert!(explorer.structural(&state, &mut environment).unwrap());
            assert!(
                explorer
                    .eval_step_bool(
                        property(&compilation.source, "correct"),
                        &state,
                        &state,
                        &mut environment
                    )
                    .unwrap()
            );
        }
        assert!(!explorer.state_validation.lock().unwrap().types.is_empty());
        assert!(!explorer.action_relations.lock().unwrap().values.is_empty());
        explorer.next_value_collection.store(0, Ordering::Relaxed);
        // All temporary state/environment handles have been dropped above.
        unsafe {
            explorer.collect_value_garbage(&prepared.graph, &[]);
        }
        assert!(explorer.state_validation.lock().unwrap().types.is_empty());
        assert!(explorer.action_relations.lock().unwrap().values.is_empty());
    }
}
