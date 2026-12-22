use super::*;
use crate::{check, parser};

fn model(path: &str, source: &str) -> Model {
    let checked = check::check(parser::parse(path, source).unwrap()).unwrap();
    crate::backend::resolve::resolve(&checked).unwrap()
}

fn analyze(model: &Model, steps: Option<usize>) -> Result<Bounds, BoundError> {
    let new = super::analyze(model, steps);
    let mut old = Analyzer::new(model);
    old.legacy_init_scan = true;
    let old = old.analyze(steps);
    assert_eq!(
        format!("{new:?}"),
        format!("{old:?}"),
        "bounds and diagnostics"
    );
    new
}

fn recursion_bound(model: &Model, bounds: &Bounds, name: &str) -> usize {
    let function = model
        .function_contracts
        .keys()
        .copied()
        .find(|function| model.symbol(*function).source_name == name)
        .unwrap();
    crate::backend::recursion::bounds(model, bounds).unwrap()[&function]
}

#[test]
fn six_item_literal_sets_capacity_and_structural_recursion_bound() {
    let model = model(
        "recursion_list_six.tal",
        include_str!("../../../tests/fixtures/contracts/recursion_list_six.tal"),
    );
    let bounds = analyze(&model, Some(1)).unwrap();
    assert_eq!(bounds.capacity, 6);
    assert_eq!(recursion_bound(&model, &bounds, "sum"), 6);
}

#[test]
fn six_steps_of_single_append_set_queue_capacity_and_recursion_bound() {
    let model = model(
        "recursion_growing_queue.tal",
        include_str!("../../../tests/fixtures/contracts/recursion_growing_queue.tal"),
    );
    let bounds = analyze(&model, Some(6)).unwrap();
    assert_eq!(bounds.capacity, 6);
    assert_eq!(recursion_bound(&model, &bounds, "sum"), 6);
}

#[test]
fn scenarios_comprehensions_sets_and_range_lengths_contribute_bounds() {
    let source = r#"param configured: List(Int)
param limit: 0..4
const flags = {True, False}
state values: List(Int)
init { values = configured }
step { next {} }
invariant lengths {
  list.length([n * 2 for n in configured]) <= 6 &&
  list.length(set.to_list(flags)) <= 2 &&
  list.bounded(flags, limit) == list.bounded(flags, limit)
}
scenario six { configured = [1, 2, 3, 4, 5, 6]
limit = 3 }
spec main { run six }
"#;
    let model = model("list-bound-rules.tal", source);
    let bounds = analyze(&model, Some(1)).unwrap();
    assert_eq!(bounds.capacity, 6);
}

#[test]
fn scenario_sets_maps_and_nested_lists_contribute_bounds() {
    let source = r#"param selected: Set(Int)
param indexed: Map(Int, Int)
param nested: Map(Int, List(Int))
state selected_list: List(Int)
init {
  selected_list = set.to_list(selected)
}
step { next {} }
scenario concrete {
  selected = {1, 2, 3, 4, 5, 6, 7}
  indexed = {1: 1, 2: 2, 3: 3, 4: 4, 5: 5}
  nested = {1: [1, 2, 3, 4, 5, 6, 7, 8]}
}
spec main { run concrete }
"#;
    let model = model("scenario-collection-bounds.tal", source);
    let symbol = |name: &str| {
        model
            .parameters
            .iter()
            .copied()
            .find(|symbol| model.symbol(*symbol).source_name == name)
            .unwrap()
    };
    assert_eq!(model.scenario_set_max[&symbol("selected")], 7);
    let bounds = analyze(&model, Some(1)).unwrap();
    assert_eq!(bounds.capacity, 8);
}

#[test]
fn scenario_integer_intervals_do_not_underestimate_length_arithmetic() {
    let source = r#"param n: -3..2
const flags = {True, False}
state ready: Bool
init { ready = True }
step { next {} }
invariant bounded { list.bounded(flags, n * n) == list.bounded(flags, n * n) }
scenario negative { n = -3 }
scenario positive { n = 2 }
spec main { run negative, positive }
"#;
    let model = model("scenario-integer-bounds.tal", source);
    let bounds = analyze(&model, Some(1)).unwrap();
    assert_eq!(bounds.capacity, 9);
}

#[test]
fn lists_nested_in_state_are_bounded_through_whole_and_entry_writes() {
    let source = r#"type Box { Box(values: List(Int)) }
state box: Box
state table: Map(Int, List(Int))
init {
  box = Box(values: [1, 2])
  table = {1: []}
}
step {
  next {
    box' = Box(values: box.values[0:1] + [3])
    table'[1] = table[1] + [1]
  }
}
invariant sized { list.length(box.values) <= 2 && list.length(table[1]) <= 3 }
spec main {}
"#;
    let model = model("nested-state-lists.tal", source);
    let bounds = analyze(&model, Some(3)).unwrap();
    assert_eq!(bounds.capacity, 3);
    let bounds = analyze(&model, Some(5)).unwrap();
    assert_eq!(bounds.capacity, 5);
}

#[test]
fn inductive_mode_rejects_an_arbitrary_state_list() {
    let model = model(
        "recursion_growing_queue.tal",
        include_str!("../../../tests/fixtures/contracts/recursion_growing_queue.tal"),
    );
    let error = analyze(&model, None).unwrap_err();
    assert_eq!(error.name, "state list 'queue'");
    assert_eq!(
        error.reason,
        "an inductive pre-state is arbitrary and has no model-level maximum length"
    );
}

#[test]
fn inductive_mode_rejects_a_list_nested_in_state() {
    let source = r#"type Box { Box(values: List(Int)) }
state box: Box
init { box = Box(values: []) }
step { next {} }
invariant empty { list.is_empty(box.values) }
spec main {}
"#;
    let model = model("nested-inductive-list.tal", source);
    let error = analyze(&model, None).unwrap_err();
    assert_eq!(error.name, "list nested in state 'box'");
    assert_eq!(
        error.reason,
        "an inductive pre-state is arbitrary and has no model-level maximum length"
    );
}

#[test]
fn unknown_initial_list_bound_names_the_list_and_cause() {
    let source = r#"state items: Set(Int)
state queue: List(Int)
init {
  items = {1}
  queue = []
}
step { next { queue' = set.to_list(items) } }
spec main {}
"#;
    let model = model("unknown-list-bound.tal", source);
    let error = analyze(&model, Some(1)).unwrap_err();
    assert_eq!(error.name, "state list 'queue'");
    assert_eq!((error.span.line, error.span.column), (7, 24));
    assert!(
        error
            .reason
            .contains("the set's element type Int has no finite size fixed by the model"),
        "{}",
        error.reason
    );
}

#[test]
fn initializer_list_bounds_size24_chain_matches_legacy_scan() {
    let mut source = String::new();
    for i in 0..24 {
        source.push_str(&format!("state l{i}: List(Int)\n"));
    }
    source.push_str("init {\n");
    for i in 0..24 {
        source.push_str(&format!("l{i} = [{i}]\n"));
    }
    source.push_str("}\nstep { next {} }\nspec main {}\n");
    let mut model = model("initializer-chain.tal", &source);
    let state_ids = (0..24)
        .map(|i| {
            *model
                .states
                .iter()
                .find(|s| model.symbol(**s).source_name == format!("l{i}"))
                .unwrap()
        })
        .collect::<Vec<_>>();
    for action in &mut model.actions {
        if let ActionKind::Updates(updates) = &mut action.kind {
            for write in &mut updates.writes {
                let Write::Set {
                    state,
                    value,
                    origin,
                } = write
                else {
                    continue;
                };
                let Some(i) = state_ids.iter().position(|id| id == state) else {
                    continue;
                };
                if i == 0 {
                    continue;
                }
                let mut previous = model.expressions[value.0].clone();
                previous.kind = ExprKind::Name(state_ids[i - 1]);
                previous.origin = origin.clone();
                previous.effect = super::super::core::Effect::at(super::super::core::Level::State);
                let previous_id = ExprId(model.expressions.len());
                model.expressions.push(previous);
                let mut concat = model.expressions[value.0].clone();
                concat.kind = ExprKind::Builtin(Builtin::ListConcat, vec![previous_id, *value]);
                *value = ExprId(model.expressions.len());
                model.expressions.push(concat);
            }
        }
    }
    for steps in [None, Some(0), Some(1), Some(3)] {
        let bounds = analyze(&model, steps);
        if steps.is_some() {
            let bounds = bounds.unwrap();
            for (i, state) in state_ids.iter().enumerate() {
                assert_eq!(bounds.states[state], i + 1);
            }
        }
    }
}

#[test]
fn initializer_list_bounds_freeze_before_later_dependent_writes() {
    let mut model = model(
        "frozen-initializer.tal",
        "state a: List(Int)\nstate b: List(Int)\nstate c: List(Int)\ninit { a = []\nb = [1, 2, 3]\nc = [] }\nstep { next {} }\nspec main {}\n",
    );
    let state = |name: &str| {
        *model
            .states
            .iter()
            .find(|id| model.symbol(**id).source_name == name)
            .unwrap()
    };
    let (a, b, c) = (state("a"), state("b"), state("c"));
    let origin = model.symbol(c).origin.clone();
    let dependency = ExprId(model.expressions.len());
    model.expressions.push(super::super::core::Expression {
        kind: ExprKind::Name(b),
        ty: ValueType::List(std::sync::Arc::new(ValueType::Int)),
        effect: super::super::core::Effect::at(super::super::core::Level::State),
        origin: origin.clone(),
    });
    for action in &mut model.actions {
        if let ActionKind::Updates(updates) = &mut action.kind
            && updates.phase == super::super::core::Phase::Initial
        {
            for write in &mut updates.writes {
                if let Write::Set { state, value, .. } = write
                    && *state == c
                {
                    *value = dependency;
                }
            }
            updates.writes.push(Write::Set {
                state: a,
                value: dependency,
                origin: origin.clone(),
            });
        }
    }
    let bounds = analyze(&model, Some(0)).unwrap();
    assert_eq!(
        bounds.states[&a], 0,
        "a freezes before the later write can resolve"
    );
    assert_eq!(bounds.states[&c], 3, "c resolves in the next pass");
    model.expressions[dependency.0].kind = ExprKind::Operator(b);
    assert!(
        analyze(&model, Some(0)).is_err(),
        "unresolved diagnostics also agree"
    );
}
