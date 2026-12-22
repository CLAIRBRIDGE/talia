use super::*;
use crate::backend::diamond_fixture as fixture;
use std::sync::Arc;

#[test]
fn dag_diamond_integer_and_set_bounds_are_linear_and_environment_scoped() {
    let mut model = fixture::model();
    let integer = fixture::diamond(&mut model, 24, false);
    let set = fixture::diamond(&mut model, 24, true);
    let state = model.states[0];
    let name = fixture::push(&mut model, ExprKind::Name(state), ValueType::Int);
    let unknown = fixture::push(&mut model, ExprKind::Operator(state), ValueType::Int);
    let mut analyzer = Analyzer::new(&model);
    let started = crate::clock::Instant::now();
    let env = Env::default();
    let states = BTreeMap::new();
    assert_eq!(analyzer.integer_upper(integer, &env, &states), Some(0));
    assert_eq!(analyzer.integer_lower(integer, &env, &states), Some(0));
    assert_eq!(analyzer.integer_cache.len(), 24 * 3 + 1);
    assert_eq!(analyzer.set_size(set, &env, &states), Ok(0));
    assert_eq!(analyzer.set_cache.len(), 24 * 3 + 1);
    for (low, high) in [(1, 5), (-3, 8), (1, 5)] {
        let mut env = Env::default();
        env.integers.insert(state, (low, high));
        assert_eq!(analyzer.integer_lower(name, &env, &states), Some(low));
        assert_eq!(analyzer.integer_upper(name, &env, &states), Some(high));
    }
    assert_eq!(analyzer.integer_upper(unknown, &env, &states), None);
    assert!(
        analyzer
            .integer_cache
            .contains_key(&analyzer.analysis_key(unknown, &env, &states))
    );
    assert!(started.elapsed().as_secs_f64() < 5.0);
}

#[test]
fn dag_diamond_interval_pairs_preserve_arithmetic_and_partial_bounds() {
    let mut model = fixture::model();
    let state = model.states[0];
    let left = fixture::push(&mut model, ExprKind::Name(state), ValueType::Int);
    let right = fixture::push(
        &mut model,
        ExprKind::Literal(Literal::Int("2".into())),
        ValueType::Int,
    );
    let cases = [
        (Binary::Add, (-1, 10)),
        (Binary::Sub, (-5, 6)),
        (Binary::Mul, (-6, 16)),
        (Binary::Div, (-2, 4)),
        (Binary::Mod, (0, 1)),
        (Binary::Pow, (0, 64)),
    ]
    .map(|(op, expected)| {
        (
            fixture::push(
                &mut model,
                ExprKind::Binary(op, left, right),
                ValueType::Int,
            ),
            expected,
        )
    });
    let list = fixture::push(
        &mut model,
        ExprKind::Name(state),
        ValueType::List(Arc::new(ValueType::Int)),
    );
    let length = fixture::push(
        &mut model,
        ExprKind::Builtin(Builtin::ListLength, vec![list]),
        ValueType::Int,
    );
    let mut analyzer = Analyzer::new(&model);
    let mut env = Env::default();
    env.integers.insert(state, (-3, 8));
    for (id, (low, high)) in cases {
        assert_eq!(
            analyzer.integer_lower(id, &env, &BTreeMap::new()),
            Some(low)
        );
        assert_eq!(
            analyzer.integer_upper(id, &env, &BTreeMap::new()),
            Some(high)
        );
    }
    for bound in [3, 9, 3] {
        let states = BTreeMap::from([(state, bound)]);
        assert_eq!(
            analyzer.integer_upper(length, &env, &states),
            Some(bound as i128)
        );
        assert_eq!(analyzer.integer_lower(length, &env, &states), Some(0));
    }
    assert_eq!(
        analyzer.integer_lower(length, &Env::default(), &BTreeMap::new()),
        Some(0)
    );
    assert_eq!(
        analyzer.integer_upper(length, &Env::default(), &BTreeMap::new()),
        None
    );
}
