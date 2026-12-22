use super::*;
use crate::backend::diamond_fixture as fixture;

#[test]
fn dag_diamond_recursion_evaluation_is_linear_and_substitution_scoped() {
    let mut model = fixture::model();
    let integer = fixture::diamond(&mut model, 24, false);
    let set = fixture::diamond(&mut model, 24, true);
    let size = fixture::push(
        &mut model,
        ExprKind::Builtin(Builtin::SetSize, vec![set]),
        ValueType::Int,
    );
    let state = model.states[0];
    let name = fixture::push(&mut model, ExprKind::Name(state), ValueType::Int);
    let one = fixture::push(
        &mut model,
        ExprKind::Literal(Literal::Int("1".into())),
        ValueType::Int,
    );
    let two = fixture::push(
        &mut model,
        ExprKind::Literal(Literal::Int("2".into())),
        ValueType::Int,
    );
    let mut evaluator = Evaluator::new(&model);
    let started = crate::clock::Instant::now();
    assert_eq!(evaluator.eval_int(integer, &BTreeMap::new()), Some((0, 0)));
    assert_eq!(evaluator.integers.len(), 24 * 3 + 1);
    assert_eq!(evaluator.eval_int(size, &BTreeMap::new()), Some((0, 0)));
    assert_eq!(evaluator.sets.len(), 24 * 3 + 1);
    for (replacement, expected) in [(one, 1), (two, 2), (one, 1)] {
        assert_eq!(
            evaluator.eval_int(name, &BTreeMap::from([(state, replacement)])),
            Some((expected, expected))
        );
    }
    assert_eq!(evaluator.eval_int(name, &BTreeMap::new()), None);
    assert!(evaluator.integers.contains_key(&(name, BTreeMap::new())));
    assert!(started.elapsed().as_secs_f64() < 5.0);
}
