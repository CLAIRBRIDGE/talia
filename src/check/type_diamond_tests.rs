use super::*;

#[test]
fn dag_diamond_unification_visits_each_pair_once() {
    let mut types = Types::default();
    let mut left = types.add(Type::Int);
    let mut right = types.add(Type::Int);
    for _ in 0..32 {
        left = types.add(Type::Tuple(vec![left, left]));
        right = types.add(Type::Tuple(vec![right, right]));
    }
    let started = crate::clock::Instant::now();
    let mut completed = BTreeSet::new();
    types.unify_pair(left, right, &mut completed).unwrap();
    assert_eq!(completed.len(), 33);
    assert!(started.elapsed().as_secs_f64() < 5.0);
}

#[test]
fn dag_diamond_unification_keeps_variable_constraints_and_error_locations() {
    let span = crate::parser::parse_expression("unification.tal", "0")
        .unwrap()
        .span
        .clone();
    let mut types = Types::default();
    let variable = types.fresh();
    let int = types.add(Type::Int);
    let boolean = types.add(Type::Bool);
    let left = types.add(Type::Tuple(vec![variable, variable]));
    let right = types.add(Type::Tuple(vec![int, boolean]));
    let error = types.unify(left, right, &span).unwrap_err();
    assert_eq!(error.message, "incompatible types: Int and Bool");
    assert_eq!(error.span, span);
    assert_eq!(types.get(variable), &Type::Int);
    let other = types.add(Type::Tuple(vec![int, int]));
    types.unify(left, other, &span).unwrap();
    assert!(types.unify(other, right, &span).is_err());
}
