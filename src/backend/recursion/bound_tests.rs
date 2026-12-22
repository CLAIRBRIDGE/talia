use crate::{check, parser};

fn bound(fixture: &str, name: &str) -> usize {
    let path = format!("tests/fixtures/contracts/{fixture}.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let checked = check::check(parser::parse(&path, &source).unwrap()).unwrap();
    let model = crate::backend::resolve::resolve(&checked).unwrap();
    let lists = crate::backend::list_bounds::analyze(&model, Some(1)).unwrap();
    let function = model
        .function_contracts
        .keys()
        .copied()
        .find(|function| model.symbol(*function).source_name == name)
        .unwrap();
    super::bounds(&model, &lists).unwrap()[&function]
}

#[test]
fn a_start_that_falls_as_a_scenario_value_grows_bounds_the_unroll() {
    for (fixture, function, expected) in [
        ("recursion_bound_falling_measure", "f", 10),
        ("recursion_bound_falling_argument", "f", 7),
        ("recursion_bound_falling_abs", "f", 7),
        ("recursion_bound_falling_structural", "count", 10),
        ("recursion_bound_falling_range", "count", 10),
    ] {
        assert_eq!(bound(fixture, function), expected, "{fixture}");
    }
}
