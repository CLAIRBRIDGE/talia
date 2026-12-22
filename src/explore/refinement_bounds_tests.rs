use super::*;
use crate::{backend, check, parser};

#[test]
fn map_range_endpoints_once_for_10000_cells() {
    let source = r#"
param limit: Int
fn bound(n: Int) -> Int { n + 0 }
state cells: Map(Int, 0..bound(limit))
init { cells = {0: 0} }
step { next {} }
scenario large { limit = 10000 }
scenario small { limit = 2 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("bounds.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let symbol = model.states[0];
    let info = model.symbol(symbol);
    let refinement = &model.refinements[&symbol];
    let values = Value::Map(ValueMap::new(
        &arena,
        (0..10000).map(|i| (Value::Int(i), Value::Int(i))),
    ));
    let mut environment = explorer.scenario_environment("large").unwrap();
    let start = crate::clock::Instant::now();
    let before = RANGE_EVALUATIONS.with(|count| count.get());
    explorer
        .check_refinement(
            info.ty.as_ref().unwrap(),
            refinement,
            &values,
            None,
            &mut environment,
            &info.origin,
            "cells",
        )
        .unwrap();
    assert_eq!(RANGE_EVALUATIONS.with(|count| count.get()) - before, 2);
    let elapsed = start.elapsed();
    eprintln!("10000 cells: 2 endpoint evaluations, {elapsed:?}");
    assert!(elapsed < Duration::from_secs(5));

    let mut environment = explorer.scenario_environment("small").unwrap();
    let before = RANGE_EVALUATIONS.with(|count| count.get());
    let error = explorer
        .check_refinement(
            info.ty.as_ref().unwrap(),
            refinement,
            &values,
            None,
            &mut environment,
            &info.origin,
            "cells",
        )
        .unwrap_err();
    assert_eq!(RANGE_EVALUATIONS.with(|count| count.get()) - before, 2);
    assert_eq!(error.message, "cells is outside its declared range");
    assert_eq!(error.source, info.origin);
}

#[test]
fn empty_ranges_stay_lazy_and_endpoint_errors_keep_their_location() {
    let source = r#"
param denominator: Int
state cells: Map(Int, 0..(10 // denominator))
init { cells = {0: 0} }
step { next {} }
scenario bad { denominator = 0 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("lazy-bounds.tal", source).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let symbol = model.states[0];
    let info = model.symbol(symbol);
    let refinement = &model.refinements[&symbol];
    let mut environment = explorer.scenario_environment("bad").unwrap();
    let before = RANGE_EVALUATIONS.with(|count| count.get());
    explorer
        .check_refinement(
            info.ty.as_ref().unwrap(),
            refinement,
            &Value::Map(ValueMap::new(&arena, [])),
            None,
            &mut environment,
            &info.origin,
            "cells",
        )
        .unwrap();
    assert_eq!(RANGE_EVALUATIONS.with(|count| count.get()), before);
    let core::Refinement::Map(_, element) = refinement else {
        panic!()
    };
    let core::Refinement::Range { high, .. } = element.as_ref() else {
        panic!()
    };
    let expected = explorer.eval(*high, None, &mut environment).unwrap_err();
    let values = Value::Map(ValueMap::new(&arena, [(Value::Int(0), Value::Int(0))]));
    let actual = explorer
        .check_refinement(
            info.ty.as_ref().unwrap(),
            refinement,
            &values,
            None,
            &mut environment,
            &info.origin,
            "cells",
        )
        .unwrap_err();
    assert_eq!(actual.message, expected.message);
    assert_eq!(actual.source, expected.source);
}

#[test]
fn validation_tables_are_replaced_at_their_bound() {
    let mut validation = StateValidation::default();
    for n in 0..100 {
        validation.types.insert((SymbolId(0), Value::Int(n)), true);
    }
    let full = validation.types.capacity();
    assert!(full >= 100);
    validation.limit(101);
    assert_eq!(validation.types.len(), 100);
    validation.limit(100);
    assert_eq!(validation.types.len(), 0);
    assert_eq!(validation.types.capacity(), 0);
    assert_eq!(validation.ranges.capacity(), 0);
}

#[test]
fn fixed_domains_are_replaced_at_their_bound() {
    let arena = ValueArena::default();
    let set = ValueSet::new(&arena, [Value::Int(1)]);
    let parameters = || constants::Parameters::Inline(0, [None; 4]);
    let mut validation = StateValidation::default();
    for n in 0..8 {
        validation.remember_domain(8, (ExprId(n), parameters()), set);
    }
    assert_eq!(validation.domains.len(), 8);
    let full = validation.domains.capacity();
    validation.remember_domain(8, (ExprId(8), parameters()), set);
    assert_eq!(validation.domains.len(), 1);
    assert!(validation.domains.capacity() < full);
    assert!(validation.domains.contains_key(&(ExprId(8), parameters())));
}
