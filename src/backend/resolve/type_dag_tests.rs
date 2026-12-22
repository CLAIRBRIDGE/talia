use super::*;
use crate::backend::diamond_fixture as fixture;
use std::sync::Arc;

#[test]
fn size_24_type_diamond_lowers_and_walks_once_per_node() {
    let started = crate::clock::Instant::now();
    let mut checked = crate::check::check(
        crate::parser::parse(
            "type-diamond.tal",
            "state x: Int\nderived n = 0\ninit { x = 0 }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap();
    let leaf = checked.types.add(Type::Bool);
    let mut ty = leaf;
    for _ in 0..24 {
        ty = checked.types.add(Type::Tuple(vec![ty, ty]));
    }
    let alias = checked.types.add(Type::Link(ty));
    let span = checked.declarations[0].span.clone();
    let resolver = Resolver {
        checked: &checked,
        output: fixture::model(),
        globals: Scope::new(),
        marks: vec![],
        fragments: vec![],
        derived: derived::DerivedCache::new(&checked),
        current_declaration: None,
        value_types: Default::default(),
        guard_templates: Default::default(),
        guard_instances: Default::default(),
        deferred_guards: Default::default(),
        guard_template_requests: Default::default(),
    };
    let lowered = resolver.value_type(ty, &span).unwrap();
    for _ in 0..100 {
        let other = resolver.value_type(alias, &span).unwrap();
        let (ValueType::Tuple(a), ValueType::Tuple(b)) = (&lowered, &other) else {
            panic!()
        };
        assert!(Arc::ptr_eq(a, b));
        assert_eq!(lowered, other);
    }
    assert_eq!(resolver.value_types.borrow().len(), 25);
    let mut visits = 0;
    assert!(lowered.fold(|node, children: &[bool]| {
        visits += 1;
        !matches!(node, ValueType::Variable(_)) && children.iter().all(|v| *v)
    }));
    assert!(visits <= 49, "{visits} visits");
    assert!(lowered.complete());
    let mut variables = Vec::new();
    collect_type_variables(&lowered, &mut variables);
    assert!(variables.is_empty());
    assert!(!crate::backend::list_bounds::type_contains_list(
        &resolver.output,
        &lowered,
        &mut BTreeSet::new(),
    ));
    let mut other = ValueType::Bool;
    for _ in 0..24 {
        other = ValueType::tuple(vec![other.clone(), other]);
    }
    assert_eq!(lowered, other);
    use std::hash::{Hash, Hasher};
    let digest = |value: &ValueType| {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    };
    assert_eq!(digest(&lowered), digest(&other));
    assert_eq!(BTreeSet::from([lowered, other]).len(), 1);
    assert!(started.elapsed().as_secs_f64() < 0.5);
}

#[test]
fn shared_type_order_text_and_error_spans_are_structural() {
    let a = ValueType::tuple(vec![ValueType::Int, ValueType::Bool]);
    let b = ValueType::tuple(vec![ValueType::Int, ValueType::Bool, ValueType::Int]);
    let c = ValueType::tuple(vec![ValueType::Bool]);
    assert!(a < b && b < c);
    let function = ValueType::function(vec![a.clone()], Arc::new(ValueType::Bool));
    assert_eq!(
        format!("{function:?}"),
        "Function([Tuple([Int, Bool])], Bool)"
    );
    let model = fixture::model();
    assert_eq!(model.show_type(&function), "fn((Int, Bool)) -> Bool");
    let mut checked = crate::check::check(
        crate::parser::parse(
            "type-errors.tal",
            "state x: Int\nderived n = 0\ninit { x = 0 }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap();
    let invalid = checked
        .types
        .add(Type::Parameterized("Unlowered".into(), vec![]));
    let resolver = Resolver {
        checked: &checked,
        output: model,
        globals: Scope::new(),
        marks: vec![],
        fragments: vec![],
        derived: derived::DerivedCache::new(&checked),
        current_declaration: None,
        value_types: Default::default(),
        guard_templates: Default::default(),
        guard_instances: Default::default(),
        deferred_guards: Default::default(),
        guard_template_requests: Default::default(),
    };
    for file in ["first.tal", "second.tal"] {
        let span = crate::parser::parse_expression(file, "0")
            .unwrap()
            .span
            .clone();
        let error = resolver.value_type(invalid, &span).unwrap_err();
        assert_eq!(error.span, span);
        assert_eq!(
            error.message,
            "internal error: parameterized type Unlowered was not monomorphized"
        );
    }
    assert!(resolver.value_types.borrow().is_empty());
}

#[test]
fn shared_type_debug_preserves_pretty_layout() {
    #[allow(dead_code)]
    #[derive(Debug)]
    enum Tree {
        Int,
        Bool,
        Tuple(Vec<Tree>),
        Function(Vec<Tree>, Box<Tree>),
    }
    let reference = Tree::Function(
        vec![Tree::Tuple(vec![Tree::Int, Tree::Bool])],
        Box::new(Tree::Bool),
    );
    let shared = ValueType::function(
        vec![ValueType::tuple(vec![ValueType::Int, ValueType::Bool])],
        Arc::new(ValueType::Bool),
    );
    assert_eq!(format!("{shared:?}"), format!("{reference:?}"));
    assert_eq!(format!("{shared:#?}"), format!("{reference:#?}"));
}
