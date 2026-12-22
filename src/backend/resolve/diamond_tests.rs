use super::*;

#[test]
fn dag_diamond_derived_expansion_is_linear_and_preserves_prime_locations() {
    let mut source = String::from("state x: Int\nderived d_0 = x\n");
    for level in 1..=24 {
        source.push_str(&format!(
            "derived d_{level} = d_{} + d_{}\n",
            level - 1,
            level - 1
        ));
    }
    source.push_str("init { x = 0 }\nstep { next {} }\n");
    source
        .push_str("invariant after_one { d_24' == d_24 }\ninvariant after_two { d_24' == d_24 }\n");
    let checked =
        crate::check::check(crate::parser::parse("derived_diamond.tal", &source).unwrap()).unwrap();
    let started = crate::clock::Instant::now();
    let model = resolve(&checked).unwrap();
    assert!(
        model.expressions.len() < 24 * 20,
        "{} expressions",
        model.expressions.len()
    );
    assert_eq!(
        model
            .expressions
            .iter()
            .filter(|e| matches!(e.kind, ExprKind::After(_)))
            .count(),
        2
    );

    let mut derived = DerivedCache::new(&checked);
    for definition in &model.definitions {
        if let DefinitionKind::Value(body) = definition.kind {
            derived.bodies.insert(definition.symbol, body);
        }
    }
    let globals: Scope = model
        .symbols
        .iter()
        .enumerate()
        .map(|(i, symbol)| (symbol.source_name.clone(), SymbolId(i)))
        .collect();
    let top = globals["d_24"];
    let mut resolver = Resolver {
        checked: &checked,
        output: model,
        globals,
        marks: vec![2; checked.declarations.len()],
        fragments: vec![None; checked.declarations.len()],
        derived,
        current_declaration: None,
        value_types: Default::default(),
        guard_templates: BTreeMap::new(),
        guard_instances: BTreeMap::new(),
        deferred_guards: BTreeMap::new(),
        guard_template_requests: BTreeSet::new(),
    };
    let mut origins = BTreeSet::new();
    for file in ["first-use.tal", "second-use.tal"] {
        let origin = crate::parser::parse_expression(file, "d_24'")
            .unwrap()
            .span
            .clone();
        origins.insert(origin.clone());
        let value = resolver
            .primed_derived(top, &origin, &mut BTreeSet::new())
            .unwrap();
        let count = resolver.output.expressions.len();
        assert_eq!(
            resolver
                .primed_derived(top, &origin, &mut BTreeSet::new())
                .unwrap(),
            value
        );
        assert_eq!(resolver.output.expressions.len(), count);
    }
    assert_eq!(resolver.derived.expanded.len(), 25);
    assert_eq!(resolver.derived.primed.len(), 2);
    assert!(resolver.output.expressions.len() < 24 * 25);
    let primes: BTreeSet<_> = resolver
        .output
        .expressions
        .iter()
        .filter_map(|e| matches!(e.kind, ExprKind::Prime(_)).then_some(e.origin.clone()))
        .collect();
    assert_eq!(primes, origins);
    assert!(started.elapsed().as_secs_f64() < 5.0);
}
