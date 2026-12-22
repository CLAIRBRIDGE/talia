use super::*;

fn checker() -> Checker<'static> {
    let model = crate::check::check(
        crate::parser::parse(
            "complete.tal",
            "state x: Int\ninit { x = 0 }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap();
    Checker {
        declarations: &[],
        model,
        indices: BTreeMap::new(),
        cases: vec![],
        prime_context: PrimeContext::Forbidden,
        deferred: vec![],
        ordered_types: vec![],
        checking_function: None,
        checking_action: None,
        enabled_allowed: false,
        synthetic_eval: false,
        let_values: ScopeMap::new(),
        record_schemas: BTreeMap::new(),
        narrowed_options: FactSet::default(),
        parameterized_constructor_uses: vec![],
        unreachable_uses: vec![],
        map_literals: BTreeMap::new(),
        step_names: BTreeSet::new(),
    }
}

#[test]
fn dag_diamond_completeness_visits_types_and_records_once() {
    let mut checker = checker();
    let mut root = checker.model.types.add(Type::Int);
    for level in 0..32 {
        let name = format!("Record{level}");
        let fields = vec![("left".into(), root), ("right".into(), root)];
        checker.model.records.insert(
            name.clone(),
            Record {
                constructor: name.clone(),
                fields: fields.clone(),
                constructors: BTreeMap::from([(name.clone(), fields)]),
                constructor_annotations: BTreeMap::new(),
            },
        );
        let left = checker.model.types.add(Type::Record(name.clone()));
        let right = checker.model.types.add(Type::Record(name));
        root = checker.model.types.add(Type::Tuple(vec![left, right]));
    }
    let mut completed = BTreeMap::new();
    let mut records = BTreeMap::new();
    let started = crate::clock::Instant::now();
    assert!(checker.complete_type_memo(root, &mut BTreeSet::new(), &mut completed, &mut records));
    assert_eq!(records.len(), 32);
    assert!(completed.len() <= 32 * 3 + 1);
    assert!(started.elapsed().as_secs_f64() < 5.0);
    let variable = checker.model.types.fresh();
    checker
        .model
        .records
        .get_mut("Record0")
        .unwrap()
        .constructors
        .get_mut("Record0")
        .unwrap()[0]
        .1 = variable;
    assert!(!checker.complete_type(root, &mut BTreeSet::new()));
    checker
        .model
        .records
        .get_mut("Record0")
        .unwrap()
        .constructors
        .get_mut("Record0")
        .unwrap()[0]
        .1 = root;
    assert!(!checker.complete_type(root, &mut BTreeSet::new()));
}
