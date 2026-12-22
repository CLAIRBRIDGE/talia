use super::*;

fn model() -> Checked {
    crate::check::check(
        crate::parser::parse(
            "base.tal",
            "state flag: Bool\ninit { flag = False }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap()
}

#[test]
fn dag_constant_comprehensions_stream_rejected_products() {
    let model = model();
    let evaluator = ConstantEvaluator::new(&model);
    let binders = (0..20)
        .map(|i| format!("b_{i} in {{0, 1}}"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("{{{binders} | False}}");
    let expression = crate::parser::parse_expression("product.tal", &source).unwrap();
    let value = constant_value(
        &expression,
        &evaluator,
        &ConstantEnv::new(),
        &mut BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(value, ConstantValue::Set(BTreeSet::new()));
}

#[test]
fn dag_constant_cache_respects_shadowing_and_active_calls() {
    let mut model = model();
    model.declarations.extend(crate::parser::parse("constants.tal", "const base = 1\nconst value = base + base\nfn recurse() -> Int { value }\nconst indirect = recurse()\n").unwrap());
    let evaluator = ConstantEvaluator::new(&model);
    let expression = crate::parser::parse_expression("use.tal", "value").unwrap();
    let mut environment = ConstantEnv::new();
    assert_eq!(
        constant_value(&expression, &evaluator, &environment, &mut BTreeSet::new()).unwrap(),
        ConstantValue::Int(2)
    );
    environment.insert("base".into(), Some(ConstantValue::Int(7)));
    assert_eq!(
        constant_value(&expression, &evaluator, &environment, &mut BTreeSet::new()).unwrap(),
        ConstantValue::Int(14)
    );
    environment.clear();
    let expression = crate::parser::parse_expression("use.tal", "indirect").unwrap();
    assert_eq!(
        constant_value(&expression, &evaluator, &environment, &mut BTreeSet::new()).unwrap(),
        ConstantValue::Int(2)
    );
    assert!(matches!(
        constant_value(
            &expression,
            &evaluator,
            &environment,
            &mut BTreeSet::from(["recurse".into()])
        ),
        Err(ConstantError::Unknown)
    ));
}

#[test]
fn dag_comprehension_domain_errors_still_precede_predicate_errors() {
    let model = model();
    let evaluator = ConstantEvaluator::new(&model);
    let expression = crate::parser::parse_expression(
        "order.tal",
        "{x in {0, 1}, y in (if x == 0 { {0} } else { {flag} }) | missing()}",
    )
    .unwrap();
    assert!(
        matches!(constant_value(&expression, &evaluator, &ConstantEnv::new(), &mut BTreeSet::new()), Err(ConstantError::State(name)) if name == "flag")
    );
}

#[test]
fn failed_constant_arguments_do_not_leave_a_function_active() {
    let mut model = model();
    model.declarations.extend(
        crate::parser::parse("identity.tal", "fn identity(n: Int) -> Int { n }\n").unwrap(),
    );
    let evaluator = ConstantEvaluator::new(&model);
    let mut active = BTreeSet::new();
    let expression = crate::parser::parse_expression("failed.tal", "identity(flag)").unwrap();
    assert!(constant_value(&expression, &evaluator, &ConstantEnv::new(), &mut active).is_err());
    assert!(active.is_empty(), "{active:?}");
    let expression =
        crate::parser::parse_expression("nested.tal", "identity(identity(2))").unwrap();
    assert_eq!(
        constant_value(&expression, &evaluator, &ConstantEnv::new(), &mut active).unwrap(),
        ConstantValue::Int(2)
    );
    assert!(active.is_empty());
}
