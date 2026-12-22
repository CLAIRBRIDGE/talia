pub(super) use super::super::probe_tests::expression;
use super::tests::compile;
use super::*;
use std::sync::Arc;

pub(super) fn solver() -> SmtSolver {
    SmtSolver::start(
        &Backend::configured().unwrap(),
        30_000,
        DEFAULT_MEMORY_LIMIT_MB,
        false,
    )
    .unwrap()
}

pub(super) fn prove(solver: &mut SmtSolver, predicate: &str) {
    solver.push().unwrap();
    solver.assert(&format!("(not {predicate})")).unwrap();
    assert_eq!(solver.check_sat().unwrap(), Sat::Unsat);
    solver.pop().unwrap();
}

#[test]
fn collection_sharing_regression() {
    let items = (0..40)
        .map(|index| DomainItem {
            value: Term {
                text: index.to_string(),
                ty: ValueType::Int,
            },
            condition: "include".into(),
        })
        .collect::<Vec<_>>();
    let set = set_term(&ValueType::Set(Arc::new(ValueType::Int)), &items).unwrap();
    let mut smt = solver();
    smt.declare_const("include", "Bool").unwrap();
    prove(&mut smt, &format!("(= (select {set} 39) include)"));
    prove(&mut smt, &format!("(not (select {set} 40))"));
    assert!(set.len() < 20_000);

    let (checked, compilation) = compile(
        "state m: Map(Int, Int)\ninit { m = {:} }\nstep { next {} }\ninvariant safe { m == m }\nspec main {}\n",
    );
    let bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1)).unwrap();
    let mut encoder = Encoder::new(&compilation.source, &checked, "", &bounds).unwrap();
    encoder.declare_prelude(&mut smt).unwrap();
    let ty = ValueType::Map(Arc::new(ValueType::Int), Arc::new(ValueType::Int));
    let mut map = Term {
        text: default_value(&ty, &compilation.source).unwrap(),
        ty,
    };
    for index in 0..40 {
        map = symbolic_update_map(
            map,
            &[Term {
                text: index.to_string(),
                ty: ValueType::Int,
            }],
            Term {
                text: (index + 1).to_string(),
                ty: ValueType::Int,
            },
            false,
        );
    }
    prove(
        &mut smt,
        &format!(
            "(= ({} {}) 40)",
            map_size_selector(&ValueType::Int, &ValueType::Int),
            map.text
        ),
    );
    prove(
        &mut smt,
        &format!(
            "(= (select ({} {}) 39) 40)",
            map_values_selector(&ValueType::Int, &ValueType::Int),
            map.text
        ),
    );
    assert!(map.text.len() < 40_000);

    let (checked, compilation) = compile(
        "state flags[0..39]: Bool\ninit { flags |-> False }\nstep { next {} }\ninvariant safe { !flags[39] }\nspec main {}\n",
    );
    let bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1)).unwrap();
    let mut encoder = Encoder::new(&compilation.source, &checked, "", &bounds).unwrap();
    let mut smt = solver();
    encoder.declare_prelude(&mut smt).unwrap();
    encoder.encode_base(&mut smt).unwrap();
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "safe")
        .unwrap();
    let predicate = encoder.property_term(job, 0).unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(&mut smt, &predicate);
}

#[test]
fn constant_and_expression_dag_regression() {
    let (checked, mut compilation) = compile(
        "state n: Int\ninit { n = 1 }\nstep { next {} }\ninvariant safe { n > 0 }\nspec main {}\n",
    );
    let model = &mut compilation.source;
    let state = model.states[0];
    let mut constant = expression(
        model,
        ExprKind::Literal(Literal::Bool(true)),
        ValueType::Bool,
    );
    let state_read = expression(model, ExprKind::Name(state), ValueType::Int);
    let mut dynamic = state_read;
    let zero = expression(
        model,
        ExprKind::Literal(Literal::Int("0".into())),
        ValueType::Int,
    );
    let mut boolean = expression(
        model,
        ExprKind::Binary(Binary::Greater, state_read, zero),
        ValueType::Bool,
    );
    for _ in 0..40 {
        constant = expression(
            model,
            ExprKind::Binary(Binary::Equivalent, constant, constant),
            ValueType::Bool,
        );
        dynamic = expression(
            model,
            ExprKind::Binary(Binary::Add, dynamic, dynamic),
            ValueType::Int,
        );
        boolean = expression(
            model,
            ExprKind::Binary(Binary::And, boolean, boolean),
            ValueType::Bool,
        );
    }
    let bounds = crate::backend::list_bounds::Bounds {
        states: BTreeMap::new(),
        capacity: 40,
        expressions: BTreeMap::new(),
    };
    let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
    assert_eq!(
        encoder.constant(constant, &mut HashMap::new()).unwrap(),
        Constant::Bool(true)
    );
    assert!(encoder.constant(dynamic, &mut HashMap::new()).is_err());
    let mut environment = encoder.base_environment();
    let term = encoder.expr(dynamic, 0, &mut environment, "true").unwrap();
    let mut smt = solver();
    smt.declare_const(&state_name(state, 0), "Int").unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(
        &mut smt,
        &format!(
            "(= {} (* {} 1099511627776))",
            term.text,
            state_name(state, 0)
        ),
    );
    assert!(term.text.len() < 20_000);
    assert_eq!(encoder.observations.len(), 41);
    let boolean = encoder.expr(boolean, 0, &mut environment, "true").unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(
        &mut smt,
        &format!("(= {} (> {} 0))", boolean.text, state_name(state, 0)),
    );
    for value in [2, 3] {
        let mut locals = HashMap::from([(state, Constant::Int(value.to_string()))]);
        assert_eq!(
            encoder.constant(state_read, &mut locals).unwrap(),
            Constant::Int(value.to_string())
        );
    }
    let next = encoder.expr(dynamic, 1, &mut environment, "false").unwrap();
    smt.declare_const(&state_name(state, 1), "Int").unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(
        &mut smt,
        &format!(
            "(= {} (* {} 1099511627776))",
            next.text,
            state_name(state, 1)
        ),
    );
}

#[test]
fn bounded_candidates_regression() {
    let (checked, compilation) = compile(
        "state ready: Bool\ninit { ready = True }\nstep { next {} }\ninvariant safe { list.bounded({False, True}, 1) == list.bounded({False, True}, 1) }\nspec main {}\n",
    );
    let model = &compilation.source;
    let id = model
        .expressions
        .iter()
        .position(|node| matches!(node.kind, ExprKind::Builtin(Builtin::ListBounded, _)))
        .map(ExprId)
        .unwrap();
    let bounds = crate::backend::list_bounds::Bounds {
        states: BTreeMap::new(),
        capacity: 40,
        expressions: BTreeMap::new(),
    };
    let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
    let mut environment = encoder.base_environment();
    let domain = encoder.domain(id, 0, &mut environment, "true").unwrap();
    assert_eq!(domain.len(), 3);
    let mut smt = solver();
    encoder.declare_prelude(&mut smt).unwrap();
    let value = encoder.expr(id, 0, &mut environment, "true").unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    for item in domain {
        prove(
            &mut smt,
            &format!("(select {} {})", value.text, item.value.text),
        );
    }
}

#[test]
fn permutation_candidates_regression() {
    let values = (0..14).map(|n| n.to_string()).collect::<Vec<_>>();
    let source = format!(
        "state ready: Bool\ninit {{ ready = True }}\nstep {{ next {{}} }}\ninvariant safe {{ set.contains(list.permutations({{{}}}), [{}]) }}\nspec main {{}}\n",
        values.join(", "),
        values.join(", ")
    );
    let (checked, compilation) = compile(&source);
    let model = &compilation.source;
    let id = model
        .expressions
        .iter()
        .position(|node| matches!(node.kind, ExprKind::Builtin(Builtin::SetContains, _)))
        .map(ExprId)
        .unwrap();
    let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
    let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
    let mut environment = encoder.base_environment();
    let membership = encoder.expr(id, 0, &mut environment, "true").unwrap();
    let mut smt = solver();
    encoder.declare_prelude(&mut smt).unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(&mut smt, &membership.text);
    let ExprKind::Builtin(_, arguments) = &model.expression(id).kind else {
        unreachable!()
    };
    let ExprKind::Builtin(_, inputs) = &model.expression(arguments[0]).kind else {
        unreachable!()
    };
    let repeated = Term {
        text: list_term_from_text(&ValueType::Int, &vec!["0".into(); 14], "0"),
        ty: ValueType::List(Arc::new(ValueType::Int)),
    };
    let rejected = encoder
        .permutations(
            arguments[0],
            inputs[0],
            0,
            &mut environment,
            "true",
            Some(&repeated),
        )
        .unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(&mut smt, &format!("(not {})", rejected.text));
    assert!(membership.text.len() < 100_000);
}

#[test]
fn symbolic_filter_keeps_shared_terms_under_its_binder() {
    let (checked, compilation) = compile(
        "state n: Int\ninit { n = 0 }\nstep { next {} }\ninvariant safe { set.contains({x in 0..40 | x > n}, 40) }\nspec main {}\n",
    );
    let bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1)).unwrap();
    let mut encoder = Encoder::new(&compilation.source, &checked, "", &bounds).unwrap();
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "safe")
        .unwrap();
    let mut smt = solver();
    encoder.declare_prelude(&mut smt).unwrap();
    encoder.encode_base(&mut smt).unwrap();
    let predicate = encoder.property_term(job, 0).unwrap();
    encoder.declare_pending(&mut smt).unwrap();
    prove(&mut smt, &predicate);
}

#[test]
fn materialized_permutations_keep_the_counterexample_value() {
    let (checked, compilation) = compile(
        "state xs: Set(List(Int))\nstate padding: List(Int)\ninit { xs = list.permutations({1, 2})\npadding = [1, 2] }\nstep { next {} }\ninvariant fail { False }\nspec main {}\n",
    );
    let report = super::super::super::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "fail")
        .unwrap();
    assert_eq!(job.actual, trace::Actual::Counterexample);
    let value = &job.trace.as_ref().unwrap().steps[0]
        .changes
        .iter()
        .find(|change| change.path == "xs")
        .unwrap()
        .after;
    assert_eq!(
        *value,
        trace::Value::Set(vec![
            trace::Value::List(vec![
                trace::Value::Int("1".into()),
                trace::Value::Int("2".into())
            ]),
            trace::Value::List(vec![
                trace::Value::Int("2".into()),
                trace::Value::Int("1".into())
            ]),
        ])
    );
}
