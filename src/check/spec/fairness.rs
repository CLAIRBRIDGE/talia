use super::*;

pub(in crate::check) fn validate_fairness_choices(model: &Checked) -> Result<()> {
    let evaluator = ConstantEvaluator::new(model);
    let Some(step) = model
        .declarations
        .iter()
        .find(|declaration| matches!(declaration.kind, DeclKind::Step(_)))
    else {
        return Ok(());
    };
    let DeclKind::Step(step_body) = &step.kind else {
        unreachable!()
    };
    for declaration in &model.declarations {
        let DeclKind::Spec {
            alias,
            body,
            fairness: clauses,
            runs,
            ..
        } = &declaration.kind
        else {
            continue;
        };
        let fairness = validate_spec(body.as_ref(), alias.as_deref(), clauses)?;
        let selected = runs
            .iter()
            .flat_map(|run| run.scenarios.iter().map(|scenario| scenario.name.as_str()))
            .collect::<BTreeSet<_>>();
        let scenarios = model
            .declarations
            .iter()
            .filter_map(|candidate| match &candidate.kind {
                DeclKind::Scenario {
                    spec: Some(owner),
                    values,
                } if owner == &declaration.name => Some(values),
                DeclKind::Scenario { spec: None, values }
                    if selected.is_empty() || selected.contains(candidate.name.as_str()) =>
                {
                    Some(values)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        for clause in fairness {
            if let ExprKind::Name(target) = &clause.target.unparenthesized().kind {
                crate::check::fair_pattern_error(
                    clause.target,
                    target,
                    step_body,
                    &model.declarations,
                    &|constructor| crate::check::checked_constructor_count(model, constructor),
                    &|name| model.names.display(name).to_string(),
                    "",
                )?;
            }
            let ExprKind::Call(callee, arguments) = &clause.target.unparenthesized().kind else {
                continue;
            };
            let Some(target_name) = call_name(callee) else {
                continue;
            };
            let contexts: Vec<&[(String, Expr)]> = if scenarios.is_empty() {
                vec![&[]]
            } else {
                scenarios.iter().map(|values| values.as_slice()).collect()
            };
            for values in contexts {
                let mut environment = ConstantEnv::new();
                for (name, value) in values {
                    let evaluated =
                        constant_value(value, &evaluator, &environment, &mut BTreeSet::new())
                            .map_err(|_| {
                                value
                                    .span
                                    .error("scenario value is not available to fairness checking")
                            })?;
                    environment.insert(name.clone(), Some(evaluated));
                }
                let mut expected = Vec::new();
                for argument in arguments {
                    match constant_value(argument, &evaluator, &environment, &mut BTreeSet::new()) {
                        Ok(value) => expected.push(value),
                        Err(ConstantError::State(name)) => {
                            return Err(argument.span.error(format!(
                                "fairness instance arguments must be constant expressions; {name} reads state"
                            )));
                        }
                        Err(ConstantError::Unknown) => {
                            return Err(argument
                                .span
                                .error("fairness instance arguments must be compile-time values"));
                        }
                    }
                }
                let mut search = ChoiceSearch::default();
                search_statements(
                    step_body,
                    &target_name,
                    &expected,
                    model,
                    &evaluator,
                    &environment,
                    &mut Vec::new(),
                    &mut BTreeSet::new(),
                    &mut search,
                );
                if search.found {
                    continue;
                }
                let target = display_expression(clause.target);
                if search.dynamic {
                    return Err(clause.target.span.error(format!(
                        "cannot verify {target} as a step choice; a relevant choose domain depends on current state"
                    )));
                }
                if search.unknown {
                    return Err(clause.target.span.error(format!(
                        "cannot verify {target} as a step choice at compile time"
                    )));
                }
                let choice = search
                    .description
                    .unwrap_or_else(|| format!("step does not invoke {target_name}"));
                return Err(clause
                    .target
                    .span
                    .error(format!("{target} is not a step choice; {choice}")));
            }
        }
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct ChoiceSearch {
    found: bool,
    dynamic: bool,
    unknown: bool,
    description: Option<String>,
}

#[derive(Clone)]
pub(super) struct ChoiceFrame {
    binder: String,
    domain: Expr,
    dynamic: bool,
}

pub(super) fn search_statements(
    statements: &[Stmt],
    target: &str,
    expected: &[ConstantValue],
    model: &Checked,
    evaluator: &ConstantEvaluator<'_>,
    outer: &ConstantEnv,
    choices: &mut Vec<ChoiceFrame>,
    calls: &mut BTreeSet<String>,
    search: &mut ChoiceSearch,
) {
    let mut environment = outer.clone();
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(_)
            | StmtKind::Assert { .. }
            | StmtKind::Next(_)
            | StmtKind::Init(_)
            | StmtKind::Write(_) => {}
            StmtKind::Let(name, expression) => {
                let value =
                    constant_value(expression, evaluator, &environment, &mut BTreeSet::new()).ok();
                environment.insert(name.clone(), value);
            }
            StmtKind::Inline(body) => search_statements(
                body,
                target,
                expected,
                model,
                evaluator,
                &environment,
                choices,
                calls,
                search,
            ),
            StmtKind::Choose { binder: None, body } => {
                for branch in body {
                    search_statements(
                        std::slice::from_ref(branch),
                        target,
                        expected,
                        model,
                        evaluator,
                        &environment,
                        choices,
                        calls,
                        search,
                    );
                }
            }
            StmtKind::Choose {
                binder: Some((name, pattern, domain, _)),
                body,
            } => {
                let display_name = model.binding_name(name).to_string();
                match constant_value(domain, evaluator, &environment, &mut BTreeSet::new())
                    .and_then(constant_set)
                {
                    Ok(values) => {
                        for value in values {
                            let mut inner = environment.clone();
                            inner.insert(name.clone(), Some(value.clone()));
                            if let Some(pattern) = pattern
                                && constant_pattern_environment(pattern, &value, &inner).is_none()
                            {
                                continue;
                            }
                            choices.push(ChoiceFrame {
                                binder: display_name.clone(),
                                domain: domain.clone(),
                                dynamic: false,
                            });
                            search_statements(
                                body, target, expected, model, evaluator, &inner, choices, calls,
                                search,
                            );
                            choices.pop();
                        }
                    }
                    Err(ConstantError::State(_)) => {
                        let mut inner = environment.clone();
                        inner.insert(name.clone(), None);
                        choices.push(ChoiceFrame {
                            binder: display_name,
                            domain: domain.clone(),
                            dynamic: true,
                        });
                        search_statements(
                            body, target, expected, model, evaluator, &inner, choices, calls,
                            search,
                        );
                        choices.pop();
                    }
                    Err(ConstantError::Unknown) => {
                        search.unknown = true;
                    }
                }
            }
            StmtKind::Invoke(invocation) => {
                let (name, arguments) = match &invocation.unparenthesized().kind {
                    ExprKind::Name(name) => (name.clone(), &[][..]),
                    ExprKind::Call(callee, arguments) => {
                        let Some(name) = call_name(callee) else {
                            search.unknown = true;
                            continue;
                        };
                        (name, arguments.as_slice())
                    }
                    _ => {
                        search.unknown = true;
                        continue;
                    }
                };
                let actual = arguments
                    .iter()
                    .map(|argument| {
                        constant_value(argument, evaluator, &environment, &mut BTreeSet::new()).ok()
                    })
                    .collect::<Vec<_>>();
                if name == target {
                    let dynamic = choices.iter().any(|choice| choice.dynamic);
                    if !dynamic
                        && actual.len() == expected.len()
                        && actual
                            .iter()
                            .zip(expected)
                            .all(|(actual, expected)| actual.as_ref() == Some(expected))
                    {
                        search.found = true;
                    } else if dynamic {
                        search.dynamic = true;
                    } else if actual.iter().any(Option::is_none) {
                        search.unknown = true;
                    }
                    if search.description.is_none() {
                        search.description = Some(if let Some(choice) = choices.last() {
                            format!(
                                "step chooses {target} with {} in {}",
                                choice.binder,
                                display_expression(&choice.domain)
                            )
                        } else {
                            format!("step calls {}", display_expression(invocation))
                        });
                    }
                    continue;
                }
                let Some(declaration) = model
                    .declarations
                    .iter()
                    .find(|declaration| declaration.name == name)
                else {
                    continue;
                };
                let (parameters, body) = match &declaration.kind {
                    DeclKind::Action(parameters, body) | DeclKind::Branch(parameters, body) => {
                        (parameters, body)
                    }
                    _ => continue,
                };
                if !calls.insert(name.clone()) {
                    continue;
                }
                let mut inner = environment.clone();
                for (parameter, value) in parameters.iter().zip(actual) {
                    inner.insert(parameter.name.clone(), value);
                }
                search_statements(
                    body, target, expected, model, evaluator, &inner, choices, calls, search,
                );
                calls.remove(&name);
            }
        }
    }
}
