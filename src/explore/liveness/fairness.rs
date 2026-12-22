use super::*;

pub(super) fn first_unsupported_fairness<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    group: &SymmetryGroup,
) -> Option<String> {
    let (conditions, groups) = fairness(explorer, &job.scenario, &job.spec).ok()?;
    let domains = symmetry_domains(group);
    for (group_id, metadata) in groups.iter().enumerate() {
        let family = conditions
            .iter()
            .filter(|condition| condition.group == group_id)
            .collect::<Vec<_>>();
        if family.is_empty()
            || family.iter().all(|condition| {
                condition
                    .arguments
                    .iter()
                    .all(|argument| invariant_value(group, argument))
            })
        {
            continue;
        }
        let supported =
            domains.iter().any(|domain| {
                (0..family[0].arguments.len()).any(|position| {
                    let values = family
                        .iter()
                        .map(|condition| condition.arguments[position])
                        .collect::<BTreeSet<_>>();
                    values == domain.iter().cloned().collect()
                        && family.len() == domain.len()
                        && family.iter().all(|condition| {
                            condition.strong == family[0].strong
                                && condition.target == family[0].target
                                && condition.variables == family[0].variables
                                && condition.arguments.iter().enumerate().all(
                                    |(index, argument)| {
                                        index == position || invariant_value(group, argument)
                                    },
                                )
                        })
                })
            });
        if !supported {
            return fairness_action_name(explorer.checked, &job.spec, &metadata.dependency.source);
        }
    }
    None
}

pub(super) fn fairness_action_name(
    checked: &Checked,
    spec_name: &str,
    source: &crate::ast::Span,
) -> Option<String> {
    let spec = checked
        .declarations
        .iter()
        .find(|declaration| declaration.name == spec_name)?;
    let crate::ast::DeclKind::Spec {
        alias,
        body,
        fairness,
        ..
    } = &spec.kind
    else {
        return None;
    };
    let fairness = crate::check::validate_spec(body.as_ref(), alias.as_deref(), fairness).ok()?;
    let target = fairness
        .into_iter()
        .find(|fairness| fairness.span == source)?
        .target;
    let action = crate::check::call_name(target)?;
    Some(checked.names.fairness_action_name(&action).to_string())
}

pub(in crate::explore) fn fairness<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec_name: &str,
) -> Result<(Vec<FairCondition<'a>>, Vec<FairGroup>), RuntimeError> {
    let definition = explorer.model.definitions.iter().find(|definition| {
        explorer.model.symbol(definition.symbol).source_name == spec_name
            && matches!(definition.kind, DefinitionKind::Spec { .. })
    });
    let Some(definition) = definition else {
        return Ok((vec![], vec![]));
    };
    let DefinitionKind::Spec { fairness, .. } = &definition.kind else {
        unreachable!()
    };
    let dependencies = trace::fairness_assumptions(explorer.checked, spec_name);
    let mut groups: Vec<FairGroup> = dependencies
        .into_iter()
        .map(|dependency| FairGroup { dependency })
        .collect();
    let mut conditions = Vec::new();
    for item in fairness {
        let group = groups
            .iter()
            .position(|group| group.dependency.source == item.origin)
            .unwrap_or_else(|| {
                groups.push(FairGroup {
                    dependency: FairnessDependency {
                        text: format!("fair {}", explorer.model.symbol(item.target).source_name),
                        source: item.origin.clone(),
                        meaning: String::new(),
                    },
                });
                groups.len() - 1
            });
        let mut environment = explorer.scenario_environment(scenario)?;
        expand_fairness(explorer, item, 0, &mut environment, group, &mut conditions)?;
    }
    Ok((conditions, groups))
}

pub(in crate::explore) fn matching_fairness_instances<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    before: &State<'a>,
    after: &State<'a>,
    step_instances: &[ActionInstance<'a>],
    conditions: &[FairCondition<'a>],
    predecessor: usize,
    encoded_after: &EncodedState,
    cache: &mut fairness_cache::Successors,
) -> Result<Vec<ActionInstance<'a>>, RuntimeError> {
    let mut environment = explorer.scenario_environment(scenario)?;
    let mut matches = Vec::new();
    for (condition_id, condition) in conditions.iter().enumerate() {
        let changes_frame = if condition.variables.is_empty() {
            before != after
        } else {
            condition
                .variables
                .iter()
                .any(|variable| before.0[*variable] != after.0[*variable])
        };
        if !changes_frame {
            continue;
        }
        let instance = ActionInstance {
            symbol: condition.target,
            arguments: condition.arguments.clone(),
        };
        if step_instances.contains(&instance) {
            if !matches.contains(&instance) {
                matches.push(instance);
            }
            continue;
        }
        let key = (predecessor, condition_id);
        if let Some(matches_target) = cache.contains(key, encoded_after) {
            if matches_target && !matches.contains(&instance) {
                matches.push(instance);
            }
            continue;
        }
        let Some(DefinitionKind::Action { parameters, body }) =
            explorer.definitions[condition.target.0]
        else {
            unreachable!("checked fairness target is an action")
        };
        let saved = parameters
            .iter()
            .map(|parameter| environment[parameter.0])
            .collect::<Vec<_>>();
        for (parameter, value) in parameters.iter().zip(&condition.arguments) {
            environment[parameter.0] = Some(*value);
        }
        let transitions = explorer.action(
            *body,
            before,
            &mut environment,
            Some(Leaf {
                symbol: condition.target,
                site_symbol: condition.target,
                arguments: condition.arguments.clone(),
                bindings: vec![],
                instances: vec![],
            }),
            None,
            None,
        );
        for (parameter, value) in parameters.iter().zip(saved) {
            environment[parameter.0] = value;
        }
        let mut successors: Vec<_> = transitions?
            .into_iter()
            .filter(|transition| transition.assertion.is_none())
            .map(|transition| EncodedState::encode(&transition.successor))
            .collect();
        successors.sort_unstable();
        successors.dedup();
        let matches_target = successors.binary_search(encoded_after).is_ok();
        cache.insert(key, successors);
        if matches_target && !matches.contains(&instance) {
            matches.push(instance);
        }
    }
    Ok(matches)
}

pub(crate) struct StepCannotTake<'a> {
    pub(crate) action: &'a str,
    pub(crate) arguments: Vec<(&'a str, Value<'a>)>,
    pub(crate) strong: bool,
    pub(crate) position: usize,
    pub(crate) step_calls: bool,
    pub(crate) own_guard: bool,
}

fn calls(
    explorer: &Explorer<'_>,
    body: ActionId,
    target: SymbolId,
    seen: &mut Vec<SymbolId>,
) -> bool {
    match &explorer.model.actions[body.0].kind {
        ActionKind::Updates(_) => false,
        ActionKind::Guard { body, .. }
        | ActionKind::Assert { body, .. }
        | ActionKind::Bound { body, .. } => calls(explorer, *body, target, seen),
        ActionKind::Choice(bodies) => bodies
            .iter()
            .any(|body| calls(explorer, *body, target, seen)),
        ActionKind::Invoke(symbol, _) => {
            *symbol == target
                || invoked(explorer, *symbol, seen, |body, seen| {
                    calls(explorer, body, target, seen)
                })
        }
    }
}

fn has_guard(explorer: &Explorer<'_>, body: ActionId, seen: &mut Vec<SymbolId>) -> bool {
    match &explorer.model.actions[body.0].kind {
        ActionKind::Updates(_) => false,
        ActionKind::Guard { .. } => true,
        ActionKind::Assert { body, .. } | ActionKind::Bound { body, .. } => {
            has_guard(explorer, *body, seen)
        }
        ActionKind::Choice(bodies) => bodies.iter().any(|body| has_guard(explorer, *body, seen)),
        ActionKind::Invoke(symbol, _) => invoked(explorer, *symbol, seen, |body, seen| {
            has_guard(explorer, body, seen)
        }),
    }
}

fn invoked(
    explorer: &Explorer<'_>,
    symbol: SymbolId,
    seen: &mut Vec<SymbolId>,
    test: impl FnOnce(ActionId, &mut Vec<SymbolId>) -> bool,
) -> bool {
    if seen.contains(&symbol) {
        return false;
    }
    seen.push(symbol);
    match explorer.definitions[symbol.0] {
        Some(DefinitionKind::Action { body, .. }) => test(*body, seen),
        _ => false,
    }
}

pub(crate) fn step_cannot_take<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec: &str,
    states: &[State<'a>],
    transitions: &[Vec<Transition<'a>>],
    closes: bool,
) -> Vec<StepCannotTake<'a>> {
    let Ok((conditions, _)) = fairness(explorer, scenario, spec) else {
        return vec![];
    };
    let Ok(mut environment) = explorer.scenario_environment(scenario) else {
        return vec![];
    };
    let step_body = match explorer.step.map(|step| explorer.definitions[step.0]) {
        Some(Some(DefinitionKind::Action { body, .. })) => Some(*body),
        _ => None,
    };
    let mut found = Vec::new();
    'conditions: for condition in &conditions {
        let Some(DefinitionKind::Action { parameters, body }) =
            explorer.definitions[condition.target.0]
        else {
            continue;
        };
        let changes_frame = |before: &State<'a>, after: &State<'a>| {
            if condition.variables.is_empty() {
                before != after
            } else {
                condition
                    .variables
                    .iter()
                    .any(|variable| before.0[*variable] != after.0[*variable])
            }
        };
        let instance = ActionInstance {
            symbol: condition.target,
            arguments: condition.arguments.clone(),
        };
        let mut first = None;
        let mut step_enabled = false;
        for (position, (state, steps)) in states.iter().zip(transitions).enumerate() {
            let saved = parameters
                .iter()
                .map(|parameter| environment[parameter.0])
                .collect::<Vec<_>>();
            for (parameter, value) in parameters.iter().zip(&condition.arguments) {
                environment[parameter.0] = Some(*value);
            }
            let leaf = Leaf {
                symbol: condition.target,
                site_symbol: condition.target,
                arguments: condition.arguments.clone(),
                bindings: vec![],
                instances: vec![],
            };
            let own = explorer.action(*body, state, &mut environment, Some(leaf), None, None);
            for (parameter, value) in parameters.iter().zip(saved) {
                environment[parameter.0] = value;
            }
            let Ok(own) = own else {
                continue 'conditions;
            };
            let next = if position + 1 < states.len() {
                states.get(position + 1)
            } else {
                states.first().filter(|_| closes)
            };
            let mut targets = own
                .iter()
                .filter(|transition| transition.assertion.is_none())
                .map(|transition| EncodedState::encode(&transition.successor))
                .collect::<Vec<_>>();
            targets.sort_unstable();
            targets.dedup();
            let mut taken = false;
            for step in steps.iter().filter(|step| step.assertion.is_none()) {
                if changes_frame(state, &step.successor)
                    && (step.instances.contains(&instance)
                        || targets
                            .binary_search(&EncodedState::encode(&step.successor))
                            .is_ok())
                {
                    if next == Some(&step.successor) {
                        continue 'conditions;
                    }
                    taken = true;
                }
            }
            step_enabled |= taken;
            let enabled = own.iter().any(|transition| {
                transition.assertion.is_none() && changes_frame(state, &transition.successor)
            });
            if enabled && !taken && first.is_none() {
                first = Some(position);
            }
        }
        if condition.strong && step_enabled {
            continue;
        }
        if let Some(position) = first {
            found.push(StepCannotTake {
                action: explorer.symbol_names[condition.target.0],
                arguments: parameters
                    .iter()
                    .map(|parameter| explorer.symbol_names[parameter.0])
                    .zip(condition.arguments.iter().cloned())
                    .collect(),
                strong: condition.strong,
                position,
                step_calls: step_body
                    .is_some_and(|step| calls(explorer, step, condition.target, &mut Vec::new())),
                own_guard: has_guard(explorer, *body, &mut Vec::new()),
            });
        }
    }
    found
}

pub(super) fn expand_fairness<'a>(
    explorer: &Explorer<'a>,
    fairness: &core::Fairness,
    bound: usize,
    environment: &mut Environment<'a>,
    group: usize,
    output: &mut Vec<FairCondition<'a>>,
) -> Result<(), RuntimeError> {
    if let Some((binder, domain)) = fairness.bounds.get(bound) {
        let values = explorer.eval_set(*domain, None, environment)?;
        let saved = environment[binder.0];
        for value in values {
            environment[binder.0] = Some(value);
            expand_fairness(explorer, fairness, bound + 1, environment, group, output)?;
        }
        environment[binder.0] = saved;
        return Ok(());
    }
    let arguments = fairness
        .arguments
        .iter()
        .map(|argument| explorer.eval(*argument, None, environment))
        .collect::<Result<Vec<_>, _>>()?;
    output.push(FairCondition {
        strong: fairness.strong,
        target: fairness.target,
        arguments,
        variables: fairness
            .variables
            .iter()
            .map(|variable| {
                explorer
                    .model
                    .states
                    .iter()
                    .position(|state| state == variable)
                    .expect("validated fairness state variable")
            })
            .collect(),
        group,
        position: output.len(),
    });
    Ok(())
}
