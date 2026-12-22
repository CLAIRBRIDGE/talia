use super::*;

impl FlattenContext<'_, '_> {
    pub(super) fn link_refinements(&mut self, declarations: &mut Vec<Decl>) -> Result<()> {
        let mut warnings = Vec::new();
        for declaration in declarations {
            let DeclKind::Spec { refinements, .. } = &mut declaration.kind else {
                continue;
            };
            for refinement in refinements {
                let (instance_name, remainder) = refinement.target.name.split_once('.').map_or(
                    (refinement.target.name.as_str(), None),
                    |(instance, rest)| (instance, Some(rest)),
                );
                let Some(plan) = self
                    .instance_plans
                    .iter()
                    .find(|plan| plan.parsed.name == instance_name)
                else {
                    return Err(refinement.target.span.error(format!(
                        "refines {} needs a mapped instance; add maps {{ ... }} to its inst declaration",
                        refinement.target.name
                    )));
                };
                let (mapped_name, selected_name, module_name, abstract_declarations, helper_prefix) =
                    if plan.parsed.mapped {
                        (
                            plan.parsed.name.clone(),
                            remainder.map(str::to_string),
                            plan.parsed.module.clone(),
                            plan.template_declarations.clone().unwrap_or_else(|| {
                                self.loader.modules[&plan.target]
                                    .parsed
                                    .declarations
                                    .clone()
                            }),
                            None,
                        )
                    } else {
                        let Some(remainder) = remainder else {
                            return Err(refinement.target.span.error(format!(
                                "refines {} needs a mapped instance; add maps {{ ... }} to its inst declaration",
                                refinement.target.name
                            )));
                        };
                        if plan.parsed.index.is_some() {
                            return Err(refinement.target.span.error(format!(
                                "refines {} goes through indexed instance {}, which refinement does not support yet",
                                refinement.target.name, plan.parsed.name
                            )));
                        }
                        let Some(template_names) = plan.template_names.as_ref() else {
                            return Err(refinement.target.span.error(format!(
                                "refines {} needs a mapped instance; add maps {{ ... }} to its inst declaration",
                                refinement.target.name
                            )));
                        };
                        let nested_name = template_names
                            .mapped_instances
                            .keys()
                            .filter(|name| {
                                remainder == name.as_str()
                                    || remainder
                                        .strip_prefix(name.as_str())
                                        .is_some_and(|suffix| suffix.starts_with('.'))
                            })
                            .max_by_key(|name| name.len())
                            .cloned();
                        let Some(nested_name) = nested_name else {
                            return Err(refinement.target.span.error(format!(
                                "refines {} needs a mapped instance; add maps {{ ... }} to its inst declaration",
                                refinement.target.name
                            )));
                        };
                        let path = format!("{}.{nested_name}", plan.parsed.name);
                        if let Some(level) =
                            self.names.mapped_instances.get(&path).and_then(|mapped| {
                                let above = mapped.indexed.len().saturating_sub(1);
                                let at = mapped.indexed[..above]
                                    .iter()
                                    .position(|&indexed| indexed)?;
                                Some(path.split('.').take(at + 1).collect::<Vec<_>>().join("."))
                            })
                        {
                            return Err(refinement.target.span.error(format!(
                                "refines {} goes through indexed instance {level}, which refinement does not support yet",
                                refinement.target.name
                            )));
                        }
                        let mapped = &template_names.mapped_instances[&nested_name];
                        let selected = remainder
                            .strip_prefix(&nested_name)
                            .and_then(|suffix| suffix.strip_prefix('.'))
                            .map(str::to_string);
                        (
                            format!("{}.{}", plan.parsed.name, nested_name),
                            selected,
                            nested_name.clone(),
                            mapped.tla_declarations.materialize()?,
                            Some(nested_name.replace('.', "__")),
                        )
                    };
                let specs = abstract_declarations
                    .iter()
                    .filter(|&declaration| matches!(declaration.kind, DeclKind::Spec { .. }))
                    .map(|declaration| declaration.name.clone())
                    .collect::<Vec<_>>();
                let selected = if let Some(selected) = selected_name {
                    if !specs.iter().any(|candidate| candidate == &selected) {
                        return Err(refinement.target.span.error(format!(
                            "{module_name} has no spec {selected}; choose one of: {}",
                            specs.join(", ")
                        )));
                    }
                    selected.to_string()
                } else if let [only] = specs.as_slice() {
                    only.clone()
                } else if specs.is_empty() {
                    return Err(refinement
                        .target
                        .span
                        .error(format!("{module_name} has no spec to refine")));
                } else {
                    return Err(refinement.target.span.error(format!(
                        "{} has several specs: {}; write refines {}.<spec_name>",
                        module_name,
                        specs.join(", "),
                        mapped_name
                    )));
                };
                refinement.instance = Some(mapped_name.clone());
                let helper = |suffix: &str| -> Result<String> {
                    if let Some(prefix) = &helper_prefix {
                        let raw = format!("{prefix}__talia_refinement_{suffix}");
                        plan.symbols
                            .get(&raw)
                            .map(|symbol| symbol.generated.clone())
                            .ok_or_else(|| {
                                refinement.target.span.error(format!(
                                    "internal error: missing flattened mapped instance helper {raw}"
                                ))
                            })
                    } else {
                        Ok(format!("{}__talia_refinement_{suffix}", plan.parsed.name))
                    }
                };
                refinement.init = Some(helper("init")?);
                refinement.step = Some(helper("step")?);
                refinement.abstract_spec = Some(selected);
                let indexed = helper_prefix
                    .as_ref()
                    .map_or(plan.parsed.index.is_some(), |_| {
                        self.names
                            .mapped_instances
                            .get(&mapped_name)
                            .is_some_and(|mapped| mapped.indexed.last() == Some(&true))
                    });
                refinement.index_domain = indexed.then(|| helper("index")).transpose()?;
                let abstract_spec = abstract_declarations
                    .iter()
                    .find(|declaration| {
                        &declaration.name == refinement.abstract_spec.as_ref().unwrap()
                    })
                    .expect("selected abstract spec");
                let DeclKind::Spec {
                    fairness,
                    constraints,
                    action_constraints,
                    ..
                } = &abstract_spec.kind
                else {
                    unreachable!()
                };
                let dropped = match (!constraints.is_empty(), !action_constraints.is_empty()) {
                    (true, true) => Some("the constraint and the action constraint"),
                    (true, false) => Some("the constraint"),
                    (false, true) => Some("the action constraint"),
                    (false, false) => None,
                };
                if let Some(dropped) = dropped {
                    warnings.push(crate::check::CheckWarning {
                        kind: crate::check::CheckWarningKind::RefinementConstraint,
                        message: format!(
                            "refines {} is checked against {module_name} without {dropped} of spec {}, and this run does not check that the mapped states keep it (a complete native search does); a property that holds for {module_name} alone only under that constraint does not carry over",
                            refinement.target.name, abstract_spec.name
                        ),
                        help: String::new(),
                        span: refinement.target.span.clone(),
                    });
                }
                let abstract_step = abstract_declarations
                    .iter()
                    .find_map(|declaration| match &declaration.kind {
                        DeclKind::Step(statements) => Some(statements.as_slice()),
                        _ => None,
                    })
                    .unwrap_or_default();
                for (clause_index, clause) in fairness.iter().enumerate() {
                    if let ExprKind::Name(action) = &clause.target.kind {
                        crate::check::fair_pattern_error(
                            &clause.target,
                            action,
                            abstract_step,
                            &abstract_declarations,
                            &|constructor| {
                                crate::check::declared_constructor_count(
                                    &abstract_declarations,
                                    constructor,
                                )
                            },
                            &|name| {
                                plan.template_names
                                    .as_ref()
                                    .map_or(name, |names| names.display(name))
                                    .to_string()
                            },
                            &format!("refines {}: ", refinement.target.name),
                        )?;
                    }
                    let (action, arguments) = match &clause.target.kind {
                        ExprKind::Name(name) => (name.as_str(), &[][..]),
                        ExprKind::Call(callee, arguments) => {
                            let ExprKind::Name(name) = &callee.kind else {
                                return Err(clause.span.error(
                                    "internal error: refinement fairness must name an abstract action",
                                ));
                            };
                            (name.as_str(), arguments.as_slice())
                        }
                        _ => {
                            return Err(clause.span.error(
                                "internal error: refinement fairness must name an abstract action",
                            ));
                        }
                    };
                    if let Some(refusal) = plan
                        .symbols
                        .get(action)
                        .and_then(|symbol| plan.reference.enabled.get(&symbol.generated))
                        .and_then(|guard| guard.fair.as_ref())
                    {
                        refinement
                            .fairness_note
                            .get_or_insert_with(|| refusal.fairness_note());
                    }
                    refinement.fairness.push(RefinementFairness {
                        strong: clause.strong,
                        action: helper(&format!(
                            "fair_action_{}_{}",
                            refinement.abstract_spec.as_ref().unwrap(),
                            clause_index + 1
                        ))?,
                        guard: helper(&format!(
                            "fair_guard_{}_{}_{action}",
                            refinement.abstract_spec.as_ref().unwrap(),
                            clause_index + 1
                        ))?,
                        arguments: arguments
                            .iter()
                            .enumerate()
                            .map(|(argument_index, _)| {
                                let suffix = format!(
                                    "fair_arg_{}_{}_{}",
                                    refinement.abstract_spec.as_ref().unwrap(),
                                    clause_index + 1,
                                    argument_index + 1
                                );
                                helper(&suffix)
                            })
                            .collect::<Result<Vec<_>>>()?,
                        values: arguments
                            .is_empty()
                            .then(|| {
                                helper(&format!(
                                    "fair_values_{}_{}",
                                    refinement.abstract_spec.as_ref().unwrap(),
                                    clause_index + 1
                                ))
                                .ok()
                            })
                            .flatten(),
                        index_domain: indexed.then(|| helper("index")).transpose()?,
                        span: clause.span.clone(),
                    });
                }
            }
        }
        for warning in warnings {
            if !self.names.cost_warnings.contains(&warning) {
                self.names.cost_warnings.push(warning);
            }
        }
        Ok(())
    }
}
