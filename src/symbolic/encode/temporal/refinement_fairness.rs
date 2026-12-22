use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn symbol_named(
        &self,
        name: &str,
        description: &str,
        source: &Span,
    ) -> Result<SymbolId, String> {
        self.model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == name)
            .map(SymbolId)
            .ok_or_else(|| {
                located(
                    source,
                    &format!("mapped refinement {description} is missing"),
                )
            })
    }

    pub(super) fn refinement_fair_instances(
        &mut self,
        job: &Job,
    ) -> Result<Vec<RefinementFairInstance>, String> {
        let refinement = job
            .refinement
            .as_ref()
            .expect("refinement fairness metadata");
        let mut output = Vec::new();
        for fairness in &refinement.fairness {
            let action_symbol =
                self.symbol_named(&fairness.action, "action helper", &fairness.source)?;
            let guard_symbol =
                self.symbol_named(&fairness.guard, "guard helper", &fairness.source)?;
            let Some(DefinitionKind::Function {
                parameters: action_parameters,
                body: action,
            }) = self.definitions[action_symbol.0]
            else {
                return Err(located(
                    &fairness.source,
                    "mapped refinement action helper is not a function",
                ));
            };
            let Some(DefinitionKind::Function {
                parameters: guard_parameters,
                body: guard,
            }) = self.definitions[guard_symbol.0]
            else {
                return Err(located(
                    &fairness.source,
                    "mapped refinement guard helper is not a function",
                ));
            };
            let mut environment = self.base_environment();
            let indices = if let Some(domain_name) = &fairness.index_domain {
                let domain_symbol =
                    self.symbol_named(domain_name, "index domain", &fairness.source)?;
                let Some(DefinitionKind::Value(domain)) = self.definitions[domain_symbol.0] else {
                    return Err(located(
                        &fairness.source,
                        "mapped refinement index domain is not a value",
                    ));
                };
                self.whole_run_domain(*domain, 0, &mut environment)?
                    .into_iter()
                    .map(Some)
                    .collect::<Vec<_>>()
            } else {
                vec![None]
            };
            for index in indices {
                let mut arguments = index
                    .as_ref()
                    .map(|item| vec![item.value.clone()])
                    .unwrap_or_default();
                for argument_name in &fairness.arguments {
                    let argument_symbol =
                        self.symbol_named(argument_name, "fairness argument", &fairness.source)?;
                    let Some(DefinitionKind::Value(argument)) = self.definitions[argument_symbol.0]
                    else {
                        return Err(located(
                            &fairness.source,
                            "mapped refinement fairness argument is not a value",
                        ));
                    };
                    let mut value = self.expr(*argument, 0, &mut environment, "true")?;
                    if let Some(index) = &index {
                        let ValueType::Map(key, element) = &value.ty else {
                            return Err(located(
                                &fairness.source,
                                "indexed mapped refinement fairness argument is not a map",
                            ));
                        };
                        value = Term {
                            text: format!(
                                "(select ({} {}) {})",
                                map_values_selector(key, element),
                                value.text,
                                index.value.text
                            ),
                            ty: (**element).clone(),
                        };
                    }
                    arguments.push(value);
                }
                let condition = index
                    .as_ref()
                    .map(|item| item.condition.clone())
                    .unwrap_or_else(|| "true".into());
                let mut instances = vec![(arguments, condition)];
                let missing = action_parameters.len() - instances[0].0.len();
                if missing > 0 {
                    let (prefix, _) = instances.remove(0);
                    instances =
                        self.fair_value_instances(fairness, index.as_ref(), &prefix, missing)?;
                }
                for (arguments, condition) in instances {
                    output.push(RefinementFairInstance {
                        strong: fairness.strong,
                        action: *action,
                        action_parameters: action_parameters.clone(),
                        guard: *guard,
                        guard_parameters: guard_parameters.clone(),
                        arguments,
                        condition,
                    });
                }
            }
        }
        Ok(output)
    }

    fn fair_value_instances(
        &mut self,
        fairness: &crate::artifact::JobRefinementFairness,
        index: Option<&DomainItem>,
        prefix: &[Term],
        missing: usize,
    ) -> Result<Vec<(Vec<Term>, String)>, String> {
        let unavailable = "the abstract step does not show each instance of this action; \
                           write the instances as fair action(args)";
        let name = fairness
            .values
            .as_ref()
            .ok_or_else(|| located(&fairness.source, unavailable))?;
        let symbol = self
            .symbol_named(name, "fairness values", &fairness.source)
            .map_err(|_| located(&fairness.source, unavailable))?;
        let Some(DefinitionKind::Value(values)) = self.definitions[symbol.0] else {
            return Err(located(&fairness.source, unavailable));
        };
        let values = *values;
        if self.model.expression(values).effect.base > core::Level::Constant {
            return Err(located(
                &fairness.source,
                "a choose domain of the abstract step reads state",
            ));
        }
        let mut environment = self.base_environment();
        let items = match index {
            None => self.whole_run_domain(values, 0, &mut environment)?,
            Some(index) => {
                let ExprKind::Map { binders, value } = &self.model.expression(values).kind else {
                    return Err(located(
                        &fairness.source,
                        "the values of an indexed instance are not a map",
                    ));
                };
                let [(binder, _)] = binders.as_slice() else {
                    return Err(located(
                        &fairness.source,
                        "the values of an indexed instance are not a map with one key",
                    ));
                };
                let bindings = [(*binder, index.value.clone())];
                let value = *value;
                self.with_symbolic_binder(&mut environment, &bindings, |encoder, environment| {
                    encoder.whole_run_domain(value, 0, environment)
                })?
                .into_iter()
                .map(|item| DomainItem {
                    condition: and(&[index.condition.clone(), item.condition]),
                    value: item.value,
                })
                .collect()
            }
        };
        items
            .into_iter()
            .map(|item| {
                let mut arguments = prefix.to_vec();
                if missing == 1 {
                    arguments.push(item.value);
                } else {
                    let ValueType::Tuple(parts) = &item.value.ty else {
                        return Err(located(&fairness.source, "the values are not tuples"));
                    };
                    if parts.len() != missing {
                        return Err(located(&fairness.source, "a tuple has the wrong size"));
                    }
                    for (position, ty) in parts.iter().enumerate() {
                        arguments.push(Term {
                            text: format!(
                                "({} {})",
                                tuple_selector(&item.value.ty, position),
                                item.value.text
                            ),
                            ty: ty.clone(),
                        });
                    }
                }
                Ok((arguments, item.condition))
            })
            .collect()
    }

    pub(super) fn refinement_fair_term(
        &mut self,
        expression: ExprId,
        parameters: &[SymbolId],
        arguments: &[Term],
        depth: usize,
    ) -> Result<String, String> {
        let mut environment = self.base_environment();
        let bindings = parameters
            .iter()
            .copied()
            .zip(arguments.iter().cloned())
            .collect::<Vec<_>>();
        let pending_start = self.pending.len();
        let term =
            self.with_symbolic_binder(&mut environment, &bindings, |encoder, environment| {
                encoder.expr(expression, depth, environment, "true")
            })?;
        Ok(self.bind_fresh(pending_start, term.text))
    }

    pub(super) fn define_refinement_fairness(
        &mut self,
        solver: &mut SmtSolver,
        instances: &[RefinementFairInstance],
        depth: usize,
    ) -> Result<Option<String>, String> {
        let error_start = self.errors.len();
        self.write_refinement_fairness(solver, instances, depth)?;
        let errors = self.errors.split_off(error_start);
        self.reachable_error(solver, &errors)
    }

    pub(super) fn write_refinement_fairness(
        &mut self,
        solver: &mut dyn Solver,
        instances: &[RefinementFairInstance],
        depth: usize,
    ) -> Result<(), String> {
        let observation_start = self.observations.len();
        for (index, instance) in instances.iter().enumerate() {
            let enabled = self.refinement_fair_term(
                instance.guard,
                &instance.guard_parameters,
                &instance.arguments,
                depth,
            )?;
            let enabled_name = refinement_enabled_name(index, depth);
            solver.declare_const(&enabled_name, "Bool")?;
            self.declare_pending(solver)?;
            solver.assert(&format!("(= {enabled_name} {enabled})"))?;

            let taken = self.refinement_fair_term(
                instance.action,
                &instance.action_parameters,
                &instance.arguments,
                depth,
            )?;
            let taken_name = refinement_taken_name(index, depth);
            solver.declare_const(&taken_name, "Bool")?;
            self.declare_pending(solver)?;
            solver.assert(&format!("(= {taken_name} {taken})"))?;
        }
        self.declare_pending(solver)?;
        self.observations.truncate(observation_start);
        Ok(())
    }

    pub(super) fn assert_refinement_unfair(
        &mut self,
        solver: &mut dyn Solver,
        instances: &[RefinementFairInstance],
        k: usize,
    ) -> Result<(), String> {
        let violations = instances
            .iter()
            .enumerate()
            .map(|(index, instance)| {
                let enabled = (0..k).map(|position| {
                    let inside = in_loop(position);
                    let enabled = refinement_enabled_name(index, position);
                    (inside, enabled)
                });
                let enabled_often = if instance.strong {
                    or(&enabled
                        .map(|(inside, enabled)| format!("(and {inside} {enabled})"))
                        .collect::<Vec<_>>())
                } else {
                    and(&enabled
                        .map(|(inside, enabled)| format!("(=> {inside} {enabled})"))
                        .collect::<Vec<_>>())
                };
                let never_taken = and(&(0..k)
                    .map(|position| {
                        format!(
                            "(=> {} (not {}))",
                            in_loop(position),
                            refinement_taken_name(index, position)
                        )
                    })
                    .collect::<Vec<_>>());
                and(&[instance.condition.clone(), enabled_often, never_taken])
            })
            .collect::<Vec<_>>();
        solver.assert(&or(&violations))
    }
}
