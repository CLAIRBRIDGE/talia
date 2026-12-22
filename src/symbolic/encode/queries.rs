use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn reachable_error(
        &self,
        solver: &mut SmtSolver,
        errors: &[ErrorSite],
    ) -> Result<Option<String>, String> {
        Self::reported_error(solver, errors, true)
    }

    pub(super) fn reachable_initial_error(
        &self,
        solver: &mut SmtSolver,
        errors: &[ErrorSite],
    ) -> Result<Option<String>, String> {
        let checked_error_context = self.finite_nested_keys
            && !self
                .model
                .states
                .iter()
                .any(|state| self.constructed_fixed_state(*state))
            && self.model.states.iter().any(|state| {
                key_slots::nested_map(self.model.symbol(*state).ty.as_ref().unwrap())
                    && self.slots_for(&state_name(*state, 0)).is_some()
            });
        Self::reported_error(solver, errors, !checked_error_context)
    }

    fn reported_error(
        solver: &mut SmtSolver,
        errors: &[ErrorSite],
        retain_negation: bool,
    ) -> Result<Option<String>, String> {
        Ok(
            Self::reachable_error_site(solver, errors, retain_negation)?.map(|index| {
                let site = &errors[index];
                located(&site.span, &site.message)
            }),
        )
    }

    fn reachable_error_site(
        solver: &mut SmtSolver,
        errors: &[ErrorSite],
        retain_negation: bool,
    ) -> Result<Option<usize>, String> {
        if errors.is_empty() {
            return Ok(None);
        }
        let any_error = or(&errors
            .iter()
            .map(|error| error.condition.clone())
            .collect::<Vec<_>>());
        solver.push()?;
        solver.assert(&any_error)?;
        let any = solver.check_sat()?;
        match any {
            Sat::Unsat => {
                solver.pop()?;
                if retain_negation {
                    solver.assert(&format!("(not {any_error})"))?;
                }
                return Ok(None);
            }
            Sat::Unknown(reason) => {
                solver.pop()?;
                return Err(solver.limit_message(&reason));
            }
            Sat::Sat => {}
        }
        let conditions = errors
            .iter()
            .map(|error| error.condition.clone())
            .collect::<Vec<_>>();
        let values = solver.get_values(&conditions)?;
        if let Some(index) = values.iter().position(|(_, value)| value == "true") {
            solver.pop()?;
            return Ok(Some(index));
        }
        for (index, (error, (_, value))) in errors.iter().zip(&values).enumerate() {
            if value == "false" {
                continue;
            }
            solver.push()?;
            solver.assert(&error.condition)?;
            let status = solver.check_sat()?;
            solver.pop()?;
            match status {
                Sat::Sat => {
                    solver.pop()?;
                    return Ok(Some(index));
                }
                Sat::Unknown(reason) => {
                    solver.pop()?;
                    return Err(solver.limit_message(&reason));
                }
                Sat::Unsat => {}
            }
        }
        solver.pop()?;
        Err("Z3 reported a reachable runtime error but no error site was satisfiable".into())
    }

    pub(super) fn query_property(
        &mut self,
        solver: &mut SmtSolver,
        job: &Job,
        depth: usize,
        errors_only: bool,
    ) -> Result<Option<CheckResult>, String> {
        let error_start = self.errors.len();
        self.read_view(depth)?;
        if job.step {
            self.read_view(depth + 1)?;
        }
        let view_errors = self.errors.split_off(error_start);
        let observation_start = self.observations.len();
        let target = self.property_term(job, depth)?;
        self.declare_pending(solver)?;
        let mut property_errors = self.errors.split_off(error_start);
        let generated = (job.step && job.mapped_assert()).then(|| {
            let selector = action_name(depth);
            let mut terms = vec![format!("(not (= {selector} 0))")];
            terms.extend(
                self.assertion_actions
                    .values()
                    .flatten()
                    .map(|action| format!("(not (= {selector} {action}))")),
            );
            and(&terms)
        });
        let changed = generated.or_else(|| {
            (job.step && job.kind != "reach" && job.kind != "assert").then(|| {
                let changed = self
                    .model
                    .states
                    .iter()
                    .map(|state| {
                        format!(
                            "(not (= {} {}))",
                            state_name(*state, depth),
                            state_name(*state, depth + 1)
                        )
                    })
                    .collect::<Vec<_>>();
                or(&changed)
            })
        });
        if let Some(changed) = &changed {
            for error in &mut property_errors {
                error.condition = format!("(and {changed} {})", error.condition);
            }
            for observation in &mut self.observations[observation_start..] {
                observation.condition = format!("(and {changed} {})", observation.condition);
            }
        }
        let body_count = property_errors.len();
        property_errors.extend(view_errors);
        if let Some(index) = Self::reachable_error_site(solver, &property_errors, true)? {
            let site = &property_errors[index];
            let error = located(&site.span, &site.message);
            return Ok(Some(if index < body_count {
                super::jobs::runtime_error(error)
            } else {
                tool_error(error)
            }));
        }
        if errors_only {
            return Ok(None);
        }
        self.capture_outside_tlc_warning(solver)?;
        let query = if job.kind == "reach" {
            target
        } else if job.kind == "assert" {
            format!("(not {target})")
        } else if let Some(changed) = &changed {
            format!("(and {changed} (not {target}))")
        } else {
            format!("(not {target})")
        };
        solver.push()?;
        solver.assert(&query)?;
        let status = solver.check_sat()?;
        let trace = if status == Sat::Sat {
            Some(self.decode_trace(solver, depth + usize::from(job.step), false)?)
        } else {
            None
        };
        solver.pop()?;
        match status {
            Sat::Sat => Ok(Some(CheckResult {
                actual: if job.kind == "reach" {
                    trace::Actual::Witness
                } else {
                    trace::Actual::Counterexample
                },
                trace,
                error: None,
                warnings: vec![],
                runtime_error: false,
            })),
            Sat::Unsat => Ok(None),
            Sat::Unknown(reason) => Err(solver.limit_message(&reason)),
        }
    }

    pub(super) fn read_view(&mut self, depth: usize) -> Result<(), String> {
        let Some(spec_name) = self.spec_name.clone() else {
            return Ok(());
        };
        let Some(index) = self
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == spec_name)
        else {
            return Ok(());
        };
        let Some(DefinitionKind::Spec {
            view: Some(view), ..
        }) = self.definitions[index]
        else {
            return Ok(());
        };
        let Some(DefinitionKind::Value(expression)) = self.definitions[view.0] else {
            return Ok(());
        };
        self.expr(*expression, depth, &mut self.base_environment(), "true")?;
        Ok(())
    }

    pub(super) fn property_term(&mut self, job: &Job, depth: usize) -> Result<String, String> {
        if job.kind == "structural" {
            return Ok("true".into());
        }
        if job.kind == "assert" {
            let assertion = self
                .model
                .assertions
                .iter()
                .position(|assertion| assertion.name == job.property)
                .ok_or_else(|| located(&job.span, "symbolic assertion was not resolved"))?;
            let selector = action_name(depth);
            let failures = self
                .assertion_actions
                .get(&assertion)
                .into_iter()
                .flatten()
                .map(|action| format!("(= {selector} {action})"))
                .collect::<Vec<_>>();
            return Ok(format!("(not {})", or(&failures)));
        }
        self.named_property_term(job.checked_property(), &job.span, depth)
    }

    pub(super) fn named_property_term(
        &mut self,
        name: &str,
        span: &Span,
        depth: usize,
    ) -> Result<String, String> {
        let symbol = self
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == name)
            .map(SymbolId)
            .ok_or_else(|| located(span, "symbolic property was not resolved"))?;
        let expression = match self.definitions[symbol.0] {
            Some(DefinitionKind::Value(expression) | DefinitionKind::Reach(expression)) => {
                *expression
            }
            _ => return Err(located(span, "symbolic property has no expression")),
        };
        Ok(self
            .expr(expression, depth, &mut self.base_environment(), "true")?
            .text)
    }
}
