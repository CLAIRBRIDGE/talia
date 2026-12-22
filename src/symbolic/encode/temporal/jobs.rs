use super::*;

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_temporal_job(
    preparation: &mut Preparation<'_>,
    job: &Job,
    length: usize,
    timeout: Duration,
    memory_limit_mb: usize,
    backend: &Backend,
    save: Option<&Path>,
) -> Result<TemporalResult, String> {
    let mut encoder = preparation.encoder(&job.scenario)?;
    encoder.spec_name = Some(job.spec.clone());
    let mut solver = SmtSolver::start(
        backend,
        timeout.as_millis(),
        memory_limit_mb,
        save.is_some(),
    )?;
    let mut states = None;
    let mut tautology = false;
    let mut stopped_not_checked = false;
    let mut result = (|| {
        encoder.declare_prelude(&mut solver)?;
        let formula = encoder.temporal_formula(job)?;
        if formula.root == FALSE {
            tautology = true;
            return Ok(CheckResult {
                actual: trace::Actual::Holds,
                trace: None,
                error: None,
                warnings: vec![],
                runtime_error: false,
            });
        }
        let instances = encoder.fair_instances()?;
        let live = encoder.has_spec_constraints();
        let stopped = live
            .then(|| encoder.temporal_stopped_form(job))
            .transpose()?;
        let stopped_always = stopped
            .as_ref()
            .map_or(&[][..], |form| form.always.as_slice());
        stopped_not_checked = stopped.as_ref().is_some_and(|form| form.rest);
        encoder.choose_equality_form(
            length + 1,
            Box::new(|encoder, solver| encoder.encode_base(solver).map(drop)),
            Box::new(|encoder, solver| {
                encoder.encode_step(solver, 0)?;
                encoder.write_temporal_atoms(solver, &formula, 0)?;
                encoder.define_fairness(solver, &instances, 0)?;
                if live {
                    encoder.define_live(solver, 0)?;
                }
                Ok(())
            }),
            Box::new(|encoder, _| encoder.compare_frames()),
        );
        if let Some(error) = encoder.assumption_error(&mut solver)? {
            return Ok(tool_error(error));
        }
        let base_errors = encoder.encode_base(&mut solver)?;
        if let Some(error) = encoder.reachable_error(&mut solver, &base_errors)? {
            return Ok(tool_error(error));
        }
        match solver.check_sat()? {
            Sat::Unsat => return Ok(tool_error("initial condition has no state".into())),
            Sat::Unknown(reason) => return Err(solver.limit_message(&reason)),
            Sat::Sat => {}
        }
        encoder.checked_state_depth = Some(0);
        encoder.capture_outside_tlc_warning(&mut solver)?;
        if let Some(found) = encoder.query_stopped_always(&mut solver, stopped_always, 0)? {
            return Ok(found);
        }
        for k in 1..=length {
            let depth = k - 1;
            let step_errors = encoder.encode_step(&mut solver, depth)?;
            if let Some(error) = encoder.reachable_error(&mut solver, &step_errors)? {
                let form = encoder.temporal_stopped_form(job)?;
                for state in 0..=depth {
                    if let Some(found) =
                        encoder.query_stopped_always(&mut solver, &form.always, state)?
                    {
                        return Ok(found);
                    }
                }
                return Ok(tool_error(error));
            }
            encoder.checked_state_depth = Some(k);
            encoder.capture_outside_tlc_warning(&mut solver)?;
            if let Some(found) = encoder.query_stopped_always(&mut solver, stopped_always, k)? {
                return Ok(found);
            }
            if let Some(error) = encoder.define_temporal_atoms(&mut solver, &formula, depth)? {
                return Ok(tool_error(error));
            }
            encoder.capture_outside_tlc_warning(&mut solver)?;
            encoder.define_fairness(&mut solver, &instances, depth)?;
            if live {
                encoder.define_live(&mut solver, depth)?;
            }
            encoder.extend_temporal_formula(&mut solver, &formula, depth)?;
            solver.push()?;
            encoder.assert_lasso(&mut solver, &formula, &instances, k, live)?;
            let status = solver.check_sat()?;
            let found = if status == Sat::Sat {
                Some(encoder.decode_lasso(&mut solver, k)?)
            } else {
                None
            };
            solver.pop()?;
            match status {
                Sat::Sat => {
                    let (trace, decoded) = found.expect("decoded lasso");
                    states = Some(decoded);
                    return Ok(CheckResult {
                        actual: trace::Actual::Counterexample,
                        trace: Some(trace),
                        error: None,
                        warnings: vec![],
                        runtime_error: false,
                    });
                }
                Sat::Unknown(reason) => return Err(solver.limit_message(&reason)),
                Sat::Unsat => {}
            }
        }
        Ok(CheckResult {
            actual: trace::Actual::BoundedHolds,
            trace: None,
            error: None,
            warnings: vec![],
            runtime_error: false,
        })
    })();
    if let Err(error) = &result
        && is_inconclusive(error)
    {
        result = Ok(inconclusive(error.clone()));
    }
    if let Ok(result) = &mut result
        && let Some(warning) = encoder.warning
    {
        result.warnings.push(warning);
    }
    encoder.equality_budget.log();
    if let Some(path) = save {
        solver.save(path)?;
    }
    result.map(|result| TemporalResult {
        result,
        states,
        tautology,
        stopped_not_checked,
    })
}

impl<'a> Encoder<'a> {
    fn temporal_stopped_form(&self, job: &Job) -> Result<core::StoppedForm, String> {
        let expression = self
            .model
            .symbols
            .iter()
            .position(|symbol| {
                symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
            })
            .and_then(|symbol| match self.definitions[symbol] {
                Some(DefinitionKind::Value(expression)) => Some(*expression),
                _ => None,
            })
            .ok_or_else(|| located(&job.span, "temporal property has no expression"))?;
        Ok(self.model.stopped_form(expression, true))
    }

    fn query_stopped_always(
        &mut self,
        solver: &mut SmtSolver,
        always: &[(ExprId, bool)],
        depth: usize,
    ) -> Result<Option<CheckResult>, String> {
        if always.is_empty() {
            return Ok(None);
        }
        let error_start = self.errors.len();
        let mut failures = Vec::with_capacity(always.len());
        for (body, wanted) in always {
            let term = self.expr(*body, depth, &mut self.base_environment(), "true")?;
            failures.push(if *wanted {
                format!("(not {})", term.text)
            } else {
                term.text
            });
        }
        self.declare_pending(solver)?;
        let errors = self.errors.split_off(error_start);
        if let Some(error) = self.reachable_error(solver, &errors)? {
            return Ok(Some(tool_error(error)));
        }
        solver.push()?;
        solver.assert(&or(&failures))?;
        let status = solver.check_sat()?;
        let trace = if status == Sat::Sat {
            Some(self.decode_trace(solver, depth, false)?)
        } else {
            None
        };
        solver.pop()?;
        match status {
            Sat::Sat => Ok(Some(CheckResult {
                actual: trace::Actual::Counterexample,
                trace,
                error: None,
                warnings: vec![],
                runtime_error: false,
            })),
            Sat::Unsat => Ok(None),
            Sat::Unknown(reason) => Err(solver.limit_message(&reason)),
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_refinement_fairness_job(
    preparation: &mut Preparation<'_>,
    job: &Job,
    length: usize,
    timeout: Duration,
    memory_limit_mb: usize,
    backend: &Backend,
    save: Option<&Path>,
) -> Result<TemporalResult, String> {
    let mut encoder = preparation.encoder(&job.scenario)?;
    encoder.spec_name = Some(job.spec.clone());
    let mut solver = SmtSolver::start(
        backend,
        timeout.as_millis(),
        memory_limit_mb,
        save.is_some(),
    )?;
    let mut states = None;
    let mut result = (|| {
        encoder.declare_prelude(&mut solver)?;
        let concrete_fairness = encoder.fair_instances()?;
        let abstract_fairness = encoder.refinement_fair_instances(job)?;
        let live = encoder.has_spec_constraints();
        encoder.choose_equality_form(
            length + 1,
            Box::new(|encoder, solver| encoder.encode_base(solver).map(drop)),
            Box::new(|encoder, solver| {
                encoder.encode_step(solver, 0)?;
                encoder.define_fairness(solver, &concrete_fairness, 0)?;
                encoder.write_refinement_fairness(solver, &abstract_fairness, 0)?;
                if live {
                    encoder.define_live(solver, 0)?;
                }
                Ok(())
            }),
            Box::new(|encoder, solver| {
                encoder.compare_frames()?;
                encoder.assert_refinement_unfair(solver, &abstract_fairness, 1)
            }),
        );
        if let Some(error) = encoder.assumption_error(&mut solver)? {
            return Ok(tool_error(error));
        }
        let base_errors = encoder.encode_base(&mut solver)?;
        if let Some(error) = encoder.reachable_initial_error(&mut solver, &base_errors)? {
            return Ok(tool_error(error));
        }
        match solver.check_sat()? {
            Sat::Unsat => return Ok(tool_error("initial condition has no state".into())),
            Sat::Unknown(reason) => return Err(solver.limit_message(&reason)),
            Sat::Sat => {}
        }
        encoder.checked_state_depth = Some(0);
        encoder.capture_outside_tlc_warning(&mut solver)?;
        for k in 1..=length {
            let depth = k - 1;
            let step_errors = encoder.encode_step(&mut solver, depth)?;
            if let Some(error) = encoder.reachable_error(&mut solver, &step_errors)? {
                return Ok(tool_error(error));
            }
            encoder.checked_state_depth = Some(k);
            encoder.capture_outside_tlc_warning(&mut solver)?;
            encoder.define_fairness(&mut solver, &concrete_fairness, depth)?;
            if let Some(error) =
                encoder.define_refinement_fairness(&mut solver, &abstract_fairness, depth)?
            {
                return Ok(tool_error(error));
            }
            if live {
                encoder.define_live(&mut solver, depth)?;
            }
            solver.push()?;
            let formula = Formula::new();
            encoder.assert_lasso(&mut solver, &formula, &concrete_fairness, k, live)?;
            encoder.assert_refinement_unfair(&mut solver, &abstract_fairness, k)?;
            let status = solver.check_sat()?;
            let found = if status == Sat::Sat {
                Some(encoder.decode_lasso(&mut solver, k)?)
            } else {
                None
            };
            solver.pop()?;
            match status {
                Sat::Sat => {
                    let (trace, decoded) = found.expect("decoded refinement fairness lasso");
                    states = Some(decoded);
                    return Ok(CheckResult {
                        actual: trace::Actual::Counterexample,
                        trace: Some(trace),
                        error: None,
                        warnings: vec![],
                        runtime_error: false,
                    });
                }
                Sat::Unknown(reason) => return Err(solver.limit_message(&reason)),
                Sat::Unsat => {}
            }
        }
        Ok(CheckResult {
            actual: trace::Actual::BoundedHolds,
            trace: None,
            error: None,
            warnings: vec![],
            runtime_error: false,
        })
    })();
    if let Err(error) = &result
        && is_inconclusive(error)
    {
        result = Ok(inconclusive(error.clone()));
    }
    if let Ok(result) = &mut result
        && let Some(warning) = encoder.warning
    {
        result.warnings.push(warning);
    }
    encoder.equality_budget.log();
    if let Some(path) = save {
        solver.save(path)?;
    }
    result.map(|result| TemporalResult {
        result,
        states,
        tautology: false,
        stopped_not_checked: false,
    })
}
