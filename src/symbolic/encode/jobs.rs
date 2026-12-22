use super::*;

#[cfg(test)]
pub(super) fn encode_preview(
    model: &core::Model,
    checked: &Checked,
    job: &Job,
    length: usize,
) -> Result<String, String> {
    let backend = Backend::configured()?;
    let list_bounds = crate::backend::list_bounds::analyze(model, Some(length))
        .map_err(|error| format!("{}: {}", error.name, error.reason))?;
    let mut encoder = Encoder::new(model, checked, &job.scenario, &list_bounds)?;
    encoder.spec_name = Some(job.spec.clone());
    let mut solver = SmtSolver::start(&backend, 60_000, super::DEFAULT_MEMORY_LIMIT_MB, true)?;
    encoder.declare_prelude(&mut solver)?;
    encoder.encode_base(&mut solver)?;
    for depth in 0..length {
        encoder.encode_step(&mut solver, depth)?;
    }
    Ok(solver.transcript().to_string())
}

pub(crate) fn check_job(
    preparation: &mut Preparation<'_>,
    job: &Job,
    length: usize,
    timeout: Duration,
    memory_limit_mb: usize,
    backend: &Backend,
    save: Option<&Path>,
    mut coverage: Option<&mut super::super::structural_errors::Coverage>,
) -> Result<CheckResult, String> {
    use super::super::structural_errors::Coverage;
    let mut encoder = preparation.encoder(&job.scenario)?;
    encoder.spec_name = Some(job.spec.clone());
    let mut solver = SmtSolver::start(
        backend,
        timeout.as_millis(),
        memory_limit_mb,
        save.is_some(),
    )?;
    encoder.choose_equality_form(
        length + 1,
        Box::new(|encoder, solver| encoder.encode_base(solver).map(drop)),
        Box::new(|encoder, solver| {
            encoder.property_term(job, 0)?;
            encoder.declare_pending(solver)?;
            encoder.encode_step(solver, 0).map(drop)
        }),
        Box::new(|_, _| Ok(())),
    );
    let mut first_verdict = None;
    let mut result = (|| {
        crate::memory::symbolic_growth_for_test("before");
        encoder.declare_prelude(&mut solver)?;
        crate::memory::symbolic_growth_for_test("between");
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
        if let Some(refinement) = &job.refinement {
            let error_start = encoder.errors.len();
            let target = encoder.named_property_term(&refinement.init, &job.span, 0)?;
            encoder.declare_pending(&mut solver)?;
            let init_errors = encoder.errors.split_off(error_start);
            if let Some(error) = encoder.reachable_error(&mut solver, &init_errors)? {
                return Ok(runtime_error(error));
            }
            solver.push()?;
            solver.assert(&format!("(not {target})"))?;
            let status = solver.check_sat()?;
            let trace = if status == Sat::Sat {
                Some(encoder.decode_trace(&mut solver, 0, false)?)
            } else {
                None
            };
            solver.pop()?;
            match status {
                Sat::Sat => {
                    let verdict = CheckResult {
                        actual: trace::Actual::Counterexample,
                        trace,
                        error: None,
                        warnings: vec![],
                        runtime_error: false,
                    };
                    if coverage.is_none() || length == 0 {
                        return Ok(verdict);
                    }
                    first_verdict = Some(verdict);
                }
                Sat::Unknown(reason) => return Err(solver.limit_message(&reason)),
                Sat::Unsat => {}
            }
        }
        if !job.step
            && let Some(result) = encoder.query_property(&mut solver, job, 0, false)?
        {
            if coverage.is_none()
                || length == 0
                || result.actual != trace::Actual::Witness
                    && result.actual != trace::Actual::Counterexample
            {
                return Ok(result);
            }
            first_verdict = Some(result);
        }
        let mut extra_coverage = None;
        for depth in 0..length {
            if first_verdict.is_some() && extra_coverage.is_none() {
                extra_coverage = crate::observe::span("symbolic_safety_coverage");
            }
            let step_errors = encoder.encode_step(&mut solver, depth)?;
            if let Some(error) = encoder.reachable_error(&mut solver, &step_errors)? {
                return Ok(tool_error(error));
            }
            encoder.checked_state_depth = Some(depth + 1);
            if first_verdict.is_none() {
                encoder.capture_outside_tlc_warning(&mut solver)?;
            }
            let property_depth = if job.step { depth } else { depth + 1 };
            if let Some(result) =
                encoder.query_property(&mut solver, job, property_depth, first_verdict.is_some())?
            {
                if coverage.is_none()
                    || depth + 1 == length
                    || result.actual == trace::Actual::ToolError
                {
                    return Ok(result);
                }
                first_verdict = Some(result);
            }
        }
        Ok(CheckResult {
            actual: if job.kind == "reach" {
                trace::Actual::BoundedUnreachable
            } else {
                trace::Actual::BoundedHolds
            },
            trace: None,
            error: None,
            warnings: vec![],
            runtime_error: false,
        })
    })();
    if let Some(coverage) = coverage.take()
        && let Ok(result) = &result
    {
        if result.runtime_error
            && let Some(error) = &result.error
        {
            *coverage = Coverage::Error(error.clone());
        } else if result.actual != trace::Actual::ToolError {
            *coverage = Coverage::Complete;
        }
    }
    if let Err(error) = &result
        && is_inconclusive(error)
    {
        result = Ok(inconclusive(error.clone()));
    }
    if let Some(verdict) = first_verdict {
        result = Ok(verdict);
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
    result
}

pub(crate) fn check_inductive_job(
    preparation: &mut Preparation<'_>,
    job: &Job,
    timeout: Duration,
    memory_limit_mb: usize,
    backend: &Backend,
    save: Option<&Path>,
) -> Result<CheckResult, String> {
    let mut encoder = preparation.encoder(&job.scenario)?;
    encoder.spec_name = Some(job.spec.clone());
    let mut solver = SmtSolver::start(
        backend,
        timeout.as_millis(),
        memory_limit_mb,
        save.is_some(),
    )?;
    encoder.choose_equality_form(
        0,
        Box::new(|encoder, solver| {
            encoder.encode_base(solver)?;
            encoder.property_term(job, 0)?;
            encoder.declare_pending(solver)?;
            encoder.declare_state(solver, 0)?;
            let mut environment = encoder.base_environment();
            encoder.assert_assumptions(solver, 0, &mut environment)?;
            encoder.constrain_state_types(solver, 0, &mut environment)?;
            encoder.property_term(job, 0)?;
            encoder.declare_pending(solver)?;
            encoder.encode_step(solver, 0)?;
            encoder.property_term(job, 1)?;
            encoder.declare_pending(solver)
        }),
        Box::new(|_, _| Ok(())),
        Box::new(|_, _| Ok(())),
    );
    let mut result = (|| {
        encoder.declare_prelude(&mut solver)?;
        if let Some(error) = encoder.assumption_error(&mut solver)? {
            return Ok(tool_error(error));
        }

        solver.push()?;
        let base_errors = encoder.encode_base(&mut solver)?;
        if let Some(error) = encoder.reachable_error(&mut solver, &base_errors)? {
            solver.pop()?;
            return Ok(runtime_error(error));
        }
        match solver.check_sat()? {
            Sat::Unsat => {
                solver.pop()?;
                return Ok(tool_error("initial condition has no state".into()));
            }
            Sat::Unknown(reason) => {
                solver.pop()?;
                return Err(solver.limit_message(&reason));
            }
            Sat::Sat => {}
        }
        encoder.checked_state_depth = Some(0);
        if let Some(initial_failure) = encoder.query_property(&mut solver, job, 0, false)? {
            solver.pop()?;
            return Ok(initial_failure);
        }
        solver.pop()?;
        encoder.checked_state_depth = None;

        encoder.errors.clear();
        encoder.observations.clear();
        encoder.declare_state(&mut solver, 0)?;
        let mut environment = encoder.base_environment();
        encoder.assert_assumptions(&mut solver, 0, &mut environment)?;
        let type_errors = encoder.constrain_state_types(&mut solver, 0, &mut environment)?;
        if let Some(error) = encoder.reachable_error(&mut solver, &type_errors)? {
            return Ok(runtime_error(error));
        }
        encoder.checked_state_depth = Some(0);

        let error_start = encoder.errors.len();
        let invariant = encoder.property_term(job, 0)?;
        encoder.read_view(0)?;
        encoder.declare_pending(&mut solver)?;
        let invariant_errors = encoder.errors.split_off(error_start);
        if let Some(error) = encoder.reachable_error(&mut solver, &invariant_errors)? {
            return Ok(runtime_error(error));
        }
        encoder.equality_budget.add_stores(&invariant);
        solver.assert(&invariant)?;

        let mut step_errors = encoder.encode_step(&mut solver, 0)?;
        let error_start = encoder.errors.len();
        let next_invariant = encoder.property_term(job, 1)?;
        encoder.read_view(1)?;
        encoder.declare_pending(&mut solver)?;
        step_errors.extend(encoder.errors.split_off(error_start));
        if let Some(error) = encoder.reachable_error(&mut solver, &step_errors)? {
            return Ok(runtime_error(error));
        }

        solver.push()?;
        solver.assert(&format!("(not {next_invariant})"))?;
        let status = solver.check_sat()?;
        let trace = if status == Sat::Sat {
            Some(encoder.decode_trace(&mut solver, 1, true)?)
        } else {
            None
        };
        solver.pop()?;
        match status {
            Sat::Sat => Ok(CheckResult {
                actual: trace::Actual::NotInductive,
                trace,
                error: None,
                warnings: vec![],
                runtime_error: false,
            }),
            Sat::Unsat => Ok(CheckResult {
                actual: trace::Actual::InductiveHolds,
                trace: None,
                error: None,
                warnings: vec![],
                runtime_error: false,
            }),
            Sat::Unknown(reason) => Err(solver.limit_message(&reason)),
        }
    })();
    if let Err(error) = &result
        && is_inconclusive(error)
    {
        result = Ok(inconclusive(error.clone()));
    }
    encoder.equality_budget.log();
    if let Some(path) = save {
        solver.save(path)?;
    }
    result
}

pub(super) fn tool_error(error: String) -> CheckResult {
    CheckResult {
        actual: trace::Actual::ToolError,
        trace: None,
        error: Some(error),
        warnings: vec![],
        runtime_error: false,
    }
}

pub(super) fn runtime_error(error: String) -> CheckResult {
    CheckResult {
        runtime_error: true,
        ..tool_error(error)
    }
}

pub(super) fn inconclusive(error: String) -> CheckResult {
    CheckResult {
        actual: trace::Actual::Timeout,
        trace: None,
        error: Some(error),
        warnings: vec![],
        runtime_error: false,
    }
}

pub(in crate::symbolic) fn is_inconclusive(error: &str) -> bool {
    error.starts_with("Z3 timeout") || error.starts_with("Z3 exceeded its memory limit")
}
