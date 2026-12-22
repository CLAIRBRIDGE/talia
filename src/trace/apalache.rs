use super::*;

pub fn check_apalache(
    build: &Build,
    model: &Checked,
    length: usize,
    timeout: Duration,
) -> Result<Report, String> {
    check_apalache_with_memory(
        build,
        model,
        length,
        timeout,
        JvmBudget {
            total_mb: 4096,
            heap_mb: 2048,
            direct_mb: 2048,
        },
    )
}

pub fn check_apalache_with_memory(
    build: &Build,
    model: &Checked,
    length: usize,
    timeout: Duration,
    memory: JvmBudget,
) -> Result<Report, String> {
    let binary = match discover_apalache() {
        Ok(binary) => binary,
        Err(error) => {
            return Ok(unavailable_report(
                &build.jobs,
                model,
                "apalache",
                Some(length),
                &error,
            ));
        }
    };
    let temporary = TempDir::new()?;
    let decoder = Decoder::new(build, model);
    let mut reports = Vec::new();
    let native_model = std::cell::OnceCell::new();
    let runs = shared_apalache::run(&binary, build, &temporary.0, length, timeout, memory)?;
    for (index, job) in build.jobs.iter().enumerate() {
        let expected = expectation_name(&job.expected).to_string();
        if matches!(job.kind.as_str(), "temporal" | "refinement_fairness") {
            reports.push(JobReport {
                property: job.property.clone(),
                kind: job.kind.clone(),
                scenario: job.scenario.clone(),
                spec: job.spec.clone(),
                step: job.step,
                source: job.span.clone(),
                expected,
                actual: Actual::NotChecked,
                matched: false,
                trace: None,
                error: Some("temporal properties are not checked by the Apalache engine".into()),
                reason: None,
                engine: "apalache".into(),
                bound: Some(length),
                states: None,
                transitions: None,
                transitions_by_site: vec![],
                diagnosis: None,
                depends_on: vec![],
                incomplete: None,
                dependency_note: None,
                symmetry: symmetry_report(job, "apalache", None),
                view: None,
                index_name: None,
                index_results: vec![],
                replay: None,
            });
            continue;
        }
        let run = match runs[index].as_ref().expect("non-temporal run") {
            Ok(run) => run,
            Err(error) => {
                reports.push(unavailable_job(job, "apalache", Some(length), error));
                continue;
            }
        };
        let result = &run.result;
        let directory = &run.directory;
        let mut classified_job = job.clone();
        classified_job.config = run.config.clone();
        let (mut actual, mut error) = if result.interrupted {
            (
                Actual::ToolError,
                Some(format!(
                    "Apalache interrupted by {}; the process was terminated",
                    interrupt_name()
                )),
            )
        } else {
            apalache_ranges::refusal(
                classify_apalache(result, &classified_job, &build.runtime_checks),
                build,
            )
        };
        if job.kind != "structural"
            && matches!(actual, Actual::Counterexample | Actual::Witness)
            && apalache_output::apalache_violated_invariant(&result.output, &classified_job)
                == Some("TaliaTypeOK")
        {
            (actual, error) = (
                Actual::ToolError,
                Some(format!(
                    "Apalache reached a state outside the declared types or ranges (the job \"types and ranges\" shows it) before it could check {}",
                    job.property
                )),
            );
        }
        if !result.interrupted
            && let Ok(native_model) =
                native_model.get_or_init(|| crate::backend::resolve::resolve(model))
        {
            let arena = explore::ValueArena::default();
            let explorer = explore::Explorer::new(native_model, model, &arena);
            if let Some(failure) = explorer.false_assumption(&job.scenario) {
                (actual, error) = (Actual::ToolError, Some(failure.to_string()));
            }
        }
        let runtime_error = build
            .runtime_checks
            .iter()
            .any(|check| error.as_deref() == Some(check.message.as_str()));
        let run_failed = reports.iter().any(|report: &JobReport| {
            report.kind == "structural"
                && report.actual == Actual::ToolError
                && (&report.scenario, &report.spec) == (&job.scenario, &job.spec)
        });
        if job.kind == "invariant"
            && job.step
            && !job.mapped_assert()
            && actual == Actual::ToolError
            && !result.interrupted
            && !runtime_error
            && !run_failed
        {
            actual = Actual::NotChecked;
            error = Some("step invariants are not checked by the Apalache engine".into());
        }
        let mut decoded = matches!(
            actual,
            Actual::Counterexample | Actual::Witness | Actual::Deadlock
        )
        .then(|| find_itf_trace(directory, &decoder))
        .flatten();
        if let Some(decoded) = &mut decoded
            && let Ok(native_model) =
                native_model.get_or_init(|| crate::backend::resolve::resolve(model))
        {
            let failed_assert = (job.kind == "assert").then_some(job.property.as_str());
            name_steps(
                native_model,
                model,
                &job.scenario,
                decoded,
                None,
                failed_assert,
            );
            explore::annotate_reconstructed_trace(
                native_model,
                model,
                &job.scenario,
                &mut decoded.trace,
                &decoded.states,
            );
        }
        if actual == Actual::Deadlock {
            (actual, error) = confirm_deadlock(
                native_model
                    .get_or_init(|| crate::backend::resolve::resolve(model))
                    .as_ref()
                    .map_err(ToString::to_string),
                model,
                &job.scenario,
                decoded.as_ref(),
            );
        }
        let trace = decoded.map(|decoded| decoded.trace);
        let matched = actual.name() == expected;
        reports.push(JobReport {
            property: job.property.clone(),
            kind: job.kind.clone(),
            scenario: job.scenario.clone(),
            spec: job.spec.clone(),
            step: job.step,
            source: job.span.clone(),
            expected,
            actual,
            matched,
            trace,
            error,
            reason: result.interrupted.then(|| "interrupted".into()),
            engine: "apalache".into(),
            bound: Some(length),
            states: None,
            transitions: None,
            transitions_by_site: vec![],
            diagnosis: None,
            depends_on: vec![],
            incomplete: None,
            dependency_note: None,
            symmetry: symmetry_report(job, "apalache", None),
            view: None,
            index_name: None,
            index_results: vec![],
            replay: None,
        });
        if result.interrupted {
            reports.extend(interrupted_jobs(
                &build.jobs[index + 1..],
                "apalache",
                Some(length),
            ));
            break;
        }
    }
    let mut report = Report {
        stopped: None,
        jobs: reports,
        warnings: fairness_warnings(model),
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: model.names.clone(),
        clauses: bounded_clause_lines(&build.jobs, model),
    };
    let mode = |_: &Job| format!("length {length}");
    match native_model.get_or_init(|| crate::backend::resolve::resolve(model)) {
        Ok(native_model) => {
            explore::replay_traces(native_model, model, &build.jobs, &mut report, &mode);
            explore::name_indexed_jobs(native_model, model, &mut report);
        }
        Err(error) => {
            explore::replay_without_model(&build.jobs, &mut report, &error.to_string(), &mode)
        }
    }
    explore::check_index_names(model, &build.jobs, &mut report, &mode);
    Ok(report)
}

pub(super) fn name_steps(
    native_model: &core::Model,
    model: &Checked,
    scenario: &str,
    decoded: &mut DecodedTrace,
    tlc_decoder: Option<&Decoder<'_>>,
    failed_assert: Option<&str>,
) {
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(native_model, model, &arena);
    let last = decoded
        .trace
        .steps
        .len()
        .min(decoded.states.len())
        .saturating_sub(1);
    for index in 1..decoded.trace.steps.len().min(decoded.states.len()) {
        let failing = failed_assert.filter(|_| index == last);
        let action = &decoded.trace.steps[index].action;
        let named = !action.name.is_empty();
        if named
            && failing.is_none()
            && !tlc_decoder.is_some_and(|decoder| decoder.is_mixed_dispatch(action))
        {
            continue;
        }
        let (Some(before), Some(after)) = (
            explorer.state_from_trace_values(&decoded.states[index - 1]),
            explorer.state_from_trace_values(&decoded.states[index]),
        ) else {
            continue;
        };
        let Ok(transitions) = explorer.successors(scenario, &before) else {
            continue;
        };
        let actions = transitions
            .iter()
            .filter(|transition| {
                transition.successor == after
                    && (!named || transition.invokes_as(&explorer, action))
                    && failing.is_none_or(|name| transition.fails_assert(&explorer, name))
            })
            .map(|transition| Action {
                name: transition.action_name(&explorer).into(),
                arguments: transition
                    .named_arguments(&explorer)
                    .map(|(name, value)| Argument {
                        name: name.into(),
                        value: explore::trace_value(&explorer, value),
                    })
                    .collect(),
                source: Some((*transition.source).clone()),
            })
            .collect::<Vec<_>>();
        let Some(first) = actions.first() else {
            continue;
        };
        if failing.is_some() {
            decoded.trace.steps[index].action = first.clone();
            continue;
        }
        if actions
            .iter()
            .any(|action| action.name != first.name || action.source != first.source)
        {
            continue;
        }
        if named && first.name == action.name && failing.is_none() {
            continue;
        }
        let arguments = if actions.iter().all(|action| action == first) {
            first.arguments.clone()
        } else {
            vec![]
        };
        decoded.trace.steps[index].action = Action {
            name: first.name.clone(),
            arguments,
            source: first.source.clone(),
        };
    }
}

fn confirm_deadlock(
    native_model: Result<&core::Model, String>,
    model: &Checked,
    scenario: &str,
    decoded: Option<&DecodedTrace>,
) -> (Actual, Option<String>) {
    let untrusted = |why: String| {
        (
            Actual::ToolError,
            Some(format!(
                "Apalache reports a deadlock (\"Found a deadlock\"), but {why}, so the deadlock is not trusted"
            )),
        )
    };
    let native_model = match native_model {
        Ok(native_model) => native_model,
        Err(error) => {
            return untrusted(format!("the native engine cannot load the model: {error}"));
        }
    };
    let Some(values) = decoded.and_then(|decoded| decoded.states.last()) else {
        return untrusted("talia cannot read the trace of the deadlock".into());
    };
    let depth = decoded.map_or(0, |decoded| decoded.states.len() - 1);
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(native_model, model, &arena);
    let Some(state) = explorer.state_from_trace_values(values) else {
        return untrusted(format!(
            "the native engine cannot read the state at step {depth} of its trace"
        ));
    };
    match explorer.steps(scenario, &state) {
        Err(error) => (Actual::ToolError, Some(error.to_string())),
        Ok(steps) if steps.is_empty() => (Actual::Deadlock, None),
        Ok(steps) => untrusted(format!(
            "the native engine finds {} step(s) from the state at step {depth} of its trace",
            steps.len()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn confirm(source: &str, state: Option<(&str, Value)>) -> (Actual, Option<String>) {
        let checked = crate::check::check(crate::parser::parse("m.tal", source).unwrap()).unwrap();
        let native_model = crate::backend::resolve::resolve(&checked).unwrap();
        let decoded = state.map(|(name, value)| DecodedTrace {
            trace: Trace {
                steps: vec![],
                end: None,
                stored: Default::default(),
            },
            states: vec![BTreeMap::from([(name.to_string(), value)])],
        });
        confirm_deadlock(Ok(&native_model), &checked, "", decoded.as_ref())
    }

    #[test]
    fn an_apalache_deadlock_needs_a_native_state_with_no_step_and_no_error() {
        let empty = "state value: Bool\ninit { value = False }\nstep { choose id in set.of() { next { value' = id } } }\nspec main {}\n";
        let (actual, error) = confirm(empty, Some(("value", Value::Bool(false))));
        assert_eq!(actual, Actual::ToolError);
        let error = error.unwrap();
        assert!(
            error.contains("m.tal:3:") && error.contains("choose has no candidates"),
            "{error}"
        );
        let stop = "state x: Int\ninit { x = 0 }\nstep {\n  require x == 0\n  next { x' = 1 }\n}\nspec main {}\n";
        assert_eq!(
            confirm(stop, Some(("x", Value::Int("1".into())))),
            (Actual::Deadlock, None)
        );
        let (actual, error) = confirm(stop, Some(("x", Value::Int("0".into()))));
        assert_eq!(actual, Actual::ToolError);
        let error = error.unwrap();
        assert!(
            error.contains("Found a deadlock") && error.contains("finds 1 step(s)"),
            "{error}"
        );
        let (actual, error) = confirm(stop, None);
        assert_eq!(actual, Actual::ToolError);
        assert!(error.unwrap().contains("cannot read the trace"));
    }
}
