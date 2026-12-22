use super::*;

pub(super) const TLC_CANNOT_CHECK_PROPERTY: &str = "TLC cannot check this property";

const TLC_UNCHECKED_ALWAYS: &str = "TLC cannot check this property: it checks the `always` \
part apart, finds that the rest is always true (message 2253), and stops before it reads \
a state. Write the `always` part as its own property, or check on native or Z3";

const TLC_UNREAD_TAUTOLOGY: &str = "TLC cannot check this property: it finds the temporal \
part always true (message 2253) and stops before it reads a state, and Talia cannot tell \
whether the property has an `always` part that TLC did not check. Check on native or Z3";

pub fn check(
    build: &Build,
    native_model: &core::Model,
    model: &Checked,
    timeout: Duration,
    assumption_check: bool,
) -> Result<Report, String> {
    check_with_memory(
        build,
        native_model,
        model,
        timeout,
        assumption_check,
        JvmBudget {
            total_mb: 512,
            heap_mb: 384,
            direct_mb: 128,
        },
    )
}

pub fn check_with_memory(
    build: &Build,
    native_model: &core::Model,
    model: &Checked,
    timeout: Duration,
    assumption_check: bool,
    memory: JvmBudget,
) -> Result<Report, String> {
    check_with_memory_and_workarounds(
        build,
        native_model,
        model,
        timeout,
        assumption_check,
        memory,
        true,
    )
}

pub fn check_with_memory_and_workarounds(
    build: &Build,
    native_model: &core::Model,
    model: &Checked,
    timeout: Duration,
    assumption_check: bool,
    memory: JvmBudget,
    fold_constant_eventually: bool,
) -> Result<Report, String> {
    check_with_memory_and_options(
        build,
        native_model,
        model,
        timeout,
        assumption_check,
        memory,
        crate::backend::CompileOptions {
            fold_constant_eventually,
            ..Default::default()
        },
    )
}

pub fn check_with_memory_and_options(
    build: &Build,
    native_model: &core::Model,
    model: &Checked,
    timeout: Duration,
    assumption_check: bool,
    memory: JvmBudget,
    options: crate::backend::CompileOptions,
) -> Result<Report, String> {
    check_with_execution_options(
        build,
        native_model,
        model,
        timeout,
        assumption_check,
        memory,
        options,
        TlcExecutionOptions::default(),
    )
}

pub fn check_with_execution_options(
    build: &Build,
    native_model: &core::Model,
    model: &Checked,
    timeout: Duration,
    assumption_check: bool,
    memory: JvmBudget,
    options: crate::backend::CompileOptions,
    execution: TlcExecutionOptions,
) -> Result<Report, String> {
    if let Some(refusal) = crate::backend::tlc_refusal(native_model) {
        return Ok(unavailable_report(
            &build.jobs,
            model,
            "tlc",
            None,
            &refusal,
        ));
    }
    let (java, jar) = match discover() {
        Ok(discovered) => discovered,
        Err(error) => {
            return Ok(unavailable_report(&build.jobs, model, "tlc", None, &error));
        }
    };
    let temporary = TempDir::new()?;
    let module = temporary.0.join(format!("{}.tla", build.module));
    fs::write(&module, &build.source).map_err(|error| error.to_string())?;
    write_additional_modules(&temporary.0, build)?;
    let decoder = Decoder::new(build, model);
    let mut reports = vec![];
    let mut variants = BTreeMap::new();
    let tautologies = std::cell::OnceCell::new();
    let at_2253 = |index: usize| {
        tautologies.get_or_init(|| explore::at_message_2253(native_model, model, &build.jobs))
            [index]
    };
    let holds_at_2253 = |index: usize| at_2253(index) == explore::At2253::Holds;
    let results = shared_tlc::run(
        &java,
        &jar,
        build,
        &temporary.0,
        timeout,
        memory,
        execution,
        &holds_at_2253,
    )?;
    let generated = std::iter::once(build.module.as_str())
        .chain(build.modules.iter().map(|(name, _)| name.as_str()))
        .collect::<Vec<_>>();
    let mut named_invariants = std::collections::BTreeSet::new();
    for (index, job) in build.jobs.iter().enumerate() {
        let result = match &results[index] {
            Ok(result) => result,
            Err(error) => {
                reports.push(unavailable_job(job, "tlc", None, error));
                reports.extend(
                    build.jobs[index + 1..]
                        .iter()
                        .map(|job| unavailable_job(job, "tlc", None, error)),
                );
                break;
            }
        };
        let guarded;
        let mut result: &CommandResult = result;
        if !result.interrupted
            && !result.timed_out
            && tlc_output::tautology_parsed(&messages(&result.output), job)
            && !holds_at_2253(index)
        {
            match tlc_guard::run_with_guard(
                &java,
                &jar,
                build,
                job,
                index,
                &temporary.0,
                timeout,
                memory,
                execution,
            ) {
                Some(Ok(rerun)) => {
                    guarded = rerun;
                    result = &guarded;
                }
                Some(Err(error)) => {
                    reports.push(unavailable_job(job, "tlc", None, &error));
                    continue;
                }
                None => {}
            }
        }
        let parsed = messages(&result.output);
        let (mut actual, mut error) = if result.interrupted {
            (
                Actual::ToolError,
                Some(format!(
                    "Java/TLC interrupted by {}; the process was terminated",
                    interrupt_name()
                )),
            )
        } else {
            let (actual, error) = tlc_output::classify_in(
                result.returncode,
                result.timed_out,
                &parsed,
                job,
                build
                    .tlc_property_sites
                    .get(&job.checked_operator)
                    .map_or(&[], Vec::as_slice),
            );
            let located = tlc_text::has_located_error(&parsed);
            (
                actual,
                error.map(|text| {
                    if located {
                        let shown = |raw: &str| {
                            let mut value = decoder.value(raw);
                            translate_value_names(&mut value, &model.names);
                            value.human()
                        };
                        tlc_text::located_error(&parsed, &shown).unwrap_or(text)
                    } else {
                        tlc_text::name_generated_modules(&text, &generated)
                    }
                }),
            )
        };
        if actual == Actual::Timeout {
            error = Some(tlc_output::timeout_text(&result.output, memory.total_mb));
        }
        if actual == Actual::Counterexample
            && job.kind == "temporal"
            && parsed.iter().any(|message| {
                message.severity == 1
                    && matches!(message.code, 2107 | 2110)
                    && tlc_output::violated_invariant(message.body)
                        == Some(job.checked_operator.as_str())
            })
        {
            named_invariants.insert(job.name.as_str());
        }
        let stopped_at_tautology = !result.interrupted
            && actual == Actual::Holds
            && tlc_output::tautology_parsed(&parsed, job);
        if stopped_at_tautology && !holds_at_2253(index) {
            actual = Actual::ToolError;
            error = Some(match at_2253(index) {
                explore::At2253::PartNotChecked => TLC_UNCHECKED_ALWAYS.into(),
                _ => TLC_UNREAD_TAUTOLOGY.into(),
            });
        }
        let expected = expectation_name(&job.expected).to_string();
        let mut matched = actual.name() == expected;
        let mut decoded = matches!(
            actual,
            Actual::Counterexample | Actual::Witness | Actual::Deadlock
        )
        .then(|| decode_trace::parse_decoded_messages(&parsed, &decoder))
        .flatten();
        let reconstructed_trace = (decoded.is_none()
            && matches!(actual, Actual::Counterexample | Actual::Witness)
            && tlc_output::constant_false_parsed(&parsed, job))
        .then(|| {
            crate::explore::check(native_model, model, std::slice::from_ref(job))
                .jobs
                .into_iter()
                .next()
                .and_then(|report| report.trace)
        })
        .flatten();
        if let Some(decoded) = &mut decoded {
            super::apalache::name_steps(
                native_model,
                model,
                &job.scenario,
                decoded,
                Some(&decoder),
                (job.kind == "assert").then_some(job.property.as_str()),
            );
            explore::annotate_reconstructed_trace(
                native_model,
                model,
                &job.scenario,
                &mut decoded.trace,
                &decoded.states,
            );
        }
        let diagnosis = (actual == Actual::Counterexample && job.kind == "temporal")
            .then(|| {
                decoded.as_ref().and_then(|decoded| {
                    if stuttering_is_allowed(model, &job.spec, &decoded.trace) {
                        None
                    } else {
                        stuttering_without_fairness(model, &job.spec, &decoded.trace).or_else(
                            || {
                                diagnose_liveness(
                                    native_model,
                                    model,
                                    &job.scenario,
                                    &job.spec,
                                    decoded,
                                )
                            },
                        )
                    }
                })
            })
            .flatten();
        let base_states = distinct_states(&result.output);
        let tautology = stopped_at_tautology && actual == Actual::Holds;
        let dependency_note = (assumption_check
            && !tautology
            && actual == Actual::Holds
            && job.kind == "temporal"
            && !fairness_assumptions(model, &job.spec).is_empty())
        .then(|| base_states.filter(|states| *states > DEPENDENCY_CHECK_STATE_LIMIT))
        .flatten()
        .map(dependency_skipped_note);
        let dependency_result = if assumption_check
            && !tautology
            && actual == Actual::Holds
            && job.kind == "temporal"
            && dependency_note.is_none()
        {
            match assumption_dependencies(
                &java,
                &jar,
                model,
                job,
                timeout,
                memory,
                options,
                &mut variants,
                execution,
            ) {
                Ok(result) => Some(result),
                Err(dependency_error) => {
                    actual = Actual::ToolError;
                    matched = false;
                    error = Some(dependency_error);
                    None
                }
            }
        } else {
            None
        };
        if dependency_result
            .as_ref()
            .is_some_and(|result| result.timed_out)
        {
            actual = Actual::Timeout;
            matched = false;
            error = Some("Java/TLC fairness dependency check timed out and was terminated".into());
        }
        let dependency_interrupted = dependency_result
            .as_ref()
            .is_some_and(|result| result.interrupted);
        if dependency_interrupted {
            actual = Actual::ToolError;
            matched = false;
            error = Some(format!(
                "Java/TLC fairness dependency check was interrupted by {}; the process was terminated",
                interrupt_name()
            ));
        }
        let depends_on = dependency_result
            .map(|result| result.dependencies)
            .unwrap_or_default();
        let job_interrupted = result.interrupted || dependency_interrupted;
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
            trace: decoded.map(|decoded| decoded.trace).or(reconstructed_trace),
            error,
            reason: if job_interrupted {
                Some("interrupted".into())
            } else {
                tautology.then(|| TAUTOLOGY_REASON.into())
            },
            engine: "tlc".into(),
            bound: None,
            states: base_states,
            transitions: None,
            transitions_by_site: vec![],
            diagnosis,
            depends_on,
            incomplete: None,
            dependency_note,
            symmetry: symmetry_report(job, "tlc", base_states),
            view: None,
            index_name: None,
            index_results: vec![],
            replay: None,
        });
        if job_interrupted {
            reports.extend(interrupted_jobs(&build.jobs[index + 1..], "tlc", None));
            break;
        }
    }
    let mut warnings = fairness_warnings(model);
    warnings.extend(unforced_warnings(build));
    let mut report = Report {
        stopped: None,
        jobs: reports,
        warnings,
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: model.names.clone(),
        clauses: tlc_clause_lines(&build.jobs, model),
    };
    let workers = execution.workers;
    let mode = |_: &Job| format!("{workers} worker{}", if workers == 1 { "" } else { "s" });
    explore::replay_traces_with_named_invariants(
        native_model,
        model,
        &build.jobs,
        &mut report,
        &mode,
        &named_invariants,
    );
    explore::name_indexed_jobs(native_model, model, &mut report);
    explore::check_index_names(model, &build.jobs, &mut report, &mode);
    Ok(report)
}

pub(super) fn run_tlc_job(
    java: &str,
    jar: &Path,
    build: &Build,
    job: &Job,
    temporary: &Path,
    timeout: Duration,
    memory: JvmBudget,
    execution: TlcExecutionOptions,
) -> Result<CommandResult, String> {
    let timeout = execution.deadline.map_or(timeout, |deadline| {
        timeout.min(deadline.saturating_duration_since(Instant::now()))
    });
    if timeout.is_zero() {
        return Ok(CommandResult {
            returncode: None,
            timed_out: true,
            interrupted: false,
            output: String::new(),
            signal: None,
            memory_limit_mb: None,
            os_memory_limit: false,
        });
    }
    let module = temporary.join(format!("{}.tla", build.module));
    if !module.exists() {
        fs::write(&module, &build.source).map_err(|error| error.to_string())?;
        write_additional_modules(temporary, build)?;
    }
    let config = temporary.join(format!("{}.cfg", job.name));
    fs::write(&config, &job.config).map_err(|error| error.to_string())?;
    let directory = temporary.join(&job.name);
    fs::create_dir(&directory).map_err(|error| error.to_string())?;
    let java_tmp = directory.join("tmp");
    fs::create_dir(&java_tmp).map_err(|error| error.to_string())?;
    let arguments = vec![
        crate::tooling::java_stack_argument().into(),
        format!("-Xmx{}m", memory.heap_mb),
        format!("-XX:MaxDirectMemorySize={}m", memory.direct_mb),
        "-XX:+UseParallelGC".into(),
        format!("-Djava.io.tmpdir={}", java_tmp.display()),
        "-cp".into(),
        jar.to_string_lossy().into_owned(),
        "tlc2.TLC".into(),
        "-tool".into(),
        "-workers".into(),
        execution.workers.to_string(),
        "-seed".into(),
        "1".into(),
        "-fp".into(),
        "0".into(),
        "-metadir".into(),
        directory.join("states").to_string_lossy().into_owned(),
        "-config".into(),
        config.to_string_lossy().into_owned(),
        module.to_string_lossy().into_owned(),
    ];
    let mut result = run_command(java, &arguments, &directory, timeout, "Java/TLC")?;
    if tlc_output::memory_exhausted(&result.output) {
        result.timed_out = true;
    }
    Ok(result)
}
