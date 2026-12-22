use super::*;

pub use crate::artifact::APALACHE_INDUCTIVE_REFUSAL;

pub const APALACHE_INIT_LINE: &str = "Set the initialization predicate to ";
pub const APALACHE_NEXT_LINE: &str = "Set the transition predicate to ";
const APALACHE_TOO_SHORT: &str = "The outcome is: ExecutionsTooShort";

pub fn check_apalache_inductive(
    model: &Checked,
    jobs: &[Job],
    select: impl FnOnce(Vec<Job>) -> Result<Vec<Job>, String>,
    timeout: Duration,
    memory: JvmBudget,
) -> Result<Report, String> {
    let mut compilation = match crate::backend::compile_apalache_inductive_with_heap(
        model,
        "Model",
        memory.heap_mb,
    ) {
        Ok(compilation) => compilation,
        Err(error) if error.message.starts_with(APALACHE_INDUCTIVE_REFUSAL) => {
            let mut report = unavailable_report(jobs, model, "apalache", None, "");
            for job in &mut report.jobs {
                job.error = Some(error.to_string());
            }
            return Ok(report);
        }
        Err(error) => return Err(error.to_string()),
    };
    compilation.artifacts.jobs = select(std::mem::take(&mut compilation.artifacts.jobs))?;
    check_build(&compilation.artifacts, model, timeout, memory)
}

fn check_build(
    build: &Build,
    model: &Checked,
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
                None,
                &error,
            ));
        }
    };
    let temporary = TempDir::new()?;
    let decoder = Decoder::new(build, model);
    let native_model = std::cell::OnceCell::new();
    let native = || {
        native_model
            .get_or_init(|| crate::backend::resolve::resolve(model))
            .as_ref()
            .ok()
    };
    let mut reports = Vec::new();
    for (index, job) in build.jobs.iter().enumerate() {
        let refused = if job.step {
            Some("--inductive is available only for state invariants")
        } else if job.kind != "invariant" {
            Some("--inductive requires an invariant property")
        } else {
            None
        };
        if let Some(refused) = refused {
            let error = job.span.error(refused).to_string();
            reports.push(unavailable_job(job, "apalache", None, &error));
            continue;
        }
        let directory = temporary.0.join(&job.name);
        fs::create_dir(&directory).map_err(|error| error.to_string())?;
        let (init, next) = match spec_operators(&build.source, &job.config) {
            Ok(operators) => operators,
            Err(error) => {
                reports.push(unavailable_job(job, "apalache", None, &error));
                continue;
            }
        };
        let start = format!("TaliaInductiveStart_{index}");
        fs::write(
            directory.join(format!("{}.tla", build.module)),
            start_source(&build.source, &start, &job.checked_operator)?,
        )
        .map_err(|error| error.to_string())?;
        write_additional_modules(&directory, build)?;
        let run = |name: &str, init: &str, length: usize| -> Result<Run, String> {
            let config = init_next_config(&job.config, init, &next);
            let config_name = format!("{}-{name}.cfg", job.name);
            fs::write(directory.join(&config_name), &config).map_err(|error| error.to_string())?;
            let out = directory.join(format!("_apalache-{name}"));
            let arguments = vec![
                format!("--out-dir={}", out.display()),
                "check".into(),
                format!("--config={config_name}"),
                format!("--length={length}"),
                "--no-deadlock".into(),
                format!("{}.tla", build.module),
            ];
            let result = run_apalache_command(
                &binary.to_string_lossy(),
                &arguments,
                &directory,
                timeout,
                memory,
            )?;
            let mut classified_job = job.clone();
            classified_job.config = config;
            let (actual, error) = classify(&result, &classified_job, build, init, &next, length);
            let trace = (actual == Actual::Counterexample)
                .then(|| find_itf_trace(&out, &decoder))
                .flatten();
            Ok(Run {
                actual,
                error,
                trace,
                interrupted: result.interrupted,
            })
        };
        let mut base = match run("base", &init, 0) {
            Ok(base) => base,
            Err(error) => {
                reports.push(unavailable_job(job, "apalache", None, &error));
                continue;
            }
        };
        if !base.interrupted
            && let Some(native_model) = native()
        {
            let arena = explore::ValueArena::default();
            let explorer = explore::Explorer::new(native_model, model, &arena);
            if let Some(failure) = explorer.false_assumption(&job.scenario) {
                (base.actual, base.error) = (Actual::ToolError, Some(failure.to_string()));
            }
        }
        let outcome = if base.actual != Actual::BoundedHolds {
            base
        } else {
            match run("step", &start, 1) {
                Ok(step) => step.into_step(),
                Err(error) => {
                    reports.push(unavailable_job(job, "apalache", None, &error));
                    continue;
                }
            }
        };
        let mut trace = outcome.trace.map(|mut decoded| {
            if let Some(native_model) = native() {
                super::apalache::name_steps(
                    native_model,
                    model,
                    &job.scenario,
                    &mut decoded,
                    None,
                    None,
                );
            }
            decoded.trace
        });
        if outcome.actual == Actual::NotInductive
            && let Some(pre_state) = trace.as_mut().and_then(|trace| trace.steps.first_mut())
        {
            pre_state.action = Action {
                name: "induction pre-state".into(),
                arguments: vec![],
                source: None,
            };
        }
        let stepped = matches!(
            outcome.actual,
            Actual::InductiveHolds | Actual::NotInductive
        );
        let mut report = inductive_report(job, outcome.actual, trace, outcome.error);
        if stepped {
            report.dependency_note =
                native().and_then(crate::backend::inductive_types::string_start_note);
        }
        if outcome.interrupted {
            report.reason = Some("interrupted".into());
            reports.push(report);
            reports.extend(interrupted_jobs(&build.jobs[index + 1..], "apalache", None));
            break;
        }
        reports.push(report);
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
    let mode = |_: &Job| "--inductive".to_string();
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

struct Run {
    actual: Actual,
    error: Option<String>,
    trace: Option<DecodedTrace>,
    interrupted: bool,
}

impl Run {
    fn into_step(self) -> Self {
        match self.actual {
            Actual::BoundedHolds => Self {
                actual: Actual::InductiveHolds,
                ..self
            },
            Actual::Counterexample => Self {
                actual: Actual::NotInductive,
                ..self
            },
            _ => self,
        }
    }
}

fn classify(
    result: &CommandResult,
    job: &Job,
    build: &Build,
    init: &str,
    next: &str,
    length: usize,
) -> (Actual, Option<String>) {
    if result.interrupted {
        return (
            Actual::ToolError,
            Some(format!(
                "Apalache interrupted by {}; the process was terminated",
                crate::trace::interrupt_name()
            )),
        );
    }
    let (actual, error) =
        apalache_ranges::refusal(classify_apalache(result, job, &build.runtime_checks), build);
    if !matches!(actual, Actual::BoundedHolds | Actual::Counterexample) {
        return (actual, error);
    }
    for (line, operator) in [(APALACHE_INIT_LINE, init), (APALACHE_NEXT_LINE, next)] {
        if !result.output.contains(&format!("{line}{operator} ")) {
            return (
                Actual::ToolError,
                Some(format!(
                    "Apalache did not report \"{line}{operator}\": the run may not have started \
                     where --inductive needs it, so it is no result"
                )),
            );
        }
    }
    if actual == Actual::BoundedHolds && length == 0 && result.output.contains(APALACHE_TOO_SHORT) {
        return (
            Actual::ToolError,
            Some("initial condition has no state".into()),
        );
    }
    if actual == Actual::Counterexample {
        let violated = apalache_output::apalache_violated_invariant(&result.output, job);
        if violated != Some(job.checked_operator.as_str()) {
            let state = violated_state(&result.output);
            return (
                Actual::ToolError,
                Some(if violated == Some("TaliaTypeOK") && state == Some(0) {
                    "the start of the induction step on Apalache has a state outside the \
                     declared types or ranges: a fault of Talia"
                        .into()
                } else {
                    format!(
                        "Apalache reached a state outside the declared types or ranges (the \
                         job \"types and ranges\" shows it), or a String that is none of the \
                         model's string literals (the start set of a String: a fault of \
                         Talia), before it could check {}",
                        job.property
                    )
                }),
            );
        }
    }
    (actual, error)
}

fn violated_state(output: &str) -> Option<usize> {
    output.lines().find_map(|line| {
        let (_, rest) = line.split_once("State ")?;
        let (state, rest) = rest.split_once(':')?;
        rest.contains("state invariant")
            .then(|| state.trim().parse().ok())
            .flatten()
    })
}

fn start_source(source: &str, start: &str, invariant: &str) -> Result<String, String> {
    let module_end = source
        .rfind("\n====")
        .map(|offset| offset + 1)
        .ok_or("generated TLA+ module has no closing delimiter")?;
    let types = crate::artifact::INDUCTIVE_TYPES;
    Ok(format!(
        "{}\\* @type: Bool;\n{start} == {types} /\\ {invariant}\n\n{}",
        &source[..module_end],
        &source[module_end..]
    ))
}

pub(super) fn init_next_config(config: &str, init: &str, next: &str) -> String {
    config
        .lines()
        .map(|line| {
            if line.starts_with("SPECIFICATION ") {
                format!("INIT {init}\nNEXT {next}")
            } else {
                line.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

pub(super) fn spec_operators(source: &str, config: &str) -> Result<(String, String), String> {
    let spec = config
        .lines()
        .find_map(|line| line.strip_prefix("SPECIFICATION "))
        .map(str::trim)
        .ok_or("the Apalache config of the job has no SPECIFICATION")?;
    let unread = || format!("the definition of {spec} in the Apalache module cannot be read");
    let start = source.find(&format!("\n{spec} ==")).ok_or_else(unread)? + spec.len() + 4;
    let body = &source[start..];
    let body = &body[..body.find("\n\n").unwrap_or(body.len())];
    let identifier = |text: &str| {
        let name = text
            .trim_start_matches(|c: char| c == '(' || c.is_whitespace())
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .unwrap_or_default()
            .to_string();
        let defined = !name.is_empty() && source.contains(&format!("\n{name} =="));
        defined.then_some(name)
    };
    let init = identifier(body).ok_or_else(unread)?;
    let (_, next) = body.split_once("[][").ok_or_else(unread)?;
    let next = identifier(next).ok_or_else(unread)?;
    Ok((init, next))
}

fn inductive_report(
    job: &Job,
    actual: Actual,
    trace: Option<Trace>,
    error: Option<String>,
) -> JobReport {
    let expected = expectation_name(&job.expected).to_string();
    let matched =
        actual.name() == expected || (actual == Actual::InductiveHolds && expected == "Holds");
    JobReport {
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
        reason: None,
        engine: "apalache".into(),
        bound: None,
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
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_config_has_init_and_next_and_no_specification() {
        let config = "SPECIFICATION spec_main\nCONSTANT N = 3\nINVARIANTS TaliaTypeOK def_a\n";
        assert_eq!(
            init_next_config(config, "TaliaInductiveStart_0", "Next"),
            "INIT TaliaInductiveStart_0\nNEXT Next\nCONSTANT N = 3\nINVARIANTS TaliaTypeOK def_a\n"
        );
    }

    #[test]
    fn the_spec_operators_are_read_from_the_module() {
        let source = "---- MODULE M ----\nInit == x = 0\n\nTaliaStep_spec_main == x' = x\n\n\
                      \\* @type: Bool;\nspec_main == ((Init /\\ ([][TaliaStep_spec_main]_vars)))\n\n====\n";
        assert_eq!(
            spec_operators(source, "SPECIFICATION spec_main\n"),
            Ok(("Init".into(), "TaliaStep_spec_main".into()))
        );
        assert!(spec_operators(source, "INIT Init\n").is_err());
    }
}
