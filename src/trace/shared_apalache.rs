use super::*;
use std::sync::Arc;

pub(super) struct Run {
    pub(super) result: CommandResult,
    pub(super) directory: PathBuf,
    pub(super) config: String,
}

type Slot = Result<Arc<Run>, String>;

fn single(
    binary: &Path,
    build: &Build,
    job: &Job,
    temporary: &Path,
    length: usize,
    timeout: Duration,
    memory: JvmBudget,
) -> Result<Run, String> {
    let directory = temporary.join(&job.name);
    fs::create_dir(&directory).map_err(|error| error.to_string())?;
    fs::write(
        directory.join(format!("{}.tla", build.module)),
        &build.source,
    )
    .map_err(|error| error.to_string())?;
    write_additional_modules(&directory, build)?;
    let config_name = format!("{}.cfg", job.name);
    let config = if job.step {
        job.config
            .lines()
            .filter(|line| !line.starts_with("PROPERTY ") && !line.starts_with("PROPERTIES "))
            .collect::<Vec<_>>()
            .join("\n")
            + "\n"
    } else {
        job.config.clone()
    };
    fs::write(directory.join(&config_name), config).map_err(|error| error.to_string())?;
    let init_failure = job.refinement.as_ref().and_then(|refinement| {
        let operator = build
            .declarations
            .iter()
            .find(|(name, _, _)| name == &refinement.init)
            .map(|(_, generated, _)| generated)?;
        let arguments = vec![
            format!(
                "--out-dir={}",
                directory.join("_apalache-init-out").display()
            ),
            "check".into(),
            format!("--config={config_name}"),
            "--length=0".into(),
            with_config_invariants(&job.config, operator),
            format!("{}.tla", build.module),
        ];
        let result = run_apalache_command(
            &binary.to_string_lossy(),
            &arguments,
            &directory,
            timeout,
            memory,
        )
        .ok()?;
        let (actual, _) = classify_apalache(&result, job, &build.runtime_checks);
        (!matches!(actual, Actual::Holds | Actual::BoundedHolds)).then_some(result)
    });
    let mut arguments = vec![
        format!("--out-dir={}", directory.join("_apalache-out").display()),
        "check".into(),
        format!("--config={config_name}"),
        format!("--length={length}"),
    ];
    if job.step {
        arguments.push(with_config_invariants(&job.config, &job.checked_operator));
    }
    arguments.push(format!("{}.tla", build.module));
    let result = init_failure.map(Ok).unwrap_or_else(|| {
        run_apalache_command(
            &binary.to_string_lossy(),
            &arguments,
            &directory,
            timeout,
            memory,
        )
    })?;
    Ok(Run {
        result,
        directory,
        config: job.config.clone(),
    })
}

fn with_config_invariants(config: &str, operator: &str) -> String {
    let mut invariants = config
        .lines()
        .filter_map(|line| {
            line.strip_prefix("INVARIANT ")
                .or_else(|| line.strip_prefix("INVARIANTS "))
        })
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>();
    invariants.push(operator);
    format!("--inv={}", invariants.join(","))
}

fn supported(job: &Job) -> bool {
    !matches!(job.kind.as_str(), "temporal" | "refinement_fairness")
}

pub(super) fn run(
    binary: &Path,
    build: &Build,
    temporary: &Path,
    length: usize,
    timeout: Duration,
    memory: JvmBudget,
) -> Result<Vec<Option<Slot>>, String> {
    let mut results = vec![None; build.jobs.len()];
    let mut serial = 0;
    for first in 0..build.jobs.len() {
        let job = &build.jobs[first];
        if results[first].is_some() || !supported(job) {
            continue;
        }
        let key = shared_tlc::base_config(job);
        let mut pending: Vec<_> = (first..build.jobs.len())
            .filter(|&i| {
                let candidate = &build.jobs[i];
                results[i].is_none()
                    && supported(candidate)
                    && (i == first
                        || (!job.step
                            && !candidate.step
                            && job.spec == candidate.spec
                            && shared_tlc::base_config(candidate) == key))
            })
            .collect();
        while !pending.is_empty() {
            let jobs: Vec<_> = pending.iter().map(|&i| &build.jobs[i]).collect();
            let combined = shared_tlc::merged_job(&jobs, serial);
            serial += 1;
            let run = match single(binary, build, &combined, temporary, length, timeout, memory) {
                Ok(run) => Arc::new(run),
                Err(error) => {
                    for &i in &pending {
                        results[i] = Some(Err(error.clone()));
                    }
                    break;
                }
            };
            let invariant =
                apalache_output::apalache_violated_invariant(&run.result.output, &combined);
            if run.result.returncode == Some(12)
                && let Some(invariant) = invariant
            {
                let runtime = build
                    .runtime_checks
                    .iter()
                    .any(|check| check.invariant == invariant);
                if runtime {
                    let scenarios: BTreeSet<_> = pending
                        .iter()
                        .map(|&i| (build.jobs[i].scenario.clone(), build.jobs[i].spec.clone()))
                        .collect();
                    for (i, job) in build.jobs.iter().enumerate() {
                        if supported(job)
                            && results[i].is_none()
                            && scenarios.contains(&(job.scenario.clone(), job.spec.clone()))
                        {
                            results[i] = Some(Ok(run.clone()));
                        }
                    }
                    break;
                }
                let mut completed = vec![];
                for &i in &pending {
                    if build.jobs[i]
                        .config
                        .lines()
                        .filter_map(shared_tlc::check_line)
                        .any(|(_, operators)| operators.contains(&invariant))
                    {
                        results[i] = Some(Ok(run.clone()));
                        completed.push(i);
                    }
                }
                if !completed.is_empty() {
                    pending.retain(|i| !completed.contains(i));
                    continue;
                }
            }
            let (actual, _) = classify_apalache(&run.result, &combined, &build.runtime_checks);
            if pending.len() > 1
                && matches!(
                    actual,
                    Actual::ToolError | Actual::Counterexample | Actual::Witness
                )
                && !run.result.interrupted
            {
                for &i in &pending {
                    let mut job = build.jobs[i].clone();
                    job.name = format!("shared_{serial}");
                    serial += 1;
                    results[i] = Some(
                        single(binary, build, &job, temporary, length, timeout, memory)
                            .map(Arc::new),
                    );
                }
            } else {
                for &i in &pending {
                    results[i] = Some(Ok(run.clone()));
                }
            }
            if run.result.interrupted {
                for (i, slot) in results.iter_mut().enumerate() {
                    if slot.is_none() && supported(&build.jobs[i]) {
                        *slot = Some(Ok(run.clone()));
                    }
                }
                return Ok(results);
            }
            break;
        }
    }
    Ok(results)
}
