use super::*;
use std::sync::Arc;

type ResultSlot = Result<Arc<CommandResult>, String>;

pub(super) fn base_config(job: &Job) -> String {
    job.config
        .lines()
        .filter(|line| check_line(line).is_none())
        .map(|line| format!("{line}\n"))
        .collect()
}

pub(super) fn check_line(line: &str) -> Option<(&str, Vec<&str>)> {
    let mut words = line.split_whitespace();
    let kind = match words.next()? {
        "INVARIANT" | "INVARIANTS" => "INVARIANTS",
        "PROPERTY" | "PROPERTIES" => "PROPERTIES",
        _ => return None,
    };
    Some((kind, words.collect()))
}

pub(super) fn merged_job(jobs: &[&Job], serial: usize) -> Job {
    let mut job = jobs[0].clone();
    job.name = format!("shared_{serial}");
    job.config = base_config(&job);
    for kind in ["INVARIANTS", "PROPERTIES"] {
        let mut names = vec![];
        for source in jobs {
            for (line_kind, operators) in source.config.lines().filter_map(check_line) {
                if line_kind == kind {
                    for operator in operators {
                        if !names.contains(&operator) {
                            names.push(operator);
                        }
                    }
                }
            }
        }
        if !names.is_empty() {
            job.config
                .push_str(&format!("{kind} {}\n", names.join(" ")));
        }
    }
    job
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    java: &str,
    jar: &Path,
    build: &Build,
    temporary: &Path,
    timeout: Duration,
    memory: JvmBudget,
    execution: TlcExecutionOptions,
    holds_at_2253: &dyn Fn(usize) -> bool,
) -> Result<Vec<ResultSlot>, String> {
    let mut results: Vec<Option<ResultSlot>> = vec![None; build.jobs.len()];
    let mut serial = 0;
    for first in 0..build.jobs.len() {
        if results[first].is_some() {
            continue;
        }
        let key = base_config(&build.jobs[first]);
        let mut pending: Vec<_> = (first..build.jobs.len())
            .filter(|&i| {
                results[i].is_none()
                    && build.jobs[i].spec == build.jobs[first].spec
                    && base_config(&build.jobs[i]) == key
            })
            .collect();
        while !pending.is_empty() {
            let jobs: Vec<_> = pending.iter().map(|&i| &build.jobs[i]).collect();
            let combined = merged_job(&jobs, serial);
            serial += 1;
            let result = match run_tlc_job(
                java, jar, build, &combined, temporary, timeout, memory, execution,
            ) {
                Ok(result) => Arc::new(result),
                Err(error) => {
                    for slot in &mut results {
                        if slot.is_none() {
                            *slot = Some(Err(error.clone()));
                        }
                    }
                    return Ok(results.into_iter().map(Option::unwrap).collect());
                }
            };
            let parsed = messages(&result.output);
            if tlc_text::has_located_error(&parsed) {
                let scenarios: BTreeSet<_> = pending
                    .iter()
                    .map(|&i| (build.jobs[i].scenario.clone(), build.jobs[i].spec.clone()))
                    .collect();
                for (i, job) in build.jobs.iter().enumerate() {
                    if results[i].is_none()
                        && scenarios.contains(&(job.scenario.clone(), job.spec.clone()))
                    {
                        results[i] = Some(Ok(result.clone()));
                    }
                }
                break;
            }
            if result.interrupted {
                for slot in &mut results {
                    if slot.is_none() {
                        *slot = Some(Ok(result.clone()));
                    }
                }
                return Ok(results.into_iter().map(Option::unwrap).collect());
            }
            let violated = named_violation(&parsed);
            if let Some(operator) = violated.filter(|_| !result.timed_out) {
                let mut completed = vec![];
                for &i in &pending {
                    if build.jobs[i]
                        .config
                        .lines()
                        .filter_map(check_line)
                        .any(|(_, names)| names.contains(&operator))
                    {
                        results[i] = Some(Ok(result.clone()));
                        completed.push(i);
                    }
                }
                if !completed.is_empty() {
                    pending.retain(|i| !completed.contains(i));
                    continue;
                }
            }
            if !result.timed_out && implied_violation(&parsed, &pending, build) {
                let owners: Vec<_> = pending
                    .iter()
                    .copied()
                    .filter(|&i| {
                        build.jobs[i]
                            .config
                            .lines()
                            .filter_map(check_line)
                            .any(|(kind, _)| kind == "PROPERTIES")
                    })
                    .collect();
                for &i in &owners {
                    if owners.len() == 1 {
                        results[i] = Some(Ok(result.clone()));
                        continue;
                    }
                    let mut single = build.jobs[i].clone();
                    single.name = format!("shared_{serial}");
                    serial += 1;
                    results[i] = Some(
                        run_tlc_job(
                            java, jar, build, &single, temporary, timeout, memory, execution,
                        )
                        .map(Arc::new),
                    );
                }
                if !owners.is_empty() {
                    pending.retain(|i| !owners.contains(i));
                    continue;
                }
            }
            let temporal: Vec<_> = pending
                .iter()
                .copied()
                .filter(|&i| {
                    matches!(
                        build.jobs[i].kind.as_str(),
                        "temporal" | "refinement_fairness"
                    )
                })
                .collect();
            if !result.timed_out && !temporal.is_empty() {
                if parsed.iter().any(|message| message.code == 2253) {
                    for &i in &temporal {
                        if holds_at_2253(i) || pending.len() == 1 {
                            results[i] = Some(Ok(result.clone()));
                            continue;
                        }
                        let mut single = build.jobs[i].clone();
                        single.name = format!("shared_{serial}");
                        serial += 1;
                        results[i] = Some(
                            run_tlc_job(
                                java, jar, build, &single, temporary, timeout, memory, execution,
                            )
                            .map(Arc::new),
                        );
                    }
                    pending.retain(|i| !temporal.contains(i));
                    continue;
                }
                if parsed.iter().any(|message| message.code == 2116) {
                    for &i in &temporal {
                        if temporal.len() == 1 {
                            results[i] = Some(Ok(result.clone()));
                            continue;
                        }
                        let mut single = build.jobs[i].clone();
                        single.name = format!("shared_{serial}");
                        serial += 1;
                        results[i] = Some(
                            run_tlc_job(
                                java, jar, build, &single, temporary, timeout, memory, execution,
                            )
                            .map(Arc::new),
                        );
                    }
                    pending.retain(|i| !temporal.contains(i));
                    continue;
                }
            }
            let ambiguous = pending.len() > 1
                && (parsed.iter().any(|message| message.code == 2108)
                    || pending.iter().any(|&i| {
                        tlc_output::classify_parsed(
                            result.returncode,
                            result.timed_out,
                            &parsed,
                            &build.jobs[i],
                        )
                        .0 == Actual::ToolError
                    }));
            if ambiguous && !result.timed_out {
                for &i in &pending {
                    let mut single = build.jobs[i].clone();
                    single.name = format!("shared_{serial}");
                    serial += 1;
                    results[i] = Some(
                        run_tlc_job(
                            java, jar, build, &single, temporary, timeout, memory, execution,
                        )
                        .map(Arc::new),
                    );
                }
            } else {
                for &i in &pending {
                    results[i] = Some(Ok(result.clone()));
                }
                if temporal.len() > 1 && !result.timed_out && result.returncode == Some(0) {
                    for i in temporal {
                        let mut single = build.jobs[i].clone();
                        single.name = format!("shared_{serial}");
                        serial += 1;
                        results[i] = Some(
                            run_tlc_job(
                                java, jar, build, &single, temporary, timeout, memory, execution,
                            )
                            .map(Arc::new),
                        );
                    }
                }
            }
            break;
        }
    }
    let mut failures = BTreeMap::new();
    for (job, slot) in build.jobs.iter().zip(&results) {
        if let Some(Ok(result)) = slot
            && tlc_text::has_located_error(&messages(&result.output))
        {
            failures
                .entry((&job.scenario, &job.spec))
                .or_insert_with(|| result.clone());
        }
    }
    for (index, (job, slot)) in build.jobs.iter().zip(&mut results).enumerate() {
        if let Some(result) = failures.get(&(&job.scenario, &job.spec)) {
            let earlier = matches!(slot, Some(Ok(own))
                if named_violation(&messages(&own.output)).is_some()
                    && trace_states(&own.output) <= trace_states(&result.output));
            let tautology = holds_at_2253(index)
                && matches!(slot, Some(Ok(own))
                    if tlc_output::tautology_parsed(&messages(&own.output), job));
            if !earlier && !tautology {
                *slot = Some(Ok(result.clone()));
            }
        }
    }
    Ok(results.into_iter().map(Option::unwrap).collect())
}

fn named_violation<'a>(parsed: &[tlc_output::Message<'a>]) -> Option<&'a str> {
    for message in parsed.iter().filter(|m| m.severity == 1) {
        for prefix in [
            "Invariant ",
            "The invariant of ",
            "Action property ",
            "Property ",
        ] {
            if let Some(rest) = message.body.strip_prefix(prefix) {
                let (name, tail) = rest.split_once(' ')?;
                if tail.starts_with("is violated") || tail.starts_with("is equal to FALSE") {
                    return Some(name);
                }
            }
        }
    }
    None
}

fn implied_violation(parsed: &[tlc_output::Message<'_>], pending: &[usize], build: &Build) -> bool {
    parsed
        .iter()
        .filter(|message| message.severity == 1 && matches!(message.code, 2107 | 2110))
        .filter_map(|message| tlc_output::violated_invariant(message.body))
        .any(|name| {
            !pending.iter().any(|&i| {
                build.jobs[i]
                    .config
                    .lines()
                    .filter_map(check_line)
                    .any(|(_, names)| names.contains(&name))
            })
        })
}

fn trace_states(output: &str) -> usize {
    messages(output)
        .iter()
        .filter(|message| matches!(message.code, 2216 | 2217))
        .count()
}
