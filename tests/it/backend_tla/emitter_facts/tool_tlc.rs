use super::*;
use crate::support;
use std::time::Duration;
use talia::trace;

fn error_text(error: Option<&str>) -> String {
    let error = error.unwrap_or_default();
    for start in ["Talia ", "talia internal"] {
        if let Some(at) = error.find(start) {
            let rest = &error[at..];
            return rest.split('"').next().unwrap_or(rest).to_string();
        }
    }
    error.chars().filter(|c| !c.is_ascii_digit()).collect()
}

type Job = (String, trace::Actual, Option<u64>, String);

fn run(
    checked: &check::Checked,
    passes: backend::TlaPasses,
    strict_tla: bool,
) -> Result<(Vec<Job>, usize), String> {
    let compilation = compile_fixture(checked, passes, strict_tla);
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        checked,
        Duration::from_secs(60),
        false,
    )
    .map_err(|error| format!("TLC did not run: {error}"))?;
    let jobs = report
        .jobs
        .iter()
        .map(|job| {
            (
                job.property.clone(),
                job.actual.clone(),
                job.states,
                error_text(job.error.as_deref()),
            )
        })
        .collect();
    let unforced = report
        .warnings
        .iter()
        .filter(|warning| {
            matches!(
                warning.kind,
                trace::WarningKind::LazyValue | trace::WarningKind::UnreadArgument
            )
        })
        .count();
    Ok((jobs, unforced))
}

#[test]
fn must_fail_models_give_the_same_result_on_both_texts() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "must_fail_models_give_the_same_result_on_both_texts",
    ) {
        return;
    }
    let all = fixtures();
    let workers = std::thread::available_parallelism()
        .map(|n| n.get().min(4))
        .unwrap_or(1)
        .min(all.len().max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let failures = std::sync::Mutex::new(Vec::<String>::new());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(fixture) = all.get(index) else {
                        break;
                    };
                    let mut local_failures = vec![];
                    let checked = checked(fixture);
                    let mut by_flag = vec![];
                    for strict_tla in [true, false] {
                        let mut results = vec![];
                        for passes in [
                            backend::TlaPasses::default(),
                            backend::TlaPasses::no_proofs(),
                        ] {
                            match run(&checked, passes, strict_tla) {
                                Ok(result) => results.push(result),
                                Err(error) => local_failures
                                    .push(format!("{} ({strict_tla}): {error}", fixture.path)),
                            }
                        }
                        let [(default, warnings), (reference, _)] = results.as_slice() else {
                            continue;
                        };
                        if default != reference {
                            local_failures.push(format!(
                                "{} (strict-tla {strict_tla}): default {default:?}\n  no-proofs {reference:?}",
                                fixture.path
                            ));
                        }
                        by_flag.push((strict_tla, default.clone(), *warnings));
                    }
                    let [(true, on, _), (false, off, warnings)] = by_flag.as_slice() else {
                        if !local_failures.is_empty() {
                            failures.lock().unwrap().extend(local_failures);
                        }
                        continue;
                    };
                    if fixture.holds && !on.iter().all(|job| job.1 == trace::Actual::Holds) {
                        local_failures
                            .push(format!("{}: not every job holds: {on:?}", fixture.path));
                    }
                    if let Some(expect) = &fixture.expect
                        && !on.iter().any(|job| job.3.contains(expect.as_str()))
                    {
                        local_failures
                            .push(format!("{}: no {expect:?} in {on:?}", fixture.path));
                    }
                    match strict_only(fixture) {
                        None if off != on => local_failures.push(format!(
                            "{}: the flag changes the result\n  on {on:?}\n  off {off:?}",
                            fixture.path
                        )),
                        None => {}
                        Some(verdict) => {
                            let stated = |job: &Job| {
                                job.1 == trace::Actual::Holds || format!("{:?}", job.1) == verdict
                            };
                            let lost = fixture.expect.as_ref().is_none_or(|expect| {
                                off.iter().all(|job| !job.3.contains(expect.as_str()))
                            });
                            if !lost || !off.iter().all(stated) || *warnings == 0 {
                                local_failures.push(format!(
                                    "{}: without the flag, not {verdict} with a warning ({warnings}): {off:?}",
                                    fixture.path
                                ));
                            }
                        }
                    }
                    if !local_failures.is_empty() {
                        failures.lock().unwrap().extend(local_failures);
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(
        failures.is_empty(),
        "{} failing models:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
