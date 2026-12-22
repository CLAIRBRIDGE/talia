use super::*;

pub(super) fn native(tal: &Path, properties: &[&str], options: &Options) -> Result<Value, String> {
    let mut command = Command::new(&options.talia);
    command
        .arg("check")
        .arg(tal)
        .args([
            "--engine",
            "native",
            "--json",
            "--workers",
            &options.workers.to_string(),
        ])
        .args(["--timeout", &options.timeout.as_secs().max(1).to_string()]);
    for property in properties {
        command.args(["--property", property]);
    }
    let (code, output, errors) = run(
        &mut command,
        "talia",
        options.timeout + Duration::from_secs(30),
    )?;
    Ok(parse_native(code, &output, &errors))
}

pub(super) fn parse_native(code: Option<i32>, output: &str, errors: &str) -> Value {
    match code {
        None => {
            let mut report = serde_json::from_str::<Value>(output)
                .ok()
                .filter(Value::is_object)
                .unwrap_or_else(|| json!({}));
            report["timeout"] = json!(true);
            report
        }
        Some(-1) => json!({"error": "native process terminated by a signal"}),
        Some(_) => serde_json::from_str::<Value>(output)
            .ok()
            .filter(Value::is_object)
            .unwrap_or_else(
                || json!({"error": format!("native report is not JSON: {output}{errors}")}),
            ),
    }
}

pub(super) fn all_of(mut parts: Vec<Outcome>) -> Outcome {
    for verdict in [
        "error",
        "violated",
        "memory",
        "interrupt",
        "depth",
        "timeout",
    ] {
        if let Some(index) = parts.iter().position(|part| part.verdict == verdict) {
            return parts.swap_remove(index);
        }
    }
    if parts.is_empty()
        || (parts[0].verdict == "holds" && parts[0].states.is_none())
        || parts.iter().any(|part| part.states != parts[0].states)
    {
        return Outcome {
            verdict: "error".into(),
            states: None,
            detail: "native property parts have missing or unequal state counts".into(),
        };
    }
    parts.swap_remove(0)
}

pub(in crate::tla_input) fn native_job(report: &Value, property: &str) -> Outcome {
    if let Some(detail) = fault(report) {
        return Outcome {
            verdict: "error".into(),
            states: None,
            detail,
        };
    }
    let job = report["jobs"].as_array().and_then(|jobs| {
        jobs.iter()
            .find(|job| job["property"] == property && selected(job))
    });
    let stop = job
        .and_then(resource_job)
        .or_else(|| resource_job(report))
        .or_else(|| {
            if job.is_none_or(|job| !complete(job) && job["error"].is_null()) {
                resource(report)
            } else {
                None
            }
        });
    if let Some(outcome) = stop
        && !job.is_some_and(|job| {
            (complete(job) && report["incomplete"].is_null())
                || matches!(job["actual"].as_str(), Some("Counterexample" | "Deadlock"))
        })
    {
        return outcome;
    }
    if report["timeout"] == true && !report["jobs"].is_array() {
        return Outcome {
            verdict: "timeout".into(),
            states: None,
            detail: String::new(),
        };
    }
    if let Some(error) = report.get("error").filter(|error| !error.is_null())
        && resource_job(report).is_none()
    {
        return Outcome {
            verdict: "error".into(),
            states: None,
            detail: error.as_str().unwrap_or_default().into(),
        };
    }
    let Some(job) = job else {
        return Outcome {
            verdict: "error".into(),
            states: None,
            detail: format!("no native job {property}"),
        };
    };
    let actual = job["actual"].as_str().unwrap_or_default();
    let states = job["states"].as_u64();
    let mut detail = job["error"]
        .as_str()
        .or(job["reason"].as_str())
        .unwrap_or_default()
        .to_string();
    if report["warnings"].as_array().is_some_and(|warnings| {
        warnings
            .iter()
            .any(|warning| warning["kind"] == "outside_tlc_range")
    }) {
        detail.push_str(&format!("; {OUTSIDE_TLC_RANGE}"));
    }
    let kept_deadlock =
        actual == "Deadlock" && (resource_job(job).is_some() || resource_job(report).is_some());
    if matches!(actual, "Holds" | "Deadlock")
        && !kept_deadlock
        && (!complete(job) || !report["incomplete"].is_null())
    {
        if detail.is_empty() {
            detail = format!(
                "incomplete native job: {} {}",
                job["incomplete"], report["incomplete"]
            );
        }
        return Outcome {
            verdict: "error".into(),
            states: None,
            detail,
        };
    }
    if actual == "ToolError" && timeout_error(&detail) {
        return Outcome {
            verdict: "timeout".into(),
            states: None,
            detail,
        };
    }
    match actual {
        "Holds" => Outcome {
            verdict: "holds".into(),
            states,
            detail,
        },
        "Counterexample" => Outcome {
            verdict: "violated".into(),
            states: None,
            detail,
        },
        "Deadlock" => Outcome {
            verdict: "deadlock".into(),
            states: None,
            detail,
        },
        "Timeout" => Outcome {
            verdict: "timeout".into(),
            states: None,
            detail,
        },
        "ToolError" if detail.contains(": assumption is false") => Outcome {
            verdict: "violated".into(),
            states: None,
            detail,
        },
        other => Outcome {
            verdict: "error".into(),
            states: None,
            detail: format!("{other}: {detail}"),
        },
    }
}

pub(super) const OUTSIDE_TLC_RANGE: &str =
    "values exceed TLC's 32-bit range; TLC cannot cross-check this model";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SharedForm {
    Clean,
    Timeout,
    Isolate,
}

fn timeout_error(error: &str) -> bool {
    matches!(
        super::errors::runtime_message(error).unwrap_or(error),
        "native exploration timed out" | "native liveness checking timed out"
    ) || error == crate::trace::LIVENESS_CUT_TIMEOUT
        || error.starts_with("the search stopped at the timeout;")
}

fn selected(job: &Value) -> bool {
    job["reason"] != "not selected"
}

fn complete(job: &Value) -> bool {
    matches!(
        job["actual"].as_str(),
        Some("Holds" | "Counterexample" | "Deadlock")
    ) && job["error"].is_null()
        && job["incomplete"].is_null()
        && !job["reason"].as_str().is_some_and(|reason| {
            reason.starts_with(crate::trace::SEARCH_STOPPED_REASON)
                || reason.contains("the search stopped at a runtime error")
        })
}

pub(super) fn shared_form(report: &Value, properties: &[(String, String)]) -> SharedForm {
    if resource(report).is_some() && fault(report).is_none() {
        return SharedForm::Timeout;
    }
    let Some(jobs) = report["jobs"].as_array() else {
        return if report["timeout"] == true {
            SharedForm::Timeout
        } else {
            SharedForm::Isolate
        };
    };
    if !report["error"].is_null() || !report["incomplete"].is_null() {
        return SharedForm::Isolate;
    }
    if jobs.iter().filter(|job| selected(job)).any(|job| {
        matches!(
            job["actual"].as_str(),
            Some("ToolError" | "NotChecked" | "NotRun")
        ) && !timeout_error(job["error"].as_str().unwrap_or_default())
            || ["error", "reason"].iter().any(|field| {
                job[*field]
                    .as_str()
                    .is_some_and(|text| text.contains("the search stopped at a runtime error"))
            })
    }) {
        return SharedForm::Isolate;
    }
    let is_timeout = |job: &Value| {
        job["actual"] == "Timeout" || job["error"].as_str().is_some_and(timeout_error)
    };
    if jobs
        .iter()
        .filter(|job| selected(job))
        .any(|job| !complete(job) && !is_timeout(job))
    {
        return SharedForm::Isolate;
    }
    if report["timeout"] == true || jobs.iter().filter(|job| selected(job)).any(is_timeout) {
        return SharedForm::Timeout;
    }
    let names = properties
        .iter()
        .map(|(_, name)| name.as_str())
        .chain(std::iter::once("<structural>"));
    if names.into_iter().any(|name| {
        !jobs
            .iter()
            .any(|job| job["property"] == name && selected(job) && complete(job))
    }) {
        return SharedForm::Isolate;
    }
    SharedForm::Clean
}

pub(super) fn shared_job(report: &Value, property: &str, timeout: bool) -> Outcome {
    if fault(report).is_some() || resource(report).is_some() {
        return native_job(report, property);
    }
    if timeout {
        let job = report["jobs"].as_array().and_then(|jobs| {
            jobs.iter()
                .find(|job| job["property"] == property && selected(job))
        });
        let decided = job.is_some_and(|job| complete(job) || job["actual"] == "Counterexample");
        if !decided {
            return Outcome {
                verdict: "timeout".into(),
                states: None,
                detail: "the shared native run ran out of time before this job was decided".into(),
            };
        }
    }
    native_job(report, property)
}

pub(super) fn structural_failure(report: &Value) -> bool {
    report["jobs"].as_array().is_some_and(|jobs| {
        jobs.iter()
            .any(|job| job["property"] == "<structural>" && job["actual"] == "Counterexample")
    })
}

fn resource_job(job: &Value) -> Option<Outcome> {
    let reason = job["reason"].as_str().unwrap_or_default();
    let error = job["error"].as_str().unwrap_or_default();
    let message = super::errors::runtime_message(error).unwrap_or(error);
    let verdict = if reason == crate::trace::MEMORY_STOP_REASON
        || message.starts_with("spill disk limit reached at")
        || error.starts_with("the search stopped at the memory limit;")
        || error.starts_with("the search stopped at a runtime error: spill disk limit reached at")
    {
        "memory"
    } else if reason == "interrupted"
        || error == "native exploration interrupted by Ctrl-C"
        || error == "native exploration interrupted by SIGTERM"
        || error.starts_with("the search stopped at an interrupt (Ctrl-C or SIGTERM);")
    {
        "interrupt"
    } else if message.starts_with("recursive evaluation exceeded the depth limit of 2048 calls") {
        "depth"
    } else {
        return None;
    };
    Some(Outcome {
        verdict: verdict.into(),
        states: None,
        detail: error.into(),
    })
}

fn resource(report: &Value) -> Option<Outcome> {
    resource_job(report).or_else(|| {
        report["jobs"]
            .as_array()?
            .iter()
            .filter(|job| selected(job))
            .find_map(resource_job)
    })
}

pub(super) fn fault(report: &Value) -> Option<String> {
    if let Some(error) = report["error"].as_str()
        && resource_job(report).is_none()
        && !super::errors::evaluation(error)
    {
        return Some(error.into());
    }
    let jobs = report["jobs"].as_array()?;
    for job in jobs.iter().filter(|job| selected(job)) {
        let error = job["error"].as_str().unwrap_or_default();
        if resource_job(job).is_some() || timeout_error(error) {
            continue;
        }
        if error.starts_with("Talia fault:")
            || job["replay"]["fault"].is_string()
            || (job["actual"] == "ToolError" && !super::errors::evaluation(error))
            || (!error.is_empty()
                && !super::errors::evaluation(error)
                && error != "native exploration timed out"
                && !error.starts_with("the search stopped at the timeout;"))
        {
            return Some(format!("native fault: {error} {}", job["replay"]["fault"]));
        }
    }
    None
}

pub(super) fn required_fault(report: &Value, properties: &[(String, String)]) -> Option<String> {
    let names: Vec<&str> = properties
        .iter()
        .map(|(_, name)| name.as_str())
        .chain(std::iter::once("<structural>"))
        .collect();
    selected_fault(report, &names)
}

pub(super) fn selected_fault(report: &Value, names: &[&str]) -> Option<String> {
    if let Some(detail) = fault(report) {
        return Some(detail);
    }
    if shared_form(report, &[]) == SharedForm::Timeout {
        return None;
    }
    for name in names {
        let outcome = native_job(report, name);
        if outcome.verdict == "error" && !super::errors::evaluation(&outcome.detail) {
            return Some(outcome.detail);
        }
    }
    None
}
