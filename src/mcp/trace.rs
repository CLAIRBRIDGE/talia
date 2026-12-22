use super::tools::text;
use super::*;

fn unknown(
    name: &str,
    arguments: &serde_json::Map<String, Value>,
    allowed: &[&str],
) -> Option<Value> {
    arguments
        .keys()
        .find(|field| !allowed.contains(&field.as_str()))
        .map(|field| text(format!("{name} has no argument {field:?}"), true))
}

pub(super) fn select(session: &Session, arguments: &serde_json::Map<String, Value>) -> Value {
    if let Some(refused) = unknown("select_trace", arguments, &["job", "scenario", "page"]) {
        return refused;
    }
    let Some(job) = arguments.get("job").and_then(Value::as_str) else {
        return text(
            "select_trace needs job, the name of a check from check".into(),
            true,
        );
    };
    let scenario = match arguments.get("scenario") {
        None => None,
        Some(Value::String(scenario)) => Some(scenario.as_str()),
        Some(_) => return text("scenario must be the name of a scenario".into(), true),
    };
    let revision = session.app.revision();
    let report = match &*session.last_check.lock().unwrap() {
        Some((checked, report)) if *checked == revision => report.clone(),
        Some(_) => {
            return text(
                "The model changed since the last check. Run check again, then select_trace."
                    .into(),
                true,
            );
        }
        None => {
            return text(
                "Run check first: select_trace shows a trace of its report.".into(),
                true,
            );
        }
    };
    let jobs = report["jobs"].as_array().cloned().unwrap_or_default();
    let named: Vec<usize> = (0..jobs.len())
        .filter(|&index| jobs[index]["property"] == job)
        .filter(|&index| scenario.is_none_or(|scenario| jobs[index]["scenario"] == scenario))
        .collect();
    let index = match named.as_slice() {
        [index] => *index,
        [] => {
            let mut names: Vec<&str> = jobs
                .iter()
                .filter_map(|job| job["property"].as_str())
                .filter(|name| *name != "<structural>")
                .collect();
            names.dedup();
            let within = scenario.map_or(String::new(), |scenario| {
                format!(" in scenario {scenario:?}")
            });
            return text(
                format!(
                    "The last check has no check {job:?}{within}. Its checks are {}.",
                    names.join(", ")
                ),
                true,
            );
        }
        _ => {
            return text(
                format!("{job:?} is a check of several scenarios: name one with scenario."),
                true,
            );
        }
    };
    let Some(steps) = jobs[index]["trace"]["steps"]
        .as_array()
        .map(Vec::len)
        .filter(|steps| *steps > 0)
    else {
        return text(
            format!(
                "{job:?} has no counterexample trace: its result is {}.",
                jobs[index]["actual"].as_str().unwrap_or("unknown")
            ),
            true,
        );
    };
    let command = json!({ "action": "select", "report": report, "job": index });
    let answer = views::send(session, arguments, command);
    if answer["isError"] == false {
        *session.selected.lock().unwrap() = Some((revision, steps - 1));
    }
    answer
}

pub(super) fn focus(session: &Session, arguments: &serde_json::Map<String, Value>) -> Value {
    if let Some(refused) = unknown("focus_step", arguments, &["step", "page"]) {
        return refused;
    }
    let revision = session.app.revision();
    let last = match *session.selected.lock().unwrap() {
        Some((selected, last)) if selected == revision => last,
        _ => {
            return text(
                "Call select_trace first: focus_step moves along the trace it put on the page."
                    .into(),
                true,
            );
        }
    };
    match arguments.get("step").and_then(Value::as_u64) {
        Some(step) if step <= last as u64 => views::send(
            session,
            arguments,
            json!({ "action": "step", "index": step }),
        ),
        _ => text(
            format!("step must be an integer from 0 (the initial state) through {last}."),
            true,
        ),
    }
}
