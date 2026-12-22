use super::*;

fn states_of(trace: &Value) -> Vec<BTreeMap<String, i64>> {
    let mut state = BTreeMap::new();
    let mut out = Vec::new();
    for step in trace["steps"].as_array().unwrap() {
        for change in step["changes"].as_array().unwrap() {
            let path = change["path"].as_str().unwrap().to_string();
            state.insert(path, change["after"].as_i64().unwrap());
        }
        out.push(state.clone());
    }
    out
}

fn trace_with(model: &Value, states: &[BTreeMap<String, i64>], pseudo: bool) -> Value {
    let steps = model["steps"].as_array().unwrap();
    let action = steps.get(1).unwrap_or(&steps[0])["action"].clone();
    let mut out = Vec::new();
    let mut before: Option<&BTreeMap<String, i64>> = None;
    for (index, state) in states.iter().enumerate() {
        let changes: Vec<Value> = state
            .iter()
            .filter(|(path, value)| before.is_none_or(|old| old.get(*path) != Some(value)))
            .map(|(path, value)| {
                serde_json::json!({
                    "path": path,
                    "before": before.and_then(|old| old.get(path)),
                    "after": value,
                })
            })
            .collect();
        out.push(serde_json::json!({
            "index": index,
            "initial": index == 0,
            "action": if index == 0 { steps[0]["action"].clone() } else { action.clone() },
            "changes": changes,
        }));
        before = Some(state);
    }
    if pseudo {
        out.push(serde_json::json!({
            "index": states.len(),
            "initial": false,
            "action": action,
            "changes": [],
        }));
    }
    serde_json::json!({ "steps": out, "end": null })
}

fn x(values: &[i64]) -> Vec<BTreeMap<String, i64>> {
    values
        .iter()
        .map(|value| BTreeMap::from([("x".to_string(), *value)]))
        .collect()
}

fn count_of(values: &[i64]) -> Vec<BTreeMap<String, i64>> {
    values
        .iter()
        .map(|value| BTreeMap::from([("count".to_string(), *value)]))
        .collect()
}

fn answer(
    bin: &Path,
    folder: &Path,
    entry: &str,
    report: &Value,
    job: &str,
    trace: Value,
    case: &str,
) -> String {
    let mut report = report.clone();
    for one in report["jobs"].as_array_mut().unwrap() {
        if one["property"].as_str() == Some(job) {
            one["trace"] = trace.clone();
        }
    }
    let path = folder.join(format!("{case}.json"));
    std::fs::write(&path, report.to_string()).unwrap();
    let lines = check_traces(bin, Path::new(entry), &path).unwrap();
    lines
        .into_iter()
        .find(|line| line.job == job)
        .map(|line| line.answer)
        .unwrap_or_else(|| format!("no line for {job}"))
}

fn job_trace<'a>(report: &'a Value, job: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|one| one["property"].as_str() == Some(job))
        .map(|one| &one["trace"])
        .unwrap_or_else(|| panic!("no job {job}: {report}"))
}

#[test]
fn corrupted_traces_are_rejected() {
    let Some(bin) = reference_for("corrupted_traces_are_rejected") else {
        return;
    };
    let folder = out_folder("corrupt");
    let counter = "tests/fixtures/certificate/counter.tal";
    let deadlock = "tests/fixtures/bounded/deadlock_three.tal";
    let assert = "tests/self/result_logic/repros/assert_deeper.tal";
    let reports: BTreeMap<&str, Value> = [counter, deadlock, assert]
        .into_iter()
        .map(|entry| (entry, talia_report(Path::new(entry)).unwrap()))
        .collect();
    let small = job_trace(&reports[counter], "small");
    assert_eq!(
        states_of(small),
        x(&[0, 1, 2, 3]),
        "the trace of small: {small}"
    );
    let drop = job_trace(&reports[counter], "no_drop");
    assert_eq!(
        states_of(drop),
        x(&[0, 1, 2, 0]),
        "the trace of no_drop: {drop}"
    );
    let two = job_trace(&reports[counter], "two");
    let dead = job_trace(&reports[deadlock], "in_range");
    let eleven = job_trace(&reports[assert], "not_eleven");
    let mut bad_before = small.clone();
    bad_before["steps"][2]["changes"][0]["before"] = serde_json::json!(5);
    let cases: Vec<(&str, &str, Value, &str, &str)> = vec![
        (counter, "small", small.clone(), "control", "accepted"),
        (counter, "two", two.clone(), "control-reach", "accepted"),
        (
            deadlock,
            "in_range",
            dead.clone(),
            "control-deadlock",
            "accepted",
        ),
        (
            assert,
            "not_eleven",
            eleven.clone(),
            "control-assert",
            "accepted",
        ),
        (counter, "no_drop", drop.clone(), "control-step", "accepted"),
        (
            counter,
            "small",
            trace_with(small, &x(&[1, 2, 3]), false),
            "wrong-initial",
            "rejected(state 0 is not the initial state of the model)",
        ),
        (
            counter,
            "small",
            trace_with(small, &x(&[0, 1, 3]), false),
            "illegal-step",
            "rejected(step 2 is not a step of the model from state 1)",
        ),
        (
            counter,
            "small",
            trace_with(small, &x(&[0, 1, 2, 1]), false),
            "last-holds",
            "rejected(the last state does not break the property)",
        ),
        (
            counter,
            "small",
            trace_with(small, &x(&[0, 1, 2]), false),
            "truncated",
            "rejected(the last state does not break the property)",
        ),
        (
            counter,
            "small",
            serde_json::json!({ "steps": [], "end": null }),
            "empty",
            "rejected(the trace has no state)",
        ),
        (
            counter,
            "small",
            bad_before,
            "wrong-before",
            "rejected(step 2 changes x from a value that is not its value in state 1)",
        ),
        (
            counter,
            "two",
            trace_with(two, &x(&[0, 1]), false),
            "reach-truncated",
            "rejected(the last state does not reach the property)",
        ),
        (
            counter,
            "no_drop",
            trace_with(drop, &x(&[0, 1, 2, 1]), false),
            "step-holds",
            "rejected(the last step does not break the property)",
        ),
        (
            deadlock,
            "in_range",
            trace_with(dead, &count_of(&[0, 1, 2]), false),
            "not-dead",
            "rejected(the last state has a step)",
        ),
        (
            assert,
            "not_eleven",
            trace_with(eleven, &x(&[0]), true),
            "assert-holds",
            "rejected(no path from the last state fails the assert)",
        ),
    ];
    let mut failures = Vec::new();
    for (entry, job, trace, case, wanted) in cases {
        let got = answer(&bin, &folder, entry, &reports[entry], job, trace, case);
        eprintln!("{case}: {job} of {entry}: {got}");
        if got != wanted {
            failures.push(format!(
                "{case}: {job} of {entry}: wanted {wanted}, got {got}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn answer_edit(
    bin: &Path,
    folder: &Path,
    entry: &str,
    report: &Value,
    job: &str,
    edit: impl Fn(&mut Value),
    case: &str,
) -> String {
    let mut report = report.clone();
    let mut name = job.to_string();
    for one in report["jobs"].as_array_mut().unwrap() {
        if one["property"].as_str() == Some(job) {
            edit(one);
            name = one["property"].as_str().unwrap_or(job).to_string();
        }
    }
    let path = folder.join(format!("{case}.json"));
    std::fs::write(&path, report.to_string()).unwrap();
    let lines = check_traces(bin, Path::new(entry), &path).unwrap();
    lines
        .into_iter()
        .find(|line| line.job == name)
        .map(|line| line.answer)
        .unwrap_or_else(|| format!("no line for {name}"))
}

#[test]
fn corrupted_claims_are_rejected() {
    let Some(bin) = reference_for("corrupted_claims_are_rejected") else {
        return;
    };
    let folder = out_folder("claims");
    let indexed = "tests/fixtures/certificate/indexed/main.tal";
    let stopped = "tests/fixtures/certificate/stopped.tal";
    let allowed = "tests/fixtures/certificate/allowed_deadlock.tal";
    let counter = "tests/fixtures/certificate/counter.tal";
    let reports: BTreeMap<&str, Value> = [indexed, stopped, allowed, counter]
        .into_iter()
        .map(|entry| (entry, talia_report(Path::new(entry)).unwrap()))
        .collect();
    let cell = job_trace(&reports[indexed], "cs[1].small").clone();
    assert_eq!(
        cell["steps"][1]["changes"][0]["path"], "cs.n[1]",
        "the trace of cs[1].small: {cell}"
    );
    let mut skip = cell.clone();
    skip["steps"] = serde_json::json!([cell["steps"][0].clone(), cell["steps"][1].clone()]);
    skip["steps"][1]["changes"][0]["after"] = serde_json::json!(2);
    let small = job_trace(&reports[stopped], "small").clone();
    assert_eq!(
        states_of(&small),
        x(&[0, 1, 2, 3]),
        "the trace of small: {small}"
    );
    let dead = trace_with(&small, &count_of(&[0, 1, 2]), false);
    let set = |trace: Value| move |job: &mut Value| job["trace"] = trace.clone();
    type Edit = Box<dyn Fn(&mut Value)>;
    let cases: Vec<(&str, &str, Edit, &str, &str)> = vec![
        (
            indexed,
            "cs[1].small",
            Box::new(set(cell.clone())),
            "control-indexed",
            "accepted",
        ),
        (
            indexed,
            "cs[1].small",
            Box::new(set(skip)),
            "indexed-skip",
            "rejected(step 1 is not a step of the model from state 0)",
        ),
        (
            stopped,
            "small",
            Box::new(set(small.clone())),
            "control-stopped",
            "accepted",
        ),
        (
            stopped,
            "small",
            Box::new(set(trace_with(&small, &x(&[0, 1, 2, 3, 4]), false))),
            "out-of-stopped",
            "rejected(step 4 leaves state 3, which a failed action constraint stops)",
        ),
        (
            allowed,
            "fine",
            Box::new(move |job: &mut Value| {
                job["actual"] = serde_json::json!("Deadlock");
                job["trace"] = dead.clone();
            }),
            "allowed-deadlock",
            "rejected(the spec allows a deadlock)",
        ),
        (
            counter,
            "small",
            Box::new(|job: &mut Value| job["property"] = serde_json::json!("absent")),
            "unknown-name",
            "rejected(the reference has no property and no assert named absent)",
        ),
        (
            counter,
            "two",
            Box::new(|job: &mut Value| job["actual"] = serde_json::json!("Counterexample")),
            "wrong-kind",
            "rejected(the job two is a reach, and the trace claims Counterexample)",
        ),
    ];
    let mut failures = Vec::new();
    for (entry, job, edit, case, wanted) in cases {
        let got = answer_edit(&bin, &folder, entry, &reports[entry], job, edit, case);
        eprintln!("{case}: {job} of {entry}: {got}");
        if got != wanted {
            failures.push(format!(
                "{case}: {job} of {entry}: wanted {wanted}, got {got}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
