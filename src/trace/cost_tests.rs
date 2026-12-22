use super::*;

#[test]
fn cost_map_diff_retains_first_duplicate_and_right_order() {
    let mut before = (0..20_000)
        .map(|i| (Value::Int(i.to_string()), Value::Bool(false)))
        .collect::<Vec<_>>();
    before.push((Value::Int("0".into()), Value::Bool(true)));
    let after = (0..20_000)
        .rev()
        .map(|i| (Value::Int(i.to_string()), Value::Bool(true)))
        .collect();
    let changes = state_changes(
        &BTreeMap::from([("m".into(), Value::Map(before))]),
        &BTreeMap::from([("m".into(), Value::Map(after))]),
        false,
    );
    assert_eq!(changes.len(), 20_000);
    assert_eq!(changes[0].path, "m[19999]");
    assert_eq!(changes.last().unwrap().path, "m[0]");
    assert!(changes.iter().all(
        |change| change.before == Some(Value::Bool(false)) && change.after == Value::Bool(true)
    ));
}

#[test]
fn cost_tlc_messages_borrow_large_bodies_and_keep_last_count() {
    let body = "payload".repeat(200);
    let mut output = String::new();
    for _ in 0..20_000 {
        output.push_str(&format!(
            "@!@!@STARTMSG 2193:0 @!@!@\n{body}\n@!@!@ENDMSG 2193 @!@!@\n"
        ));
    }
    output.push_str("1,000 distinct states found\n20,000 distinct states found\n");
    let parsed = messages(&output);
    assert_eq!(parsed.len(), 20_000);
    assert!(
        parsed
            .iter()
            .all(|message| message.body == body && message.code == 2193)
    );
    assert_eq!(distinct_states(&output), Some(20_000));
}

#[test]
fn cost_report_groups_keep_first_seen_order() {
    let checked = crate::check::check(crate::parser::parse("cost.tal",
        "state x: Bool\ninit { x = False }\nstep { next {} }\ninvariant safe { x == x }\nspec main {}\n").unwrap()).unwrap();
    let compilation = crate::backend::compile(&checked, "Model").unwrap();
    let mut report = unavailable_report(
        &compilation.artifacts.jobs,
        &checked,
        "tlc",
        None,
        "unavailable",
    );
    let template = report.jobs[0].clone();
    report.jobs = (0..20_000)
        .map(|i| {
            let mut job = template.clone();
            job.spec = format!("spec{i:05}");
            job.scenario = job.spec.clone();
            job.property = format!("p{i:05}");
            job
        })
        .collect();
    let human = report.human();
    assert_eq!(
        human.matches("expected Holds, got ToolError").count(),
        20_000
    );
    assert!(human.find("spec00000").unwrap() < human.find("spec19999").unwrap());
    let json = report.json();
    assert!(json.ends_with("}\n"));
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&json).unwrap()["jobs"]
            .as_array()
            .unwrap()
            .len(),
        20_000
    );
}
