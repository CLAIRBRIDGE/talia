use super::*;

const PARTS: &str = "tests/fixtures/certificate/parts";

enum Change {
    Spec(&'static str),
    Scenario(&'static str),
    Value(usize, &'static str, Value),
}

fn report_of(model: &str) -> Value {
    talia_report(&Path::new(PARTS).join(model)).unwrap()
}

fn changed(report: &Value, key: (&str, &str, &str), changes: &[Change]) -> Value {
    let (property, spec, scenario) = key;
    let jobs: Vec<Value> = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| {
            job["property"].as_str() == Some(property)
                && job["spec"].as_str() == Some(spec)
                && job["scenario"].as_str() == Some(scenario)
        })
        .cloned()
        .collect();
    assert_eq!(jobs.len(), 1, "one job {key:?} in {report}");
    let mut job = jobs[0].clone();
    for change in changes {
        match change {
            Change::Spec(name) => job["spec"] = serde_json::json!(name),
            Change::Scenario(name) => job["scenario"] = serde_json::json!(name),
            Change::Value(step, path, value) => {
                let steps = job["trace"]["steps"].as_array_mut().unwrap();
                let mut set = false;
                for (index, one) in steps.iter_mut().enumerate().skip(*step) {
                    for change in one["changes"].as_array_mut().unwrap() {
                        if change["path"].as_str() != Some(path) {
                            continue;
                        }
                        if index == *step {
                            change["after"] = value.clone();
                            set = true;
                        } else if set {
                            change["before"] = value.clone();
                        }
                    }
                    if set && index > *step {
                        break;
                    }
                }
                assert!(set, "step {step} changes no {path}: {}", job["trace"]);
            }
        }
    }
    let mut out = report.clone();
    out["jobs"] = serde_json::json!([job]);
    out
}

fn answers(bin: &Path, model: &str, report: &Value, folder: &Path, case: &str) -> Vec<String> {
    let path = folder.join(format!("{case}.json"));
    std::fs::write(&path, report.to_string()).unwrap();
    check_traces(bin, &Path::new(PARTS).join(model), &path)
        .unwrap()
        .into_iter()
        .map(|line| format!("{}: {}", line.job, line.answer))
        .collect()
}

#[test]
fn the_traces_of_the_parts_are_accepted() {
    let Some(bin) = reference_for("the_traces_of_the_parts_are_accepted") else {
        return;
    };
    let folder = out_folder("parts-accepted");
    let cases: [(&str, &[&str]); 6] = [
        ("env.tal", &["small: accepted"]),
        ("specs.tal", &["below_three: accepted"]),
        ("scenario.tal", &["below_three: accepted"]),
        ("enum.tal", &["never_blue: accepted"]),
        ("bool.tal", &["off_at_three: accepted"]),
        ("constraint.tal", &["below_three: accepted"]),
    ];
    let mut wrong = Vec::new();
    for (model, expected) in cases {
        let got = answers(&bin, model, &report_of(model), &folder, model);
        if got != expected {
            wrong.push(format!("{model}: {got:?}, expected {expected:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn changed_claims_of_the_parts_are_rejected() {
    let Some(bin) = reference_for("changed_claims_of_the_parts_are_rejected") else {
        return;
    };
    let folder = out_folder("parts-rejected");
    use serde_json::json;
    let cases: Vec<(&str, &str, (&str, &str, &str), Vec<Change>, &str)> = vec![
        (
            "spec-capped",
            "specs.tal",
            ("below_three", "open", "open"),
            vec![Change::Spec("capped"), Change::Scenario("capped")],
            "below_three: rejected(step 3 leaves state 2, which a failed action constraint stops)",
        ),
        (
            "spec-unknown",
            "specs.tal",
            ("below_three", "open", "open"),
            vec![Change::Spec("nospec")],
            "below_three: rejected(the model has no spec named nospec)",
        ),
        (
            "scenario-not-run",
            "scenario.tal",
            ("below_three", "main", "hi"),
            vec![Change::Scenario("lo")],
            "below_three: rejected(the spec main does not run the scenario lo)",
        ),
        (
            "scenario-unknown",
            "scenario.tal",
            ("below_three", "main", "hi"),
            vec![Change::Scenario("zzz")],
            "below_three: rejected(the model has no scenario zzz)",
        ),
        (
            "scenario-low",
            "scenario.tal",
            ("below_three", "main", "hi"),
            vec![Change::Spec("low"), Change::Scenario("lo")],
            "below_three: rejected(step 3 is not a step of the model from state 2)",
        ),
        (
            "env-jump",
            "env.tal",
            ("small", "main", "main"),
            vec![
                Change::Value(1, "x", json!(2)),
                Change::Value(2, "x", json!(3)),
            ],
            "small: rejected(step 1 is not a step of the model from state 0)",
        ),
        (
            "state-constraint",
            "constraint.tal",
            ("below_three", "open", "open"),
            vec![Change::Spec("bounded"), Change::Scenario("bounded")],
            "below_three: out(model: a spec clause constraint)",
        ),
        (
            "int-true",
            "bool.tal",
            ("off_at_three", "main", "main"),
            vec![Change::Value(1, "n", json!(true))],
            "off_at_three: rejected(the value true of n is no integer)",
        ),
        (
            "int-case",
            "bool.tal",
            ("off_at_three", "main", "main"),
            vec![Change::Value(1, "n", json!("Paid"))],
            "off_at_three: rejected(the value \"Paid\" of n is no integer)",
        ),
        (
            "bool-one",
            "bool.tal",
            ("off_at_three", "main", "main"),
            vec![Change::Value(1, "on", json!(1))],
            "off_at_three: rejected(the value 1 of on is no Boolean)",
        ),
        (
            "bool-case",
            "bool.tal",
            ("off_at_three", "main", "main"),
            vec![Change::Value(1, "on", json!("Paid"))],
            "off_at_three: rejected(the value \"Paid\" of on is no Boolean)",
        ),
        (
            "enum-int",
            "enum.tal",
            ("never_blue", "main", "main"),
            vec![Change::Value(1, "l", json!(1))],
            "never_blue: rejected(the value 1 of l is no case of Light)",
        ),
        (
            "enum-bool",
            "enum.tal",
            ("never_blue", "main", "main"),
            vec![Change::Value(1, "l", json!(true))],
            "never_blue: rejected(the value true of l is no case of Light)",
        ),
        (
            "enum-other-type",
            "enum.tal",
            ("never_blue", "main", "main"),
            vec![Change::Value(1, "l", json!("Pink"))],
            "never_blue: rejected(the value \"Pink\" of l is no case of Light)",
        ),
        (
            "enum-no-case",
            "enum.tal",
            ("never_blue", "main", "main"),
            vec![Change::Value(1, "l", json!("Purple"))],
            "never_blue: rejected(the value \"Purple\" of l is no case of Light)",
        ),
    ];
    let mut reports: BTreeMap<&str, Value> = BTreeMap::new();
    let mut wrong = Vec::new();
    for (case, model, key, changes, expected) in cases {
        let report = reports.entry(model).or_insert_with(|| report_of(model));
        let got = answers(&bin, model, &changed(report, key, &changes), &folder, case);
        if got != [expected] {
            wrong.push(format!("{case}: {got:?}, expected {expected:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
