use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

fn run(path: &str, arguments: &[&str]) -> Option<Value> {
    let path = Path::new(path);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .arg(path.file_name().unwrap())
        .current_dir(path.parent().unwrap())
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).ok()
}

fn tag(value: &Value) -> Option<String> {
    match value {
        Value::Bool(true) => Some("True".into()),
        Value::Bool(false) => Some("False".into()),
        Value::String(name) => Some(name.clone()),
        Value::Object(record) => record.get("record")?.as_str().map(str::to_string),
        _ => None,
    }
}

enum Judged {
    LeftOut(&'static str),
    Covered { steps: usize, misses: Vec<String> },
}

fn judge(path: &str) -> Judged {
    let Some(view) = run(path, &["view", "--json"]) else {
        return Judged::LeftOut("no view");
    };
    let Some(report) = run(
        path,
        &[
            "check",
            "--json",
            "--deterministic",
            "--exact",
            "--graph",
            "--max-states",
            "20000",
            "--memory-limit",
            "1024",
        ],
    ) else {
        return Judged::LeftOut("no report");
    };
    if report["jobs"].as_array().into_iter().flatten().any(|job| {
        job.get("view").is_some_and(|value| !value.is_null())
            || job.get("symmetry").is_some_and(|value| !value.is_null())
    }) {
        return Judged::LeftOut("a view or symmetry");
    }
    let graph = &report["graph"];
    if !graph.is_object() {
        return Judged::LeftOut("no graph");
    }
    let variables: Vec<&str> = graph["variables"]
        .as_array()
        .unwrap()
        .iter()
        .map(|name| name.as_str().unwrap())
        .collect();
    let paths = graph["paths"].as_array().unwrap();
    let values = graph["values"].as_array().unwrap();
    let states = graph["states"].as_array().unwrap();
    let actions: Vec<&str> = graph["actions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|action| action["action"].as_str().unwrap())
        .collect();
    let edges: Vec<usize> = graph["edges"]
        .as_array()
        .unwrap()
        .iter()
        .map(|value| value.as_u64().unwrap() as usize)
        .collect();
    let value_at = |state: usize, path: usize| -> Option<&Value> {
        let index = states[state][path].as_u64()? as usize;
        values[path].get(index)
    };
    let mut steps = 0;
    let mut misses = BTreeSet::new();
    for machine in view["machines"].as_array().unwrap() {
        let name = machine["state"].as_str().unwrap();
        let Some(variable) = variables.iter().position(|v| *v == name) else {
            continue;
        };
        let mut slots: BTreeMap<Vec<String>, Vec<(usize, bool)>> = BTreeMap::new();
        for (index, path) in paths.iter().enumerate() {
            if path["variable"].as_u64() != Some(variable as u64) {
                continue;
            }
            let path_steps = path["steps"].as_array().unwrap();
            let keys: Vec<String> = path_steps
                .iter()
                .take_while(|step| step.get("key").is_some())
                .map(|step| step["key"].to_string())
                .collect();
            let leaf = keys.len() == path_steps.len();
            slots.entry(keys).or_default().push((index, leaf));
        }
        let machine_edges = machine["edges"].as_array().unwrap();
        for chunk in edges.chunks(3) {
            let (before, after, action) = (chunk[0], chunk[1], actions[chunk[2]]);
            for (key, slot) in &slots {
                let read = |state: usize| -> Option<String> {
                    slot.iter().find_map(|(path, leaf)| {
                        let value = value_at(state, *path)?;
                        if *leaf {
                            tag(value)
                        } else {
                            let record = paths[*path]["steps"][key.len()]["record"].as_str()?;
                            Some(record.to_string())
                        }
                    })
                };
                let (Some(from), Some(to)) = (read(before), read(after)) else {
                    continue;
                };
                let changed = slot
                    .iter()
                    .any(|(path, _)| value_at(before, *path) != value_at(after, *path));
                if !changed {
                    continue;
                }
                steps += 1;
                let covered = machine_edges.iter().any(|edge| {
                    edge["action"] == action
                        && (edge["from"] == from.as_str() || edge["from"] == "any")
                        && edge["preserves"] != true
                        && ((edge["to"]["kind"] == "state" && edge["to"]["name"] == to.as_str())
                            || edge["to"]["kind"] == "any")
                });
                if !covered {
                    misses.insert(format!(
                        "{name}{}: {from} -> {to} by {action}",
                        if key.is_empty() {
                            String::new()
                        } else {
                            format!("[{}]", key.join(", "))
                        }
                    ));
                }
            }
        }
    }
    Judged::Covered {
        steps,
        misses: misses.into_iter().collect(),
    }
}

fn empty_deltas(path: &str) -> Vec<String> {
    let Some(view) = run(path, &["view", "--json"]) else {
        return vec!["no view".into()];
    };
    let empty = |edge: &Value, field: &str| edge[field].as_array().is_none_or(Vec::is_empty);
    let states: Vec<&str> = view["state"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| state["name"].as_str().unwrap())
        .collect();
    let mut faults = Vec::new();
    for machine in view["machines"].as_array().unwrap() {
        for edge in machine["edges"].as_array().unwrap() {
            for field in ["delta", "delta_full"] {
                for write in edge[field].as_array().into_iter().flatten() {
                    let target = write["target"].as_str().unwrap();
                    let name = target.split(['[', '\'', ' ']).next().unwrap();
                    if !states.contains(&name) {
                        faults.push(format!(
                            "{}: {field} of {} names {target}, not a state",
                            machine["state"], edge["action"]
                        ));
                    }
                }
            }
            if edge["preserves"] != true && (empty(edge, "delta") || empty(edge, "delta_full")) {
                faults.push(format!(
                    "{}: {} -> {} by {} has no writes",
                    machine["state"], edge["from"], edge["to"], edge["action"]
                ));
            }
        }
    }
    faults
}

fn assert_promise(models: &[&str]) {
    let mut failures = Vec::new();
    let mut steps = 0;
    for model in models {
        for fault in empty_deltas(model) {
            failures.push(format!("{model}: {fault}"));
        }
        match judge(model) {
            Judged::LeftOut(reason) => failures.push(format!("{model}: not judged: {reason}")),
            Judged::Covered {
                steps: count,
                misses,
            } => {
                steps += count;
                for miss in misses {
                    failures.push(format!("{model}: {miss}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(steps > 0, "no step changed a drawn variable");
}

const PROMISE: &str = "tests/fixtures/view-tags/promise";

#[test]
fn hostile_shapes_keep_the_promise() {
    let models: Vec<String> = [
        "h01_or",
        "h02_notand",
        "h03_mapkey",
        "h04_derived",
        "h05_ifnext",
        "h06_when",
        "h07_choose",
        "h08_boolmap",
        "h09_nested",
        "h10_boolops",
        "h11_call",
        "h12_match",
        "e03_enummap",
        "e_anon",
        "lock_closed",
    ]
    .iter()
    .map(|name| format!("{PROMISE}/{name}.tal"))
    .chain([
        "tests/fixtures/view-tags/lease/lease_lock.tal".to_string(),
        "tests/fixtures/view-tags/qualified/top.tal".to_string(),
        "tests/fixtures/view-tags/qualified/same_name.tal".to_string(),
    ])
    .collect();
    assert_promise(&models.iter().map(String::as_str).collect::<Vec<_>>());
}

#[test]
fn anonymous_steps_keep_the_promise() {
    assert_promise(&[
        "tests/fixtures/repeated-work/type-ok.tal",
        "tests/fixtures/contracts/bool_reflexive.tal",
        "tests/fixtures/symbolic/key-slots-bool-row.tal",
        "tests/fixtures/instances/lean_instances.tal",
    ]);
}

#[test]
fn enum_machines_keep_the_promise() {
    assert_promise(&[
        "tests/fixtures/card-tuples.tal",
        "tests/fixtures/certificate/parts/enum.tal",
        "tests/fixtures/contracts/asserts.tal",
        "tests/fixtures/contracts/case_forms.tal",
        "tests/fixtures/contracts/deadlock.tal",
        "tests/fixtures/contracts/int_range_tuple_map.tal",
        "tests/fixtures/contracts/range_action_argument_holds.tal",
        "tests/fixtures/contracts/step_invariants.tal",
        "tests/fixtures/emitter-facts/membership/enum_not_equal.tal",
        "tests/fixtures/instances/mapped_declared_type/concrete.tal",
        "tests/fixtures/instances/mapped_imported_type/concrete.tal",
        "tests/fixtures/instances/mapped_parameter_type/concrete.tal",
        "tests/fixtures/instances/module_types.tal",
        "tests/fixtures/liveness/array_lasso.tal",
        "tests/fixtures/modules/used_type_identity/selective.tal",
        "tests/fixtures/modules/used_type_identity/star.tal",
        "tests/fixtures/process/chang_roberts.tal",
        "tests/fixtures/process/dining_philosophers_pcal.tal",
        "tests/fixtures/report-graph/tickets.tal",
        "tests/fixtures/tool-structure.tal",
    ]);
}

#[test]
fn a_model_with_symmetry_is_left_out_by_the_rule() {
    assert!(matches!(
        judge("tests/fixtures/symmetry/multi-orbit.tal"),
        Judged::LeftOut("a view or symmetry")
    ));
}

#[test]
fn every_write_of_a_delta_names_a_state_of_the_model() {
    let mut failures = Vec::new();
    for model in [
        "examples/public/ports/barriers/model.tal",
        "examples/public/ports/locks_auxiliary_vars/lock_hs.tal",
        "examples/public/ports/SpecifyingSystems-TLC/mc_alternating_bit.tal",
        "examples/public/ports/ewd998/ewd998_pcal.tal",
        "tests/fixtures/view-tags/qualified/top.tal",
        "tests/fixtures/view-tags/qualified/same_name.tal",
    ] {
        for fault in empty_deltas(model) {
            failures.push(format!("{model}: {fault}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
