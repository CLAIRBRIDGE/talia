use crate::certificate::reference::{run_reference, run_trace_check, trace_lines};
use serde_json::json;
use std::fmt::Write as _;
use talia::{ast::Span, backend, check, explore, modules, trace};

use super::*;

const TUTORIAL: &str = include_str!("../../../../../docs/learn/tutorial.md");
const PAIRS: [(&str, &str); 2] = [
    ("main", "two_orders"),
    ("warehouse_works", "two_orders_fair"),
];
const INVARIANT: &str = "refunds_only_cancelled";

fn tutorial_model(folder: &Path, broken: bool) -> PathBuf {
    let blocks: Vec<&str> = TUTORIAL
        .split("```talia fragment\n")
        .skip(1)
        .map(|part| part.split_once("\n```").unwrap().0)
        .collect();
    let block = |prefix: &str| {
        let found: Vec<_> = blocks
            .iter()
            .copied()
            .filter(|text| text.starts_with(prefix))
            .collect();
        assert_eq!(found.len(), 1, "one tutorial block starting with {prefix}");
        found[0]
    };
    let mut model = block("type Status {").to_string();
    assert!(model.contains("state status[orders]\n"));
    assert!(model.contains("state refunded[orders]\n"));
    let guard = "  require status[order] == Placed";
    assert_eq!(model.lines().filter(|line| *line == guard).count(), 1);
    if broken {
        model = model.replacen(guard, "  require status[order] != Paid", 1);
    }
    std::fs::write(folder.join("orders.tal"), format!("{model}\n")).unwrap();
    let entry = folder.join("orders-run.tal");
    std::fs::write(
        &entry,
        format!(
            "{}\n\n{}\n",
            block("use orders *"),
            block("spec warehouse_works {")
        ),
    )
    .unwrap();
    entry
}

fn orders_span(file: &Path, model: &str, line: usize, keyword: &str) -> Span {
    let mut lines = model.split_inclusive('\n');
    let start = lines.by_ref().take(line - 1).map(str::len).sum();
    assert!(lines.next().unwrap().starts_with(&format!("{keyword} ")));
    Span {
        file: file.to_str().unwrap().into(),
        line,
        column: 1,
        start,
        end: start + keyword.len(),
        node: None,
    }
}

fn broken_trace(file: &Path, model: &str, key: i64) -> trace::Trace {
    use trace::Value::{Atom, Bool, Int, Map};
    let change = |path: String, before, after| trace::Change {
        path,
        before,
        after,
        via: None,
    };
    let atom = |value: &str| Atom(value.into());
    let fill = |value: trace::Value| {
        Map(vec![
            (Int("1".into()), value.clone()),
            (Int("2".into()), value),
        ])
    };
    let status = |before, after| change(format!("status[{key}]"), Some(atom(before)), atom(after));
    let steps = [
        (
            "init",
            15,
            vec![
                change("status".into(), None, fill(atom("Placed"))),
                change("refunded".into(), None, fill(Bool(false))),
            ],
        ),
        ("pay", 20, vec![status("Placed", "Paid")]),
        (
            "cancel",
            34,
            vec![
                status("Paid", "Cancelled"),
                change(format!("refunded[{key}]"), Some(Bool(false)), Bool(true)),
            ],
        ),
        ("pay", 20, vec![status("Cancelled", "Paid")]),
    ];
    trace::Trace {
        end: None,
        stored: Default::default(),
        steps: steps
            .into_iter()
            .enumerate()
            .map(|(index, (name, line, changes))| {
                let initial = index == 0;
                trace::Step {
                    index,
                    initial,
                    action: trace::Action {
                        name: name.into(),
                        arguments: if initial {
                            vec![]
                        } else {
                            vec![trace::Argument {
                                name: "order".into(),
                                value: Int(key.to_string()),
                            }]
                        },
                        source: Some(orders_span(
                            file,
                            model,
                            line,
                            if initial { "init" } else { "action" },
                        )),
                    },
                    branch: None,
                    changes,
                    mapped: None,
                    fits: None,
                }
            })
            .collect(),
    }
}

fn call(action: &trace::Action) -> String {
    match action.arguments.as_slice() {
        [] => action.name.clone(),
        [argument] => format!("{}({})", action.name, argument.value.human()),
        _ => panic!("unexpected tutorial arguments: {action:?}"),
    }
}

fn assert_native_trace(job: &Value, file: &Path, model: &str) {
    assert_eq!(job["engine"], "native", "{job}");
    assert_eq!(
        job["source"],
        json!(orders_span(file, model, 52, "invariant")),
        "{job}"
    );
    assert_eq!(job["replay"]["checked"], true, "{job}");
    assert_eq!(job["replay"]["steps"], 3, "{job}");
    let key = job["trace"]["steps"][1]["action"]["arguments"][0]["value"]
        .as_i64()
        .unwrap();
    assert!((1..=2).contains(&key), "{job}");
    let expected = broken_trace(file, model, key);
    let steps = job["trace"]["steps"].as_array().unwrap();
    assert_eq!(steps.len(), expected.steps.len(), "{job}");
    assert_eq!(job["trace"]["end"], Value::Null, "{job}");
    for (step, expected) in steps.iter().zip(expected.steps) {
        for (field, value) in [
            ("index", json!(expected.index)),
            ("initial", json!(expected.initial)),
            ("changes", json!(expected.changes)),
        ] {
            assert_eq!(step[field], value, "{step}");
        }
        let action = &step["action"];
        assert_eq!(action["name"], expected.action.name, "{step}");
        assert_eq!(action["source"], json!(expected.action.source), "{step}");
        assert_eq!(action["call"], call(&expected.action), "{step}");
        let args: Vec<_> = expected
            .action
            .arguments
            .iter()
            .map(|arg| json!({"name": arg.name, "value": arg.value, "role": "argument"}))
            .collect();
        assert_eq!(action["arguments"], json!(args), "{step}");
    }
}

fn checked_tutorial(bin: &Path, entry: &Path, broken: bool) {
    let output = certify_with(
        bin,
        entry.to_str().unwrap(),
        &[
            "--engine",
            "native",
            "--workers",
            "1",
            "--memory-limit",
            "2000",
            "--timeout",
            "60",
        ],
    );
    let (report, certificate) = report_of(&output);
    if broken {
        std::fs::write(entry.with_file_name("native.json"), &output.stdout).unwrap();
        assert_eq!(certificate["report_sha256"], checked_hash(&output.stdout));
    }
    let file = entry.with_file_name("orders.tal").canonicalize().unwrap();
    let model = std::fs::read_to_string(&file).unwrap();
    assert_eq!(
        output.status.code(),
        Some(if broken { 1 } else { 0 }),
        "{}",
        text(&output)
    );
    assert_eq!(certificate["rejected"], 0, "{certificate}");
    assert_eq!(certificate["error"], 0, "{certificate}");
    let jobs = report["jobs"].as_array().unwrap();
    let traces = certificate["traces"].as_array().unwrap();
    for (spec, scenario) in PAIRS {
        for property in [INVARIANT, "something_ships"] {
            let matching: Vec<_> = jobs
                .iter()
                .enumerate()
                .filter(|(_, job)| {
                    job["spec"] == spec
                        && job["scenario"] == scenario
                        && job["property"] == property
                })
                .collect();
            assert_eq!(matching.len(), 1, "{spec}/{scenario}/{property}: {report}");
            let (ordinal, job) = matching[0];
            let actual = if property == "something_ships" {
                "Witness"
            } else if broken {
                "Counterexample"
            } else {
                "Holds"
            };
            assert_eq!(job["actual"], actual, "{job}");
            if actual == "Counterexample" {
                assert_native_trace(job, &file, &model);
            }
            if actual != "Holds" {
                let answers: Vec<_> = traces
                    .iter()
                    .filter(|trace| trace["ordinal"].as_u64() == Some(ordinal as u64))
                    .collect();
                assert_eq!(answers.len(), 1, "{certificate}");
                assert_eq!(answers[0]["result"], "accepted", "{}", answers[0]);
            }
        }
    }
    let lassos: Vec<_> = traces
        .iter()
        .filter(|trace| trace["property"] == "paid_orders_leave_paid")
        .collect();
    assert!(!lassos.is_empty(), "{certificate}");
    for trace in lassos {
        assert_eq!(trace["result"], "not_checked", "{trace}");
        assert_eq!(trace["class"], "lasso", "{trace}");
    }
}

fn assert_documented_rows(trace: &trace::Trace) {
    let text = TUTORIAL
        .split_once("## 7. Break a rule on purpose")
        .expect("docs/learn/tutorial.md has no heading `## 7. Break a rule on purpose`")
        .1;
    let block = text
        .split_once("```report\n")
        .expect("section 7 of docs/learn/tutorial.md has no block that opens with ```report")
        .1
        .split_once("```")
        .expect("the report block of section 7 of docs/learn/tutorial.md is not closed")
        .0;
    let lines: Vec<&str> = block.lines().collect();
    let start = lines
        .iter()
        .position(|line| line.starts_with("✗ refunds_only_cancelled"))
        .expect("the documented failing job");
    let end = lines
        .iter()
        .position(|line| line.starts_with("  trace replayed:"))
        .expect("the documented replay line");
    assert!(start < end);
    assert_eq!(
        lines[end],
        "  trace replayed: state 0 is an initial state, the 3 steps are steps of the model, and the last state breaks refunds_only_cancelled"
    );
    let printed = lines[start..end]
        .iter()
        .map(|line| format!("{line}\n"))
        .collect::<String>();
    let (documented_header, printed_rows) = printed.split_once('\n').unwrap();
    let mut rows = String::new();
    for step in &trace.steps {
        let source = step.action.source.as_ref().unwrap();
        let file = Path::new(&source.file)
            .file_name()
            .unwrap()
            .to_str()
            .unwrap();
        writeln!(
            rows,
            "  {} {} ({}:{})",
            step.index,
            call(&step.action),
            file,
            source.line
        )
        .unwrap();
        for change in &step.changes {
            write!(rows, "     {}: ", change.path).unwrap();
            if let Some(before) = &change.before {
                write!(rows, "{} → ", before.human()).unwrap();
            }
            writeln!(rows, "{}", change.after.human()).unwrap();
        }
    }
    assert_eq!(
        documented_header
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
        format!("✗ {INVARIANT}: expected Holds, got Counterexample orders.tal:52")
    );
    assert_eq!(rows, printed_rows);
}

fn displayed_state<'a>(
    explorer: &explore::Explorer<'a>,
    state: &explore::State<'a>,
    names: &modules::NameTable,
) -> std::collections::BTreeMap<String, trace::Value> {
    explorer
        .state_values(state)
        .into_iter()
        .map(|(mut name, mut value)| {
            trace::translate_state_value(&mut name, &mut value, names);
            (name, value)
        })
        .collect()
}

fn assert_documented_path(entry: &Path, trace: &trace::Trace) {
    let provider = modules::DiskProvider::new(entry).unwrap();
    let project = modules::load(&provider, provider.entry()).unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(&compilation.source, &checked, &arena);
    let states = trace::replay_changes(trace).unwrap();
    for (spec, scenario) in PAIRS {
        let mut state = explorer
            .initial_states(scenario)
            .unwrap()
            .into_iter()
            .find(|state| displayed_state(&explorer, state, &checked.names) == states[0])
            .unwrap_or_else(|| panic!("{spec}/{scenario}: documented initial state"));
        for (after, step) in states[1..].iter().zip(&trace.steps[1..]) {
            let next = explorer
                .successors(scenario, &state)
                .unwrap()
                .into_iter()
                .find(|next| {
                    checked.names.display(next.action_name(&explorer)) == step.action.name
                        && next
                            .named_arguments(&explorer)
                            .eq([("order", &explore::Value::Int(1))])
                        && Some(next.source.as_ref()) == step.action.source.as_ref()
                        && &displayed_state(&explorer, &next.successor, &checked.names) == after
                })
                .unwrap_or_else(|| panic!("{spec}/{scenario}: {}", call(&step.action)));
            state = next.successor;
        }
    }
}

#[test]
fn tutorial_untyped_maps_are_certified() {
    let Some(bin) = reference_for("tutorial_untyped_maps_are_certified") else {
        return;
    };
    let folder = out_folder("tutorial-untyped-maps");
    let entry = tutorial_model(&folder, false);
    checked_tutorial(&bin, &entry, false);
}

#[test]
fn tutorial_broken_pay_is_certified() {
    let Some(bin) = reference_for("tutorial_broken_pay_is_certified") else {
        return;
    };
    let folder = out_folder("tutorial-broken-pay");
    let entry = tutorial_model(&folder, true);
    checked_tutorial(&bin, &entry, true);
}

#[test]
fn tutorial_changed_map_traces_are_rejected() {
    let Some(bin) = reference_for("tutorial_changed_map_traces_are_rejected") else {
        return;
    };
    let folder = out_folder("tutorial-changed-maps");
    let entry = tutorial_model(&folder, true);
    let file = folder.join("orders.tal").canonicalize().unwrap();
    let model = std::fs::read_to_string(&file).unwrap();
    let documented = broken_trace(&file, &model, 1);
    assert_documented_rows(&documented);
    assert_documented_path(&entry, &documented);
    let mut wrong_step = documented.clone();
    wrong_step.steps[3].changes[0].after = trace::Value::Atom("Shipped".into());
    let mut extra_key = documented.clone();
    let trace::Value::Map(entries) = &mut extra_key.steps[0].changes[0].after else {
        panic!("expected initial status map");
    };
    entries.push((
        trace::Value::Int("3".into()),
        trace::Value::Atom("Placed".into()),
    ));
    let sources = json!([
        {"file": "orders.tal", "text": model},
        {"file": "orders-run.tal", "text": std::fs::read_to_string(&entry).unwrap()},
    ]);
    let source = orders_span(&file, &model, 52, "invariant");
    for (name, changed, expected) in [
        ("documented-key1", documented, "accepted"),
        (
            "wrong-step",
            wrong_step,
            "rejected(step 3 is not a step of the model from state 2)",
        ),
        (
            "extra-key",
            extra_key,
            "rejected(the trace has a value for status[3], and status has no key 3)",
        ),
    ] {
        let jobs: Vec<_> = PAIRS
            .iter()
            .map(|(spec, scenario)| {
                json!({
                    "property": INVARIANT, "expected": "Holds", "actual": "Counterexample",
                    "engine": "documented-replay", "spec": spec, "scenario": scenario,
                    "source": source, "trace": changed,
                })
            })
            .collect();
        let report = json!({"format": "talia-check-v1", "sources": sources, "jobs": jobs});
        let path = folder.join(format!("{name}.json"));
        std::fs::write(&path, report.to_string()).unwrap();
        let output = run_trace_check(&bin, &entry, &path);
        std::fs::write(path.with_extension("stdout"), &output.stdout).unwrap();
        let answers = trace_lines(&output).unwrap();
        assert_eq!(answers.len(), PAIRS.len(), "{name}");
        for (ordinal, answer) in answers.iter().enumerate() {
            assert_eq!(answer.ordinal, ordinal, "{name}");
            assert_eq!(answer.job, INVARIANT, "{name}");
            assert_eq!(answer.actual, "Counterexample", "{name}");
            assert_eq!(answer.engine, "documented-replay", "{name}");
            assert_eq!(answer.answer, expected, "{name}: {:?}", PAIRS[ordinal]);
        }
    }
}

#[test]
fn tutorial_maps_are_expanded_for_check_two() {
    let Some(bin) = reference_for("tutorial_maps_are_expanded_for_check_two") else {
        return;
    };
    let folder = out_folder("tutorial-check-two");
    let entry = tutorial_model(&folder, true);
    let result = run_reference(&bin, &entry);
    assert!(result.failed.is_none(), "{:?}", result.failed);
    assert!(result.all.is_none(), "{:?}", result.all);
    assert_eq!(result.pairs.len(), 2);
    for (spec, scenario) in PAIRS {
        let jobs = &result.pairs[&(spec.into(), scenario.into())];
        assert_eq!(jobs["refunds_only_cancelled"].0, "Counterexample");
        assert_eq!(jobs["something_ships"].0, "Witness");
    }
}

#[test]
fn whole_map_arguments_are_refused_before_search() {
    let Some(bin) = reference_for("whole_map_arguments_are_refused_before_search") else {
        return;
    };
    let folder = out_folder("map-arguments");
    for (name, declaration) in [
        ("call", "invariant hidden { True || ignore(x) == 0 }"),
        ("enabled", "invariant hidden { True || enabled take(x) }"),
        ("statement", "action hidden { take(x) }"),
        ("index", "invariant hidden { True || m[x].value == 0 }"),
        ("fair", "spec main { fair take(x) }"),
    ] {
        let entry = folder.join(format!("{name}.tal"));
        let step = if name == "fair" {
            "step { take(1) }"
        } else {
            "step { next { x'[1] = 1 } }"
        };
        std::fs::write(
            &entry,
            format!(
                "state x[1..1]: Int\n\
                 init {{ x |-> 0 }}\n\
                 fn ignore(v: Int) -> Int {{ 0 }}\n\
                 action take(v) {{ next {{ x'[1] = v }} }}\n\
                 {step}\n\
                 {declaration}\n"
            ),
        )
        .unwrap();
        let result = run_reference(&bin, &entry);
        assert!(result.failed.is_none(), "{name}: {:?}", result.failed);
        assert_eq!(
            result.all.as_deref(),
            Some("refused(a state map that is used other than as x[k], x'[k] = e and x |-> e)"),
            "{name}"
        );
    }
}
