use std::{fs, path::Path, process::Command, sync::atomic::AtomicBool, thread, time::Duration};
use talia::{
    backend, check, explore, modules, parser,
    trace::{Actual, TransitionSiteKind, Value, WarningKind},
};

fn compile_files(files: &[String]) -> (check::Checked, backend::Compilation) {
    let mut declarations = Vec::new();
    for file in files {
        let source = fs::read_to_string(file).unwrap();
        declarations.extend(parser::parse(file, &source).unwrap());
    }
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn compile_entry(entry: &str) -> Result<(check::Checked, backend::Compilation), String> {
    let provider = modules::DiskProvider::new(Path::new(entry))?;
    let project = modules::load(&provider, provider.entry()).map_err(|error| error.to_string())?;
    let checked = check::check_with_names(project.declarations, project.names)
        .map_err(|error| error.to_string())?;
    let compilation = backend::compile(&checked, "Model").map_err(|error| error.to_string())?;
    Ok((checked, compilation))
}

fn accepted_corpus() -> Vec<String> {
    #[derive(serde::Deserialize)]
    #[serde(rename_all = "lowercase")]
    enum Outcome {
        Accept,
        Reject,
    }

    #[derive(serde::Deserialize)]
    struct Case {
        sources: [String; 1],
        outcome: Outcome,
    }

    let manifest = fs::read_to_string("tests/compiler/cases.json").unwrap();
    let cases: Vec<Case> = serde_json::from_str(&manifest).unwrap();
    cases
        .into_iter()
        .filter_map(|case| {
            let [entry] = case.sources;
            match case.outcome {
                Outcome::Accept => Some(entry),
                Outcome::Reject => None,
            }
        })
        .collect()
}

#[test]
fn corpus_entry_loads_imports_but_the_model_alone_is_not_the_entry() {
    let entry = "examples/public/drafts/simple-execution.tal";
    assert!(accepted_corpus().iter().any(|path| path == entry));
    let (_, compilation) = compile_entry(entry).unwrap();
    let jobs = &compilation.artifacts.jobs;
    for scenario in ["two_workers", "three_workers", "five_workers"] {
        assert_eq!(
            jobs.iter().filter(|job| job.scenario == scenario).count(),
            4,
            "{scenario}"
        );
    }
    assert_eq!(jobs.len(), 12);
    let Err(error) = compile_entry("examples/public/drafts/simple.tal") else {
        panic!("the imported model alone compiled as a runnable entry");
    };
    assert!(
        error.contains("parameterized spec needs a scenario supplying its inputs"),
        "{error}"
    );
}

#[test]
fn explorer_runs_every_accepted_compiler_bundle() {
    let cases = accepted_corpus();
    assert!(!cases.is_empty());
    for entry in cases {
        let (checked, compilation) =
            compile_entry(&entry).unwrap_or_else(|error| panic!("{entry}: {error}"));
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_eq!(
            report.jobs.len(),
            compilation.artifacts.jobs.len(),
            "{entry}"
        );
    }
}

#[test]
fn failure_frontier_counts_keep_the_shortest_counterexample() {
    for (port, property, actual, states, steps) in [
        ("general/etest8", "<structural>", Actual::Deadlock, 4, 1),
        (
            "test-model/TraceWithLargeSetOfInitialStatesTest",
            "inv",
            Actual::Counterexample,
            22,
            2,
        ),
        (
            "test-model/LazySetPredDiskStateQueue__b",
            "violated",
            Actual::Counterexample,
            256,
            4,
        ),
    ] {
        let (checked, compilation) =
            compile_files(&[format!("tests/tlc-regression/{port}/model.tal")]);
        let options = explore::Options {
            workers: 1,
            ..Default::default()
        };
        let report = explore::check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &options,
            false,
        );
        let job = report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(job.actual, actual, "{port}");
        assert_eq!(job.states, Some(states), "{port}");
        let trace = job.trace.as_ref().unwrap();
        assert_eq!(trace.steps.len(), steps, "{port}");
        assert!(trace.steps[0].initial, "{port}");
        if property == "inv" {
            assert!(
                trace.steps[1]
                    .changes
                    .iter()
                    .any(|change| change.path == "y" && change.after == Value::Bool(true))
            );
        }
    }
}

fn assert_same_native_report(
    left: &talia::trace::Report,
    right: &talia::trace::Report,
    context: &str,
) {
    assert_eq!(left.jobs.len(), right.jobs.len(), "{context}");
    for (left, right) in left.jobs.iter().zip(&right.jobs) {
        assert_eq!(left.property, right.property, "{context}");
        assert_eq!(left.scenario, right.scenario, "{context}");
        assert_eq!(left.actual, right.actual, "{context}: {}", left.property);
        assert_eq!(left.states, right.states, "{context}: {}", left.property);
        assert_eq!(
            left.transitions, right.transitions,
            "{context}: {}",
            left.property
        );
        assert_eq!(
            left.transitions_by_site, right.transitions_by_site,
            "{context}: {}",
            left.property
        );
        assert_eq!(left.trace, right.trace, "{context}: {}", left.property);
    }
}

fn inline_native_report(file: &str, source: &str) -> talia::trace::Report {
    let declarations = parser::parse(file, source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    explore::check(&compilation.source, &checked, &compilation.artifacts.jobs)
}

#[test]
fn higher_order_named_and_lambda_folds_run_natively() {
    let report = inline_native_report(
        "higher-order-functions.tal",
        include_str!("../../compiler/fixtures/valid/higher-order-functions.tal"),
    );
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn recursive_contracts_and_depth_limit_are_located_native_errors() {
    for (file, source, message) in [
        (
            "decrease.tal",
            "fn grow(n: Int) -> Int\n  decreases n\n{ if n == 0 { 0 } else { grow(n + 1) } }\nstate result: Int\ninit { result = grow(1) }\nstep { next {} }\nspec main {}\n",
            "decrease.tal:3:26: recursive call to 'grow' does not decrease",
        ),
        (
            "requires.tal",
            "fn down(n: Int) -> Int\n  requires n >= 0\n  decreases n\n{ if n == 0 { 0 } else { down(n - 2) } }\nstate result: Int\ninit { result = down(1) }\nstep { next {} }\nspec main {}\n",
            "requires.tal:4:26: recursive call to 'down' violates requires",
        ),
        (
            "depth.tal",
            "fn deep(n: Int) -> Int { if n == 0 { 0 } else { deep(n - 1) } }\nstate result: Int\ninit { result = deep(2050) }\nstep { next {} }\nspec main {}\n",
            "recursive evaluation exceeded the depth limit of 2048 calls",
        ),
        (
            "zero_arity.tal",
            "fn loop() -> Int\n  decreases 0\n{ loop() }\nstate result: Int\ninit { result = loop() }\nstep { next {} }\nspec main {}\n",
            "recursive call to 'loop' does not decrease",
        ),
    ] {
        let report = inline_native_report(file, source);
        assert_eq!(report.jobs[0].actual, Actual::ToolError, "{file}");
        assert!(
            report.jobs[0].error.as_deref().unwrap().contains(message),
            "{file}: {:?}",
            report.jobs[0].error
        );
    }
}

#[test]
fn thousand_element_recursive_sum_runs_from_a_two_megabyte_thread() {
    let values = std::iter::repeat_n("1", 1_000)
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        "fn sum(values: List(Int)) -> Int {{\n  if list.is_empty(values) {{ 0 }} else {{ list.first(values) + sum(list.rest(values)) }}\n}}\nstate total: Int\ninit {{ total = sum(list.of({values})) }}\nstep {{ next {{}} }}\ninvariant correct {{ total == 1000 }}\nspec main {{}}\n"
    );
    let report = thread::Builder::new()
        .name("recursive-sum-2mb".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || inline_native_report("recursive-sum-1000.tal", &source))
        .unwrap()
        .join()
        .unwrap();
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{:#?}",
        report.jobs
    );
}

#[test]
fn native_message_values_compare_fingerprint_and_print_with_constructor_tags() {
    let files = vec!["tests/fixtures/contracts/paxos_messages.tal".to_string()];
    let (checked, compilation) = compile_files(&files);
    let run = |fingerprint| {
        explore::check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &explore::Options {
                workers: 1,
                fingerprint,
                ..Default::default()
            },
            true,
        )
    };
    let exact = run(false);
    let compact = run(true);
    assert_same_native_report(&exact, &compact, "mixed messages");
    assert_eq!(
        exact
            .jobs
            .iter()
            .find(|job| job.property == "ballots_are_nonnegative")
            .unwrap()
            .actual,
        Actual::Holds
    );
    let reach = exact
        .jobs
        .iter()
        .find(|job| job.property == "saw_promise")
        .unwrap();
    assert_eq!(reach.actual, Actual::Witness);
    let initial_messages = reach
        .trace
        .as_ref()
        .unwrap()
        .steps
        .first()
        .unwrap()
        .changes
        .iter()
        .find(|change| change.path == "messages")
        .unwrap();
    let Value::Set(values) = &initial_messages.after else {
        panic!("expected a set of messages: {initial_messages:?}");
    };
    assert!(values.contains(&Value::Record(
        "Prepare".into(),
        vec![("ballot".into(), Value::Int("1".into()))],
    )));
}

#[test]
fn native_tuple_keys_print_as_tuple_syntax_in_traces() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/tuple_graph.tal",
            "--engine",
            "native",
            "--property",
            "n1_reaches_n3",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(
        text.contains("link[(N1, N2)]") || text.contains("link[(N2, N3)]"),
        "{text}"
    );
    assert!(!text.contains("Tuple(["), "{text}");
}

#[test]
fn native_trace_labels_branch_and_update_writes() {
    let report = inline_native_report(
        "tool-structure.tal",
        &fs::read_to_string("tests/fixtures/tool-structure.tal").unwrap(),
    );
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "stays_waiting")
        .unwrap();
    let step = &job.trace.as_ref().unwrap().steps[1];
    assert_eq!(step.action.name, "timeout");
    assert_eq!(step.branch.as_deref(), Some("retries < max_retries"));
    assert_eq!(
        step.changes
            .iter()
            .find(|change| change.path == "rounds")
            .and_then(|change| change.via.as_deref()),
        Some("finish_round")
    );
    let human = report.human();
    assert!(human.contains("timeout [retries < max_retries]"), "{human}");
    assert!(human.contains("rounds: 0 → 1  via finish_round"), "{human}");
    let json = report.json();
    assert!(
        json.contains("\"branch\":\"retries < max_retries\""),
        "{json}"
    );
    assert!(json.contains("\"via\":\"finish_round\""), "{json}");
}

#[test]
fn trace_steps_after_the_first_list_only_changed_variables() {
    let report = inline_native_report(
        "trace-deltas.tal",
        &fs::read_to_string("tests/fixtures/trace-deltas.tal").unwrap(),
    );
    let trace = report.jobs[0].trace.as_ref().unwrap();
    let paths = |index: usize| {
        trace.steps[index]
            .changes
            .iter()
            .map(|change| change.path.as_str())
            .collect::<Vec<_>>()
    };
    assert_eq!(paths(0), ["a", "b", "c"]);
    assert_eq!(paths(1), ["a"]);
    assert_eq!(paths(2), ["a"]);
    let human = report.human();
    assert!(
        human.contains("  1 bump_a (trace-deltas.tal:11)\n     a: 0 → 1\n  2"),
        "{human}"
    );
}

#[test]
fn transition_stats_use_the_innermost_choose_and_fall_back_to_the_action() {
    let nested = inline_native_report(
        "nested_transition_stats.tal",
        r#"state value: Int
init { value = 0 }
action fanout {
  choose outer in 0..1 {
    choose inner in 0..2 {
      next { value' = inner }
    }
  }
}
step { fanout }
spec main {}
"#,
    );
    let sites = &nested.jobs[0].transitions_by_site;
    assert_eq!(nested.jobs[0].transitions, Some(9));
    assert_eq!(sites.len(), 1, "{sites:?}");
    assert_eq!(sites[0].kind, TransitionSiteKind::Choose);
    assert_eq!(sites[0].name, "inner");
    assert_eq!(sites[0].location.line, 5);
    assert_eq!(sites[0].count, 18);
    assert_eq!(sites[0].percent, 100.0);

    let plain = inline_native_report(
        "action_transition_stats.tal",
        r#"state value: Int
init { value = 0 }
action tick { next { value' = (value + 1) % 2 } }
step { tick }
spec main {}
"#,
    );
    let sites = &plain.jobs[0].transitions_by_site;
    assert_eq!(plain.jobs[0].transitions, Some(2));
    assert_eq!(sites.len(), 1, "{sites:?}");
    assert_eq!(sites[0].kind, TransitionSiteKind::Action);
    assert_eq!(sites[0].name, "tick");
    assert_eq!(sites[0].location.line, 3);
    assert_eq!(sites[0].count, 2);
    assert_eq!(sites[0].percent, 100.0);
}

#[test]
fn worker_counts_outcomes_and_traces_match_on_the_accepted_corpus() {
    for entry in accepted_corpus() {
        let (checked, compilation) =
            compile_entry(&entry).unwrap_or_else(|error| panic!("{entry}: {error}"));
        let run = |workers| {
            explore::check_with_options(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                &explore::Options {
                    workers,
                    deterministic: true,
                    ..Default::default()
                },
                true,
            )
        };
        let single = run(1);
        for workers in [4, 8] {
            assert_same_native_report(
                &single,
                &run(workers),
                &format!("{entry} with {workers} workers"),
            );
        }
        let fingerprint = explore::check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &explore::Options {
                workers: 8,
                deterministic: true,
                fingerprint: true,
                ..Default::default()
            },
            true,
        );
        assert_same_native_report(
            &single,
            &fingerprint,
            &format!("{entry} in fingerprint mode"),
        );
        if !fingerprint.jobs.is_empty() {
            assert!(
                fingerprint
                    .warnings
                    .iter()
                    .any(|warning| warning.kind == talia::trace::WarningKind::FingerprintCollision)
            );
        }
    }
}

#[test]
fn eight_worker_counterexample_trace_is_deterministic() {
    let files = vec![
        "tests/fixtures/integration/jugs-pour-fault.tal".to_string(),
        "examples/public/drafts/jugs-execution.tal".to_string(),
    ];
    let (checked, compilation) = compile_files(&files);
    let mut trace = None;
    for run in 0..5 {
        let report = explore::check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &explore::Options {
                workers: 8,
                deterministic: true,
                ..Default::default()
            },
            true,
        );
        let counterexample = report
            .jobs
            .iter()
            .find(|job| job.actual == Actual::Counterexample)
            .and_then(|job| job.trace.clone())
            .expect("fault model has a counterexample trace");
        if let Some(expected) = &trace {
            assert_eq!(expected, &counterexample, "run {run}");
        } else {
            trace = Some(counterexample);
        }
    }
}

type Outcomes = Vec<(String, String)>;

fn contract_cases() -> Vec<(String, Outcomes, Outcomes, Outcomes)> {
    let manifest = fs::read_to_string("tests/fixtures/contracts/cases.json").unwrap();
    let mut cases: Vec<(String, Outcomes, Outcomes, Outcomes)> = Vec::new();
    let mut source = None;
    let mut outcomes = Vec::new();
    let mut native_outcomes = Vec::new();
    let mut jobs = Vec::new();
    let mut block = None;
    let entry = |line: &str| {
        let (key, outcome) = line.split_once(':').unwrap();
        (
            key.trim_matches('"').to_string(),
            outcome
                .trim()
                .trim_end_matches(',')
                .trim_matches('"')
                .to_string(),
        )
    };
    for line in manifest.lines() {
        let line = line.trim();
        if line.starts_with("\"source\":") {
            if let Some(source) = source.take()
                && !cases.iter().any(|(existing, _, _, _)| existing == &source)
            {
                cases.push((
                    source,
                    outcomes.clone(),
                    native_outcomes.clone(),
                    jobs.clone(),
                ));
            }
            outcomes.clear();
            native_outcomes.clear();
            jobs.clear();
            source = Some(entry(line).1);
        } else if line.starts_with("\"outcomes\":") {
            block = Some("outcomes");
        } else if line.starts_with("\"native_outcomes\":") {
            block = Some("native");
        } else if line.starts_with("\"jobs\":") {
            block = Some("jobs");
        } else if block.is_some() && (line == "}," || line == "}") {
            block = None;
        } else if let Some(kind) = block
            && line.starts_with('"')
        {
            match kind {
                "jobs" => jobs.push(entry(line)),
                "native" => native_outcomes.push(entry(line)),
                _ => outcomes.push(entry(line)),
            }
        }
    }
    if let Some(source) = source.take()
        && !cases.iter().any(|(existing, _, _, _)| existing == &source)
    {
        cases.push((source, outcomes, native_outcomes, jobs));
    }
    cases
}

#[test]
fn contract_outcomes_match_the_recorded_safety_results() {
    let cases = contract_cases();
    assert!(!cases.is_empty());
    for (source, outcomes, native_outcomes, jobs) in cases {
        let path = format!("tests/fixtures/contracts/{source}");
        let (checked, compilation) =
            compile_entry(&path).unwrap_or_else(|error| panic!("{path}: {error}"));
        for job in compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| job.kind != "temporal")
        {
            let key = format!("{}@{}", job.property, job.scenario);
            let expected = jobs
                .iter()
                .find(|(candidate, _)| candidate == &key)
                .or_else(|| {
                    native_outcomes
                        .iter()
                        .find(|(property, _)| property == &job.property)
                })
                .or_else(|| {
                    outcomes
                        .iter()
                        .find(|(property, _)| property == &job.property)
                })
                .map(|(_, outcome)| outcome.as_str())
                .unwrap();
            let report = explore::check(&compilation.source, &checked, std::slice::from_ref(job));
            let [result] = report.jobs.as_slice() else {
                panic!("{path}: {key}: expected one report, got {:?}", report.jobs);
            };
            assert_eq!(
                (&result.property, &result.scenario, &result.spec),
                (&job.property, &job.scenario, &job.spec),
                "{path}: {key}"
            );
            let actual = if result.actual == Actual::ToolError {
                "Error"
            } else {
                result.actual.name()
            };
            assert_eq!(actual, expected, "{path}: {key}");
        }
    }
}

#[test]
fn selecting_a_property_fault_does_not_change_an_isolated_structural_verdict() {
    for (fixture, property, location, message, states) in [
        (
            "step_invariant_absent_key",
            "grows",
            "8:19",
            "map lookup key is absent",
            2,
        ),
        (
            "range_function_argument_property",
            "p",
            "6:17",
            "v is outside its declared range",
            1,
        ),
    ] {
        let entry = format!("tests/fixtures/contracts/{fixture}.tal");
        let diagnostic = format!("Talia {entry}:{location}: {message}");
        for (selected, other, verdict, exit) in [
            ("<structural>", property, "Holds", 0),
            (property, "<structural>", "ToolError", 1),
        ] {
            let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                .args([
                    "check",
                    &entry,
                    "--engine",
                    "native",
                    "--workers",
                    "1",
                    "--json",
                ])
                .args(["--scenario", "main", "--property", selected])
                .output()
                .unwrap();
            let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(output.status.code(), Some(exit), "{entry}: {report:#}");
            assert_eq!(report["selection"]["selected"], 1, "{report:#}");
            let jobs = report["jobs"].as_array().unwrap();
            assert_eq!(jobs.len(), 2, "{report:#}");
            let job = jobs.iter().find(|job| job["property"] == selected).unwrap();
            let unselected = jobs.iter().find(|job| job["property"] == other).unwrap();
            assert_eq!(job["actual"], verdict, "{report:#}");
            assert_eq!(unselected["actual"], "NotChecked", "{report:#}");
            assert_eq!(unselected["reason"], "not selected", "{report:#}");
            if selected == "<structural>" {
                assert_eq!(job["states"], states, "{report:#}");
                assert!(job["error"].is_null(), "{report:#}");
            } else {
                assert_eq!(job["error"], diagnostic, "{report:#}");
            }
        }
    }
}

#[test]
fn multi_binder_choice_trace_names_each_bound_value() {
    let path = "tests/fixtures/contracts/binder_lists.tal".to_string();
    let (checked, compilation) = compile_files(&[path]);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "picked_pair")
        .unwrap();
    let step = job
        .trace
        .as_ref()
        .unwrap()
        .steps
        .iter()
        .find(|step| step.action.name == "pick_pair")
        .unwrap();
    assert_eq!(
        step.action
            .arguments
            .iter()
            .map(|argument| argument.name.as_str())
            .collect::<Vec<_>>(),
        ["offset", "Pair(left, right)"]
    );
}

fn counts(files: &[&str], expected: &[(&str, usize, usize)]) {
    let files: Vec<_> = files.iter().map(|value| value.to_string()).collect();
    let (checked, compilation) = compile_files(&files);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for (scenario, states, transitions) in expected {
        let job = report
            .jobs
            .iter()
            .find(|job| job.scenario == *scenario && job.property == "<structural>")
            .unwrap();
        assert_eq!(job.states, Some(*states as u64), "{scenario}");
        assert_eq!(job.transitions, Some(*transitions), "{scenario}");
    }
}

#[test]
fn public_reference_graph_counts_match() {
    counts(
        &[
            "examples/public/drafts/simple.tal",
            "examples/public/drafts/simple-execution.tal",
        ],
        &[
            ("two_workers", 13, 17),
            ("three_workers", 51, 85),
            ("five_workers", 723, 1841),
        ],
    );
    counts(
        &[
            "examples/public/drafts/jugs.tal",
            "examples/public/drafts/jugs-execution.tal",
        ],
        &[("main", 16, 74)],
    );
    counts(
        &[
            "examples/public/drafts/handshake.tal",
            "examples/public/drafts/handshake-execution.tal",
        ],
        &[("main", 4, 4)],
    );
    counts(
        &[
            "tests/fixtures/integration/simple-read-first.tal",
            "tests/fixtures/integration/simple-read-first-execution.tal",
        ],
        &[("three_workers", 51, 85)],
    );
    counts(
        &[
            "tests/fixtures/integration/jugs-call-form.tal",
            "examples/public/drafts/jugs-execution.tal",
        ],
        &[("main", 16, 74)],
    );
    counts(
        &[
            "tests/fixtures/integration/jugs-pour-fault.tal",
            "examples/public/drafts/jugs-execution.tal",
        ],
        &[("main", 20, 98)],
    );
    counts(
        &[
            "tests/fixtures/integration/handshake-unguarded.tal",
            "examples/public/drafts/handshake-execution.tal",
        ],
        &[("main", 6, 8)],
    );
}

#[test]
fn init_choice_produces_one_initial_state_per_path() {
    counts(
        &["tests/fixtures/contracts/init_choice.tal"],
        &[("main", 4, 4)],
    );
}

#[test]
fn empty_list_operations_are_spanned_runtime_errors() {
    for (fixture, operation, line) in [
        ("list_empty_error", "list.first", 3),
        ("list_empty_rest_error", "list.rest", 3),
    ] {
        let file = format!("tests/fixtures/contracts/{fixture}.tal");
        let (checked, compilation) = compile_files(&[file]);
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let job = &report.jobs[0];
        assert_eq!(job.actual, Actual::ToolError);
        let error = job.error.as_deref().unwrap();
        assert!(error.contains(operation), "{error}");
        assert!(error.contains(&format!(":{line}:")), "{error}");
    }
}

#[test]
fn native_evaluates_false_assumptions() {
    let file = "tests/fixtures/contracts/false_assumption.tal".to_string();
    let (checked, compilation) = compile_files(&[file]);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::ToolError);
    assert_eq!(job.states, None);
    assert_eq!(
        job.error.as_deref(),
        Some("Talia tests/fixtures/contracts/false_assumption.tal:2:19: assumption is false")
    );
}

#[test]
fn native_runtime_errors_match_tlc_assert_text_and_location() {
    let file = "tests/fixtures/contracts/modulo_zero.tal".to_string();
    let (checked, compilation) = compile_files(&[file]);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = &report.jobs[0];
    assert_eq!(job.actual, Actual::ToolError);
    assert_eq!(
        job.error.as_deref(),
        Some(
            "Talia tests/fixtures/contracts/modulo_zero.tal:3:16: modulo requires a positive divisor"
        )
    );
}

#[test]
fn partial_operations_and_declared_ranges_are_spanned_runtime_errors() {
    for (fixture, location, message) in [
        (
            "range_violation",
            "3:14",
            "count is outside its declared range",
        ),
        (
            "range_init_violation",
            "1:14",
            "count is outside its declared range",
        ),
        (
            "range_map_violation",
            "3:23",
            "level is outside its declared range",
        ),
        (
            "range_parameter_violation",
            "1:14",
            "limit is outside its declared range",
        ),
        (
            "range_message_field_violation",
            "7:54",
            "ballot is outside its declared range",
        ),
        (
            "range_record_field_violation",
            "3:25",
            "value is outside its declared range",
        ),
        (
            "range_set_violation",
            "2:17",
            "values is outside its declared range",
        ),
        (
            "range_list_violation",
            "2:17",
            "values is outside its declared range",
        ),
        (
            "range_map_key_violation",
            "2:17",
            "values is outside its declared range",
        ),
        (
            "range_map_value_violation",
            "2:17",
            "values is outside its declared range",
        ),
        (
            "range_function_argument_violation",
            "4:29",
            "ballot is outside its declared range",
        ),
        (
            "range_function_return_violation",
            "1:32",
            "bump return value is outside its declared range",
        ),
        ("absent_lookup", "2:16", "map lookup key is absent"),
        ("absent_lookup_step", "9:12", "map lookup key is absent"),
        (
            "modulo_zero_step",
            "11:16",
            "modulo requires a positive divisor",
        ),
        (
            "empty_choice",
            "5:21",
            "choose has no candidates (empty choice)",
        ),
        (
            "empty_choice_alternative",
            "8:28",
            "choose has no candidates (empty choice)",
        ),
        (
            "init_empty_choice",
            "4:22",
            "choose has no candidates (empty choice)",
        ),
        (
            "init_nested_empty_choice",
            "7:22",
            "choose has no candidates (empty choice)",
        ),
    ] {
        let file = format!("tests/fixtures/contracts/{fixture}.tal");
        let (checked, compilation) = compile_files(std::slice::from_ref(&file));
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let expected = format!("Talia {file}:{location}: {message}");
        for job in &report.jobs {
            assert_eq!(job.actual, Actual::ToolError, "{fixture}: {}", job.property);
            assert_eq!(job.error.as_deref(), Some(expected.as_str()), "{fixture}");
        }
    }
}

#[test]
fn fixed_domain_whole_writes_are_spanned_errors_for_every_job() {
    for (fixture, location, state) in [
        ("missing_initial_key", "2:8", "flags"),
        ("replacement_removes_key", "3:15", "flags"),
        ("fixed_domain_replacement_violation", "6:21", "d"),
    ] {
        let file = format!("tests/fixtures/contracts/{fixture}.tal");
        let (checked, compilation) = compile_files(std::slice::from_ref(&file));
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let expected =
            format!("Talia {file}:{location}: {state} does not have its declared fixed key set");
        assert!(!report.jobs.is_empty(), "{fixture}");
        for job in &report.jobs {
            assert_eq!(job.actual, Actual::ToolError, "{fixture}: {}", job.property);
            assert_eq!(job.error.as_deref(), Some(expected.as_str()), "{fixture}");
        }
    }
}

#[test]
fn dependent_empty_choices_disable_only_their_alternative() {
    counts(
        &["tests/fixtures/contracts/dependent_empty_choice.tal"],
        &[("main", 3, 5)],
    );
    counts(
        &["tests/fixtures/contracts/init_dependent_empty_choice.tal"],
        &[("main", 1, 1)],
    );
    counts(
        &["tests/fixtures/contracts/range_holds.tal"],
        &[("small", 12, 32)],
    );
}

#[test]
fn native_deadlock_and_allow_deadlock_match_contracts() {
    for (fixture, expected) in [
        ("deadlock", Actual::Deadlock),
        ("allow_deadlock", Actual::Holds),
    ] {
        let file = format!("tests/fixtures/contracts/{fixture}.tal");
        let (checked, compilation) = compile_files(&[file]);
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.actual == expected),
            "{fixture}: {:?}",
            report
                .jobs
                .iter()
                .map(|job| &job.actual)
                .collect::<Vec<_>>()
        );
        if fixture == "deadlock" {
            assert!(report.jobs.iter().all(|job| job.trace.is_some()));
            assert!(report.jobs.iter().all(|job| job.matched));
        }
    }
}

#[test]
fn bounded_preview_marks_undecided_jobs_incomplete() {
    let files = [
        "examples/public/drafts/simple.tal".to_string(),
        "examples/public/drafts/simple-execution.tal".to_string(),
    ];
    let (checked, compilation) = compile_files(&files);
    let jobs = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.kind != "temporal")
        .cloned()
        .collect::<Vec<_>>();
    let cancelled = AtomicBool::new(false);
    let report = explore::check_bounded(
        &compilation.source,
        &checked,
        &jobs,
        Duration::from_secs(2),
        1,
        &cancelled,
    );
    assert!(report.jobs.iter().all(|job| {
        job.actual == Actual::NotChecked
            && job.error.as_deref() == Some("bounded preview incomplete")
    }));
}

#[test]
fn corpus_paths_still_exist() {
    for entry in accepted_corpus() {
        assert!(Path::new(&entry).is_file(), "{entry}");
    }
}

#[test]
fn native_values_outside_tlc_range_hold_with_a_source_located_warning() {
    for (fixture, location, value) in [
        ("integer_big_literal", (2, 17), 3_000_000_000_i64),
        ("integer_big_scenario_parameter", (6, 36), 3_000_000_000),
        ("integer_add_overflow", (2, 16), 2_147_483_648),
        ("integer_multiply_overflow", (2, 16), 2_500_000_000),
    ] {
        let file = format!("tests/fixtures/contracts/{fixture}.tal");
        let (checked, compilation) = compile_files(std::slice::from_ref(&file));
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::Holds),
            "{fixture}: {report:?}"
        );
        let warnings: Vec<_> = report
            .warnings
            .iter()
            .filter(|warning| warning.kind == WarningKind::OutsideTlcRange)
            .collect();
        assert_eq!(warnings.len(), 1, "{fixture}: {:?}", report.warnings);
        assert_eq!(warnings[0].source.file, file, "{fixture}");
        assert_eq!(
            (warnings[0].source.line, warnings[0].source.column),
            location,
            "{fixture}"
        );
        assert_eq!(
            warnings[0].value,
            Some(Value::Int(value.to_string())),
            "{fixture}"
        );
    }
}

#[test]
fn tlc_integer_boundaries_are_accepted() {
    let file = "tests/fixtures/contracts/integer_max_boundary.tal".to_string();
    let (checked, compilation) = compile_files(&[file]);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:?}"
    );
    assert!(
        report
            .warnings
            .iter()
            .all(|warning| warning.kind != WarningKind::OutsideTlcRange),
        "{report:?}"
    );

    let source = r#"
state value: Int
init { value = -2147483648 }
step { next {} }
invariant at_minimum { value == -2147483648 }
spec main {}
"#;
    let declarations = parser::parse("integer_min_boundary.tal", source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:?}"
    );
    assert!(
        report
            .warnings
            .iter()
            .all(|warning| warning.kind != WarningKind::OutsideTlcRange)
    );
}

#[test]
fn i64_overflow_is_a_source_located_native_error() {
    let file = "tests/fixtures/contracts/integer_i64_overflow.tal".to_string();
    let (checked, compilation) = compile_files(std::slice::from_ref(&file));
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for job in &report.jobs {
        assert_eq!(job.actual, Actual::ToolError, "{}", job.property);
        let error = job.error.as_deref().unwrap();
        assert!(error.contains(&format!("Talia {file}:2:16:")), "{error}");
        assert!(
            error.contains("integer exceeds the native engine's 64-bit range"),
            "{error}"
        );
    }
    assert!(report.warnings.iter().any(|warning| {
        warning.kind == WarningKind::OutsideTlcRange
            && warning.value == Some(Value::Int("4611686014132420609".into()))
    }));
}

#[test]
fn literals_and_parameters_beyond_i64_are_source_located_native_errors() {
    let cases = [
        (
            "literal_beyond_i64.tal",
            "state value: Int\ninit { value = 9223372036854775808 }\nstep { next {} }\nspec main {}\n",
            "2:16",
        ),
        (
            "parameter_beyond_i64.tal",
            "param initial_value: Int\nstate value: Int\ninit { value = initial_value }\nstep { next {} }\nspec main {}\nscenario too_big { initial_value = 9223372036854775808 }\n",
            "6:36",
        ),
    ];
    for (file, source, location) in cases {
        let declarations = parser::parse(file, source).unwrap();
        let checked = check::check(declarations).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let expected =
            format!("Talia {file}:{location}: integer exceeds the native engine's 64-bit range");
        for job in report.jobs {
            assert_eq!(job.actual, Actual::ToolError, "{file}: {}", job.property);
            assert_eq!(job.error.as_deref(), Some(expected.as_str()), "{file}");
        }
    }
}

#[test]
fn i64_minimum_is_exact_and_warns_about_tlc() {
    let source =
        "state value: Int\ninit { value = -9223372036854775808 }\nstep { next {} }\nspec main {}\n";
    let declarations = parser::parse("integer_i64_minimum.tal", source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.actual == Actual::Holds));
    assert!(report.warnings.iter().any(|warning| {
        warning.kind == WarningKind::OutsideTlcRange
            && warning.value == Some(Value::Int(i64::MIN.to_string()))
    }));
}

#[test]
fn native_cli_emits_engine_and_graph_counts() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "examples/public/drafts/jugs-execution.tal",
            "--engine",
            "native",
            "--json",
        ])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{text}");
    assert!(text.contains("\"engine\":\"native\""), "{text}");
    assert!(text.contains("\"states\":16"), "{text}");
    assert!(text.contains("\"transitions\":74"), "{text}");
}

#[test]
fn too_small_native_memory_budget_is_rejected_before_exploration() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/integration/scale-counter.tal",
            "--engine",
            "native",
            "--memory-limit",
            "15",
        ])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(
        text.contains("memory budget of 15 MB is too small for --engine native; minimum is 16 MB"),
        "{text}"
    );
}

#[test]
#[ignore = "opt-in scale stress for a large machine: run with --ignored"]
fn vm_stress_counter_spills_instead_of_stopping() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/integration/memory-branching.tal",
            "--engine",
            "native",
            "--workers",
            "8",
            "--memory-limit",
            "256",
            "--timeout",
            "600",
            "--json",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(text.contains("\"states\":262144"), "{text}");
    assert!(!text.contains("memory limit reached at "), "{text}");
}

#[test]
fn native_cli_honors_timeout() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/integration/scale-counter-stress.tal",
            "--engine",
            "native",
            "--workers",
            "1",
            "--timeout",
            "1",
            "--json",
        ])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("\"actual\":\"Timeout\""), "{text}");
    assert!(text.contains("native exploration timed out"), "{text}");
}

#[test]
fn simulation_reports_violations_with_traces() {
    let files = vec!["tests/fixtures/integration/simulation-violation.tal".to_string()];
    let (checked, compilation) = compile_files(&files);
    let report = explore::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &explore::Options {
            simulation: Some(explore::SimulationOptions {
                behaviors: 1,
                depth: 1,
                seed: 7,
            }),
            ..Default::default()
        },
        true,
    );
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "stays_zero")
        .unwrap();
    assert_eq!(job.actual, Actual::Counterexample);
    assert!(job.matched);
    assert_eq!(job.trace.as_ref().unwrap().steps.len(), 2);
}

#[test]
fn simulation_never_reports_holds_or_matches_a_holds_expectation() {
    let files = vec!["tests/fixtures/integration/scale-counter.tal".to_string()];
    let (checked, compilation) = compile_files(&files);
    let report = explore::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &explore::Options {
            simulation: Some(explore::SimulationOptions {
                behaviors: 3,
                depth: 10,
                seed: 11,
            }),
            ..Default::default()
        },
        true,
    );
    assert!(report.jobs.iter().all(|job| {
        job.actual == Actual::NotViolatedInSimulation && !job.matched && job.trace.is_none()
    }));
}

mod tool_tlc;
