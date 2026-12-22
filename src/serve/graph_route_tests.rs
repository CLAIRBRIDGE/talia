use super::*;
use serde_json::{Value, json};

pub(super) const VIEW: &str = "tests/fixtures/refinement-view";

pub(super) fn source(path: &str) -> RevisionCache {
    RevisionCache::new(vec![PathBuf::from(path)])
}

fn check(cache: &RevisionCache, kept: &KeptResults, body: Value) -> Value {
    let (status, text) = check_json_within(
        cache,
        kept,
        &body.to_string(),
        Engine::Native,
        CHECK_TIMEOUT,
    );
    assert_eq!(status, 200, "{text}");
    serde_json::from_str(&text).unwrap()
}

pub(super) fn ask(cache: &RevisionCache, kept: &KeptResults, body: Value) -> (u16, Value) {
    let (status, text) = graph_json(cache, kept, &body.to_string());
    (status, serde_json::from_str(&text).unwrap())
}

fn graph_of(path: &str) -> Value {
    let cache = source(path);
    let kept = KeptResults::default();
    check(
        &cache,
        &kept,
        json!({"graph": true, "graph_on_server": true}),
    );
    let (status, answer) = ask(&cache, &kept, json!({}));
    assert_eq!(status, 200, "{answer}");
    answer
}

fn values(answer: &Value, id: &Value) -> Value {
    answer["states"][id.as_u64().unwrap() as usize]["values"].clone()
}

fn lease(holder: Option<i64>, ttl: i64) -> Value {
    let holder = match holder {
        Some(value) => json!({"record": "Some", "fields": {"value": value}}),
        None => json!({"record": "None", "fields": {}}),
    };
    json!({"holder": holder, "ttl": ttl})
}

#[test]
fn the_lock_bug_has_its_graph_and_the_states_of_its_trace() {
    let answer = graph_of(&format!("{VIEW}/lease_lock_bug.tal"));
    assert_eq!(answer["protocol"], PROTOCOL);
    assert_eq!(answer["state_count"], 7);
    assert_eq!(answer["edges"].as_array().unwrap().len(), 22);
    assert!(answer.get("reduced").is_none());
    assert_eq!(answer["limit_bytes"], 200_000);
    assert!(answer["bytes"].as_u64().unwrap() < 200_000);
    let traces = answer["traces"].as_array().unwrap();
    assert_eq!(traces.len(), 1, "{answer}");
    assert_eq!(traces[0]["job"], "spec_lock.main");
    let states = traces[0]["states"].as_array().unwrap();
    assert_eq!(states.len(), 4, "{answer}");
    assert!(states.iter().all(Value::is_u64), "{answer}");
    assert_eq!(values(&answer, &states[0]), lease(None, 0));
    assert!(answer["states"][states[0].as_u64().unwrap() as usize]["initial"] == true);
    let edges = answer["edges"].as_array().unwrap();
    for pair in states.windows(2) {
        assert!(
            edges
                .iter()
                .any(|edge| edge[0] == pair[0] && edge[1] == pair[1]),
            "{answer}"
        );
    }
    let last = values(&answer, &states[3]);
    let before = values(&answer, &states[2]);
    assert_ne!(
        last["holder"], before["holder"],
        "the step steals the lease: {answer}"
    );
    assert_ne!(last["holder"], lease(None, 0)["holder"], "{answer}");
    assert!(
        edges.iter().any(|edge| edge[0] == states[2]
            && edge[1] == states[3]
            && edge[2] == "lease_lock_bug.acquire"),
        "{answer}"
    );
}

fn step_trace(path: &str) -> (Value, Vec<Value>) {
    let answer = graph_of(path);
    let states = answer["traces"]
        .as_array()
        .unwrap()
        .iter()
        .find(|trace| trace["job"] == "by_one")
        .unwrap()["states"]
        .as_array()
        .unwrap()
        .clone();
    (answer, states)
}

#[test]
fn the_failing_step_of_a_step_invariant_is_an_edge_of_the_graph() {
    let (answer, states) = step_trace("tests/fixtures/graph-view/step_jump.tal");
    assert_eq!(states.len(), 5, "{answer}");
    assert!(states.iter().all(Value::is_u64), "{answer}");
    let xs = states
        .iter()
        .map(|id| values(&answer, id)["x"].clone())
        .collect::<Vec<_>>();
    assert_eq!(xs, [json!(0), json!(1), json!(2), json!(3), json!(6)]);
    assert!(
        answer["edges"]
            .as_array()
            .unwrap()
            .iter()
            .any(|edge| edge[0] == states[3] && edge[1] == states[4] && edge[2] == "jump"),
        "{answer}"
    );
}

#[test]
fn a_failing_step_to_a_state_that_a_constraint_stopped_ends_in_null() {
    let (answer, states) = step_trace("tests/fixtures/graph-view/step_jump_stopped.tal");
    assert_eq!(answer["state_count"], 4, "{answer}");
    assert_eq!(states.len(), 5, "{answer}");
    assert!(states[..4].iter().all(Value::is_u64), "{answer}");
    assert!(states[4].is_null(), "{answer}");
    assert!(
        !answer["edges"]
            .as_array()
            .unwrap()
            .iter()
            .any(|edge| edge[0] == states[3] && edge[2] == "jump"),
        "{answer}"
    );
}

#[test]
fn the_model_marks_a_scenario_that_no_spec_runs_and_bytes_is_the_answer_size() {
    let cache = source("tests/fixtures/contracts/spec_runs.tal");
    let model = serde_json::from_str::<Value>(&cache.snapshot().model_json()).unwrap();
    assert_eq!(model["unrun_scenarios"], json!(["unused"]), "{model}");
    let cache = source(&format!("{VIEW}/lease_lock.tal"));
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true}));
    let (_, text) = graph_json(&cache, &kept, "{}");
    let answer = serde_json::from_str::<Value>(&text).unwrap();
    assert_eq!(answer["bytes"].as_u64().unwrap() as usize, text.len());
}

#[test]
fn a_lasso_has_its_loop_and_closes_on_an_edge() {
    let answer = graph_of("tests/fixtures/liveness/array_lasso.tal");
    let trace = answer["traces"]
        .as_array()
        .unwrap()
        .iter()
        .find(|trace| trace["job"] == "settles")
        .unwrap()
        .clone();
    let states = trace["states"].as_array().unwrap();
    assert!(states.iter().all(Value::is_u64), "{answer}");
    let loop_start = trace["loop"].as_u64().unwrap() as usize;
    assert_eq!(states.last(), Some(&states[loop_start]), "{answer}");
}

#[test]
fn each_omitted_reason_has_its_model() {
    let reason = |path: &str, body: Value, request: Value| {
        let cache = source(path);
        let kept = KeptResults::default();
        if !body.is_null() {
            check(&cache, &kept, body);
        }
        let (status, answer) = ask(&cache, &kept, request);
        assert_eq!(status, 200, "{answer}");
        assert!(answer.get("states").is_none(), "{answer}");
        answer["omitted"].as_str().unwrap().to_owned()
    };
    let lease = format!("{VIEW}/lease_lock.tal");
    let graph = json!({"graph": true});
    assert_eq!(reason(&lease, Value::Null, json!({})), "not_run");
    assert_eq!(reason(&lease, json!({}), json!({})), "not_requested");
    assert_eq!(
        reason(&lease, Value::Null, json!({"file": true})),
        "report_file"
    );
    assert_eq!(
        reason(&format!("{VIEW}/over_limit.tal"), graph.clone(), json!({})),
        "too_many_states"
    );
    assert_eq!(
        reason(&format!("{VIEW}/near_limit.tal"), graph.clone(), json!({})),
        "too_large"
    );
    assert_eq!(
        reason(&format!("{VIEW}/two_specs.tal"), graph.clone(), json!({})),
        "scenarios"
    );
    assert_eq!(
        reason(&format!("{VIEW}/merged.tal"), graph.clone(), json!({})),
        "specs"
    );
}

#[test]
fn a_result_of_tlc_says_engine() {
    let cache = source(&format!("{VIEW}/lease_lock.tal"));
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let mut report = explore::check_with_options(
        &compilation.source,
        checked,
        &jobs,
        &Default::default(),
        true,
    );
    for job in &mut report.jobs {
        job.engine = "tlc".into();
    }
    let kept = KeptResults::default();
    kept.keep(
        snapshot.revision,
        &plan::SelectionRequest::default(),
        Default::default(),
        &report,
    )
    .unwrap();
    let (_, answer) = ask(&cache, &kept, json!({}));
    assert_eq!(answer["omitted"], "engine", "{answer}");
}

#[test]
fn a_reduced_graph_says_by_what_and_gives_no_trace() {
    let symmetric = graph_of("tests/fixtures/stop-verdict/m07_symmetry.tal");
    assert_eq!(symmetric["reduced"], "symmetric", "{symmetric}");
    assert!(symmetric.get("traces").is_none(), "{symmetric}");
    assert!(
        symmetric["traces_omitted"]
            .as_array()
            .unwrap()
            .iter()
            .all(|entry| entry["reason"] == "reduced"),
        "{symmetric}"
    );
    assert!(!symmetric["traces_omitted"].as_array().unwrap().is_empty());
    let view = graph_of(&format!("{VIEW}/hidden_view.tal"));
    assert_eq!(view["reduced"], "view", "{view}");
}

#[test]
fn a_run_that_is_gone_is_a_conflict_and_a_new_run_frees_the_answer() {
    let cache = source(&format!("{VIEW}/lease_lock.tal"));
    let kept = KeptResults::default();
    check(&cache, &kept, json!({"graph": true}));
    let (status, _) = ask(&cache, &kept, json!({"run": 999}));
    assert_eq!(status, 409);
    let (status, _) = ask(&cache, &kept, json!({"node": 1}));
    assert_eq!(status, 400);
    ask(&cache, &kept, json!({}));
    let revision = cache.snapshot().revision;
    let selection = plan::SelectionRequest::default();
    let (report, slot) = kept.refinement(revision, &selection, None).unwrap();
    assert!(slot.lock().unwrap().contains_key("graph"));
    let weak = Arc::downgrade(&slot);
    drop(slot);
    for (graph, fingerprint_default) in [(true, false), (true, true), (false, false), (false, true)]
    {
        let key = checking::CheckKey {
            graph,
            fingerprint_default,
            ..Default::default()
        };
        kept.keep(revision, &selection, key, &report);
    }
    assert!(weak.upgrade().is_none());
}

fn engine_graph(path: &str, workers: usize, fingerprint: bool) -> String {
    let cache = source(path);
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let options = explore::Options {
        graph: true,
        deterministic: true,
        workers,
        fingerprint,
        ..Default::default()
    };
    let report = explore::check_with_options(&compilation.source, checked, &jobs, &options, true);
    graph_answer(checked, &report)
}

#[test]
fn the_answer_is_the_same_at_one_and_eight_workers_and_in_fingerprint_mode() {
    for path in [
        format!("{VIEW}/lease_lock_bug.tal"),
        "tests/fixtures/liveness/array_lasso.tal".into(),
        "tests/fixtures/liveness/lasso_answer.tal".into(),
    ] {
        let one = engine_graph(&path, 1, false);
        assert!(one.contains("\"traces\""), "{one}");
        assert_eq!(one, engine_graph(&path, 8, false), "{path}");
        assert_eq!(one, engine_graph(&path, 8, true), "{path}");
    }
}

#[test]
fn the_route_at_the_graph_limit_is_timed() {
    let cache = source(&format!("{VIEW}/near_limit.tal"));
    let kept = KeptResults::default();
    check(
        &cache,
        &kept,
        json!({"graph": true, "graph_on_server": true}),
    );
    let snapshot = cache.snapshot();
    let start = std::time::Instant::now();
    let (report, _) = kept
        .refinement(snapshot.revision, &plan::SelectionRequest::default(), None)
        .unwrap();
    let (checked, _) = compile_native(&snapshot).unwrap();
    let lookup = start.elapsed();
    let start = std::time::Instant::now();
    let reduced = reduction(checked, &report);
    let gate = start.elapsed();
    let start = std::time::Instant::now();
    let rows = explore::graph_rows(report.graph.as_ref().unwrap());
    let decode = start.elapsed();
    let start = std::time::Instant::now();
    let answer = graph_answer(checked, &report);
    let whole = start.elapsed();
    let ms = |duration: std::time::Duration| duration.as_secs_f64() * 1000.0;
    eprintln!(
        "graph route at the limit: {} states, {} edges; lookup {:.1} ms, view gate {:.1} ms, \
         decode {:.1} ms, whole answer (gates, decode, encode, size) {:.1} ms",
        rows.len(),
        report.graph.as_ref().unwrap().edges.len(),
        ms(lookup),
        ms(gate),
        ms(decode),
        ms(whole),
    );
    assert!(reduced.is_none());
    assert!(answer.contains("too_large"), "{answer}");
}
