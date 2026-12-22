use super::*;

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("{prefix}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn successors_report_step_takes_and_failing_guards_for_blocked_actions() {
    let dir = TempDir::new("talia-blocked-guards");
    let entry = dir.0.join("main.tal");
    let source = concat!(
        "state x: 0..2\n",
        "init { x = 0 }\n",
        "action inc {\n",
        "  require x < 2\n",
        "  next { x' = x + 1 }\n",
        "}\n",
        "action reset {\n",
        "  require x == 2\n",
        "  next { x' = 0 }\n",
        "}\n",
        "step {\n",
        "  choose {\n",
        "    inc\n",
        "    reset\n",
        "  }\n",
        "}\n",
        "spec main {}\n",
    );
    fs::write(&entry, source).unwrap();
    let cache = RevisionCache::new(vec![entry]);
    let session = Mutex::new(None);
    let (s0, b0) = step_start_json(&cache, r#"{"scenario":"main"}"#, &session);
    assert_eq!(s0, 200, "{b0}");
    let (status, response) = step_successors_json(&cache, r#"{"state":"0"}"#, &session);
    assert_eq!(status, 200, "{response}");
    let value: serde_json::Value = serde_json::from_str(&response).unwrap();
    assert!(value.get("enabled").is_none(), "{response}");
    assert_eq!(value["step_takes"]["inc"], true);
    assert_eq!(value["step_takes"]["reset"], false);
    let blocked = value["blocked"].as_array().expect("blocked array");
    assert_eq!(blocked.len(), 1, "{response}");
    assert_eq!(blocked[0]["action"], "reset");
    assert_eq!(blocked[0]["guards"][0]["line"], 8);
}

#[test]
fn blocked_guards_respect_parameters_and_absent_when_none_blocked() {
    let dir = TempDir::new("talia-blocked-params");
    let entry = dir.0.join("main.tal");
    let source = concat!(
        "state x: 0..2\n",
        "init { x = 1 }\n",
        "action set_to(v: 0..2) {\n",
        "  require v != x\n",
        "  next { x' = v }\n",
        "}\n",
        "action only_zero(v: 0..2) {\n",
        "  require x == 0\n",
        "  require v == 0\n",
        "  next { x' = 2 }\n",
        "}\n",
        "step {\n",
        "  choose {\n",
        "    choose v in 0..2 { set_to(v) }\n",
        "    choose v in 0..2 { only_zero(v) }\n",
        "  }\n",
        "}\n",
        "spec main {}\n",
    );
    fs::write(&entry, source).unwrap();
    let cache = RevisionCache::new(vec![entry]);
    let session = Mutex::new(None);
    let (s0, b0) = step_start_json(&cache, r#"{"scenario":"main"}"#, &session);
    assert_eq!(s0, 200, "{b0}");
    let (st1, r1) = step_successors_json(&cache, r#"{"state":"0"}"#, &session);
    assert_eq!(st1, 200, "{r1}");
    let v1: serde_json::Value = serde_json::from_str(&r1).unwrap();
    assert_eq!(v1["step_takes"]["set_to"], true);
    assert_eq!(v1["step_takes"]["only_zero"], false);
    let blocked = v1["blocked"].as_array().expect("blocked array");
    assert_eq!(blocked.len(), 1, "{r1}");
    assert_eq!(blocked[0]["action"], "only_zero");
    assert_eq!(blocked[0]["guards"].as_array().unwrap().len(), 1, "{r1}");
    assert_eq!(blocked[0]["guards"][0]["line"], 8);
    let zero_succ = v1["transitions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["action"] == "set_to" && t["arguments"][0]["value"] == 0)
        .expect("set_to(0)")["successor"]
        .as_str()
        .unwrap()
        .to_string();
    let (st2, r2) =
        step_successors_json(&cache, &format!(r#"{{"state":"{zero_succ}"}}"#), &session);
    assert_eq!(st2, 200, "{r2}");
    let v2: serde_json::Value = serde_json::from_str(&r2).unwrap();
    assert_eq!(v2["step_takes"]["set_to"], true);
    assert_eq!(v2["step_takes"]["only_zero"], true);
    assert!(v2.get("blocked").is_none(), "expected no blocked key: {r2}");
}

#[test]
fn step_takes_implies_language_enabled_across_reachable_states_and_at_deadlock() {
    let dir = TempDir::new("talia-step-takes-enabled");
    let entry = dir.0.join("main.tal");
    let source = concat!(
        "state x: 0..2\n",
        "init { x = 0 }\n",
        "action helper {\n",
        "  require x == 0\n",
        "  next { x' = 1 }\n",
        "}\n",
        "action advance {\n",
        "  when x == 0 {\n",
        "    helper\n",
        "  } else {\n",
        "    require x == 1\n",
        "    next { x' = 2 }\n",
        "  }\n",
        "}\n",
        "action never_at_two {\n",
        "  require x < 2\n",
        "  next { x' = x }\n",
        "}\n",
        "step {\n",
        "  choose {\n",
        "    advance\n",
        "    never_at_two\n",
        "  }\n",
        "}\n",
        "invariant en_helper { enabled helper }\n",
        "invariant en_advance { enabled advance }\n",
        "invariant en_never { enabled never_at_two }\n",
        "spec main { allow Deadlock }\n",
    );
    fs::write(&entry, source).unwrap();
    let cache = RevisionCache::new(vec![entry]);
    let session = Mutex::new(None);
    let (s0, b0) = step_start_json(&cache, r#"{"scenario":"main"}"#, &session);
    assert_eq!(s0, 200, "{b0}");

    let snapshot = cache.snapshot();
    let (checked, model) = compile_native(&snapshot).unwrap();
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(model, checked, &arena);

    let mut queue = std::collections::VecDeque::from([String::from("0")]);
    let mut seen = std::collections::BTreeSet::from([String::from("0")]);
    let mut saw_deadlock = false;

    while let Some(id) = queue.pop_front() {
        let (status, resp) =
            step_successors_json(&cache, &format!(r#"{{"state":"{id}"}}"#), &session);
        assert_eq!(status, 200, "{resp}");
        let v: serde_json::Value = serde_json::from_str(&resp).unwrap();
        let transitions = v["transitions"].as_array().unwrap();
        let takes = v["step_takes"].as_object().expect("step_takes object");
        let blocked: std::collections::BTreeSet<&str> = v
            .get("blocked")
            .and_then(|b| b.as_array())
            .map(|arr| arr.iter().map(|b| b["action"].as_str().unwrap()).collect())
            .unwrap_or_default();

        let stored =
            session.lock().unwrap().as_ref().unwrap().states[id.parse::<usize>().unwrap()].clone();
        let loaded = stored.load(&arena);
        let checks = [
            ("advance", "en_advance"),
            ("never_at_two", "en_never"),
            ("helper", "en_helper"),
        ];
        for (action, prop) in checks {
            let lang_enabled = explorer.eval_named_bool("main", prop, &loaded).unwrap();
            let taken = takes[action].as_bool().unwrap();
            if taken {
                assert!(lang_enabled, "state {id}: step_takes[{action}] => enabled");
            }
            if blocked.contains(action) {
                assert!(!taken, "state {id}: blocked[{action}] => !step_takes");
            }
        }

        if transitions.is_empty() {
            saw_deadlock = true;
            assert_eq!(takes["advance"], false);
            assert_eq!(takes["never_at_two"], false);
            assert!(
                blocked.contains("advance") && blocked.contains("never_at_two"),
                "{resp}"
            );
        }
        for t in transitions {
            let next = t["successor"].as_str().unwrap().to_string();
            if seen.insert(next.clone()) {
                queue.push_back(next);
            }
        }
    }
    assert!(saw_deadlock, "expected to reach deadlock state x = 2");
    assert_eq!(seen.len(), 3, "expected all 3 reachable states x = 0, 1, 2");
}

#[test]
fn caller_blocked_by_inner_guard_and_step_gated_action_differs_from_language_enabled() {
    let dir = TempDir::new("talia-step-takes-cases-ab");
    let entry = dir.0.join("main.tal");
    let source = concat!(
        "state x: 0..1\n",
        "state ready: Bool\n",
        "init {\n",
        "  x = 0\n",
        "  ready = False\n",
        "}\n",
        "action inner {\n",
        "  require x == 1\n",
        "  next { x' = 0 }\n",
        "}\n",
        "action outer {\n",
        "  inner\n",
        "}\n",
        "action gated_work {\n",
        "  next { ready' = False }\n",
        "}\n",
        "action arm {\n",
        "  require x == 0\n",
        "  next {\n",
        "    x' = 1\n",
        "    ready' = True\n",
        "  }\n",
        "}\n",
        "step {\n",
        "  choose {\n",
        "    outer\n",
        "    when ready {\n",
        "      gated_work\n",
        "    } else {\n",
        "      arm\n",
        "    }\n",
        "  }\n",
        "}\n",
        "invariant en_gated_work { enabled gated_work }\n",
        "spec main {}\n",
    );
    fs::write(&entry, source).unwrap();
    let cache = RevisionCache::new(vec![entry]);
    let session = Mutex::new(None);
    let (s0, b0) = step_start_json(&cache, r#"{"scenario":"main"}"#, &session);
    assert_eq!(s0, 200, "{b0}");

    let snapshot = cache.snapshot();
    let (checked, model) = compile_native(&snapshot).unwrap();
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(model, checked, &arena);
    let state0 = session.lock().unwrap().as_ref().unwrap().states[0]
        .clone()
        .load(&arena);
    assert!(
        explorer
            .eval_named_bool("main", "en_gated_work", &state0)
            .unwrap(),
        "language enabled gated_work is true at state 0"
    );

    let (st0, r0) = step_successors_json(&cache, r#"{"state":"0"}"#, &session);
    assert_eq!(st0, 200, "{r0}");
    let v0: serde_json::Value = serde_json::from_str(&r0).unwrap();
    assert_eq!(v0["step_takes"]["outer"], false, "{r0}");
    assert_eq!(v0["step_takes"]["inner"], false, "{r0}");
    assert_eq!(v0["step_takes"]["gated_work"], false, "{r0}");
    assert_eq!(v0["step_takes"]["arm"], true, "{r0}");
    let blocked0 = v0["blocked"].as_array().expect("blocked at state 0");
    let outer_b = blocked0
        .iter()
        .find(|b| b["action"] == "outer")
        .expect("outer listed in blocked via inner guard");
    assert_eq!(outer_b["guards"][0]["line"], 8, "{r0}");
    let inner_b = blocked0
        .iter()
        .find(|b| b["action"] == "inner")
        .expect("inner listed in blocked");
    assert_eq!(inner_b["guards"][0]["line"], 8, "{r0}");
    assert!(
        !blocked0.iter().any(|b| b["action"] == "gated_work"),
        "gated_work is not reached by step so has no blocked entry: {r0}"
    );

    let arm_succ = v0["transitions"][0]["successor"].as_str().unwrap();
    let (st1, r1) = step_successors_json(&cache, &format!(r#"{{"state":"{arm_succ}"}}"#), &session);
    assert_eq!(st1, 200, "{r1}");
    let v1: serde_json::Value = serde_json::from_str(&r1).unwrap();
    assert_eq!(v1["step_takes"]["outer"], true, "{r1}");
    assert_eq!(v1["step_takes"]["inner"], true, "{r1}");
    assert_eq!(v1["step_takes"]["gated_work"], true, "{r1}");
    assert_eq!(v1["step_takes"]["arm"], false, "{r1}");
}

#[test]
fn simple_execution_initial_state_reports_real_step_takes_and_blocked_guards() {
    let cache = RevisionCache::new(vec![PathBuf::from(
        "examples/public/drafts/simple-execution.tal",
    )]);
    let session = Mutex::new(None);
    let (s0, b0) = step_start_json(&cache, r#"{"scenario":"two_workers"}"#, &session);
    assert_eq!(s0, 200, "{b0}");
    let (status, resp) = step_successors_json(&cache, r#"{"state":"0"}"#, &session);
    assert_eq!(status, 200, "{resp}");
    let v: serde_json::Value = serde_json::from_str(&resp).unwrap();
    assert_eq!(v["step_takes"]["worker_progress"], true, "{resp}");
    assert_eq!(v["step_takes"]["publish_flag"], true, "{resp}");
    assert_eq!(v["step_takes"]["observe_neighbor"], false, "{resp}");
    assert_eq!(v["step_takes"]["finished"], false, "{resp}");
    let blocked = v["blocked"].as_array().expect("blocked array");
    let names: std::collections::BTreeSet<&str> = blocked
        .iter()
        .map(|b| b["action"].as_str().unwrap())
        .collect();
    assert!(!names.contains("worker_progress"), "{resp}");
    assert!(names.contains("observe_neighbor"), "{resp}");
    assert!(names.contains("finished"), "{resp}");
    let obs = blocked
        .iter()
        .find(|b| b["action"] == "observe_neighbor")
        .unwrap();
    assert_eq!(obs["guards"][0]["line"], 47, "{resp}");
}
