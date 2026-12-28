use super::*;

pub(super) const PAGE: &str = "http://127.0.0.1:4870/";

pub(super) fn session() -> Session {
    session_on(
        PathBuf::from("examples/public/drafts/simple-execution.tal"),
        Engine::Native,
    )
}

pub(super) fn reply(app: &Session, line: &str) -> Value {
    serde_json::from_str(&handle(app, line).expect("a request gets a reply")).unwrap()
}

pub(super) fn tool(app: &Session, name: &str, arguments: &str) -> Value {
    reply(
        app,
        &format!(
            r#"{{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{{"name":"{name}","arguments":{arguments}}}}}"#
        ),
    )
}

#[test]
fn initialize_answers_a_known_version_and_offers_the_newest_otherwise() {
    let app = session();
    let known = reply(
        &app,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26"}}"#,
    );
    assert_eq!(known["id"], 1);
    assert_eq!(known["result"]["protocolVersion"], "2025-03-26");
    assert_eq!(known["result"]["serverInfo"]["name"], "talia");
    assert!(
        known["result"]["instructions"]
            .as_str()
            .unwrap()
            .contains(PAGE)
    );
    let unknown = reply(
        &app,
        r#"{"jsonrpc":"2.0","id":"a","method":"initialize","params":{"protocolVersion":"1999-01-01"}}"#,
    );
    assert_eq!(unknown["id"], "a");
    assert_eq!(unknown["result"]["protocolVersion"], VERSIONS[0]);
}

#[test]
fn notifications_get_no_reply_and_bad_messages_get_errors() {
    let app = session();
    assert!(
        handle(
            &app,
            r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#
        )
        .is_none()
    );
    assert_eq!(reply(&app, "{")["error"]["code"], -32700);
    assert_eq!(reply(&app, "[]")["error"]["code"], -32600);
    assert_eq!(
        reply(&app, r#"{"jsonrpc":"2.0","id":2,"method":"nope"}"#)["error"]["code"],
        -32601
    );
    assert_eq!(
        reply(&app, r#"{"jsonrpc":"2.0","id":3,"method":"ping"}"#)["result"],
        json!({})
    );
}

#[test]
fn lists_the_tools_and_gives_the_page_address() {
    let app = session();
    let listed = reply(&app, r#"{"jsonrpc":"2.0","id":4,"method":"tools/list"}"#);
    let names = listed["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|tool| tool["name"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        names[..9],
        [
            "model",
            "check",
            "page",
            "views",
            "show_view",
            "arrange_views",
            "focus_view",
            "tidy_views",
            "hide_view"
        ]
    );
    let page = &tool(&app, "page", "{}")["result"];
    assert_eq!(page["isError"], false);
    assert_eq!(
        page["content"][0]["text"],
        json!({ "url": PAGE }).to_string()
    );
}

#[test]
fn model_tool_gives_a_short_index() {
    let app = session();
    let result = &tool(&app, "model", "{}")["result"];
    assert_eq!(result["isError"], false, "{result}");
    let index: Value =
        serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap();
    let files = index["files"].as_array().unwrap();
    for name in ["simple-execution.tal", "simple.tal"] {
        assert!(
            files
                .iter()
                .any(|file| file.as_str().unwrap().ends_with(&format!("/{name}"))),
            "{files:?}"
        );
    }
    assert!(
        index["scenarios"]
            .as_array()
            .unwrap()
            .contains(&json!("two_workers"))
    );
    let check = index["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|check| check["name"] == "everyone_eventually_finishes")
        .expect("the check is listed");
    assert_eq!(check["kind"], "temporal");
    assert!(
        check["at"].as_str().unwrap().ends_with("simple.tal:99"),
        "{check}"
    );
    assert!(!index["actions"].as_array().unwrap().is_empty());
    assert!(index["diagrams"][0]["states"].as_array().is_some());
    assert_eq!(index["diagrams"][0]["kind"], "enum", "{index}");
    assert!(index["diagrams"][0]["note"].is_null(), "{index}");
    assert!(tool(&app, "model", r#"{"x":1}"#)["result"]["isError"] == true);
}

#[test]
fn check_tool_runs_the_selected_scenario_without_a_graph() {
    let app = session();
    let result = &tool(&app, "check", r#"{"scenario":["two_workers"]}"#)["result"];
    assert_eq!(result["isError"], false, "{result}");
    let body: Value = serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(body["format"], "talia-check-v1");
    assert!(body.get("graph").is_none());
    assert!(!body["jobs"].as_array().unwrap().is_empty());
    assert_eq!(
        tool(&app, "check", r#"{"graph":true}"#)["result"]["isError"],
        true
    );
    assert_eq!(
        tool(&app, "check", r#"{"scenario":["missing"]}"#)["result"]["isError"],
        true
    );
    let quick = &tool(
        &app,
        "check",
        r#"{"scenario":["two_workers"],"timeout_seconds":30}"#,
    )["result"];
    assert_eq!(quick["isError"], false, "{quick}");
    for wrong in ["0", "601", "1.5", "\"60\""] {
        let result = &tool(&app, "check", &format!(r#"{{"timeout_seconds":{wrong}}}"#))["result"];
        assert_eq!(result["isError"], true, "{wrong}");
    }
    assert_eq!(tool(&app, "nope", "{}")["error"]["code"], -32602);
}

#[test]
fn view_tools_check_their_arguments_and_need_an_open_page() {
    let app = session();
    let error = |name: &str, arguments: &str| {
        let result = tool(&app, name, arguments)["result"].clone();
        assert_eq!(result["isError"], true, "{result}");
        result["content"][0]["text"].as_str().unwrap().to_string()
    };
    assert!(error("views", "{}").contains(PAGE));
    assert!(error("show_view", r#"{"kind":"sequence"}"#).contains(PAGE));
    assert!(error("hide_view", r#"{"id":1}"#).contains(PAGE));
    assert!(error("show_view", r#"{"kind":"table"}"#).contains("kind must be"));
    assert!(error("show_view", r#"{"kind":"grid","x":"a"}"#).contains("needs x and y"));
    assert!(error("show_view", r#"{"kind":"grid","x":"a","y":"a"}"#).contains("different"));
    assert!(error("show_view", r#"{"kind":"sequence","x":"a"}"#).contains("no axes"));
    assert!(error("hide_view", r#"{"id":0}"#).contains("1 or more"));
    assert!(error("views", r#"{"id":1}"#).contains("no argument"));
    assert!(error("show_view", r#"{"kind":"timeline","y":"a"}"#).contains("no axes"));
    assert!(error("show_view", r#"{"kind":"matrix"}"#).contains(PAGE));
    let arrange = |arguments: &str| error("arrange_views", arguments);
    assert!(arrange(r#"{"rows":[["machines","timeline"],["matrix"]]}"#).contains(PAGE));
    assert!(arrange(r#"{"rows":[["decision","overview"],["graph","claims"]]}"#).contains(PAGE));
    for kind in ["decision", "overview", "graph", "claims", "refinement"] {
        assert!(error("show_view", &json!({"kind":kind}).to_string()).contains(PAGE));
        assert!(error("focus_view", &json!({"drawing":kind}).to_string()).contains(PAGE));
    }
    assert!(error("show_view", r#"{"kind":"machine","state":"phase"}"#).contains(PAGE));
    assert!(error("show_view", r#"{"kind":"decision","state":"phase"}"#).contains("machine"));
    for args in [
        json!({"action":"filter","filters":{"origin":"External"}}),
        json!({"action":"select","kind":"action","name":"send"}),
        json!({"action":"take","index":0}),
        json!({"action":"step","index":1}),
        json!({"action":"run","name":"main"}),
        json!({"action":"play"}),
        json!({"action":"pause"}),
    ] {
        assert!(error("control_view", &args.to_string()).contains(PAGE));
    }
    for args in [
        json!({"action":"step","index":-1}),
        json!({"action":"select","name":"send"}),
        json!({"action":"play","name":"ignored"}),
        json!({"action":"filter","filters":{"origin":false}}),
        json!({"action":"unknown"}),
    ] {
        assert!(!error("control_view", &args.to_string()).contains(PAGE));
    }
    assert!(arrange(r#"{"rows":[]}"#).contains("list of rows"));
    assert!(arrange(r#"{"rows":[["machines"],[]]}"#).contains("list of rows"));
    assert!(arrange(r#"{"rows":[["unknown"]]}"#).contains("one of"));
    assert!(arrange(r#"{"rows":[["matrix"],["matrix"]]}"#).contains("named twice"));
    assert!(error("focus_view", r#"{"drawing":"timeline"}"#).contains(PAGE));
    assert!(error("focus_view", r#"{"drawing":"unknown"}"#).contains("one of"));
    assert!(error("tidy_views", "{}").contains(PAGE));
}

#[test]
fn a_view_command_gives_the_views_the_page_reports_or_its_reason() {
    let app = session();
    let open = app.app.views.open_page();
    let id = open.id;
    let views = std::sync::Arc::clone(&app.app);
    let page = std::thread::spawn(move || {
        let mut answered = 0;
        while answered < 2 {
            for command in views.views.take_commands(id) {
                answered += 1;
                let report = if command.contains("hide") {
                    format!(r#"{{"page":{id},"shown":[],"refused":"There is no view 9."}}"#)
                } else {
                    format!(r#"{{"page":{id},"shown":[{{"id":1,"kind":"sequence"}}]}}"#)
                };
                views.views.report(&report).unwrap();
            }
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
    });
    let shown = &tool(&app, "show_view", r#"{"kind":"sequence"}"#)["result"];
    assert_eq!(shown["isError"], false, "{shown}");
    assert!(
        shown["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("sequence")
    );
    let refused = &tool(&app, "hide_view", r#"{"id":9}"#)["result"];
    assert_eq!(refused["isError"], true, "{refused}");
    assert!(
        refused["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("no view 9")
    );
    page.join().unwrap();
    let listed = &tool(&app, "views", "{}")["result"];
    assert_eq!(listed["isError"], false, "{listed}");
    assert_eq!(
        listed["content"][0]["text"],
        format!(r#"{{"page":{id},"shown":[]}}"#)
    );
    let tidy = |arguments: &str| {
        let result = &tool(&app, "tidy_views", arguments)["result"];
        assert_eq!(result["isError"], true, "{result}");
        result["content"][0]["text"].as_str().unwrap().to_string()
    };
    assert!(tidy(r#"{"page":0}"#).contains("page must be"));
    assert!(tidy(r#"{"page":7}"#).contains("not open"));
    drop(open);
}

fn long_session(test: &str) -> (Session, PathBuf) {
    temp_session(
        test,
        "state count: 0..50000000\ninit { count = 0 }\naction tick {\n  require count < 50000000\n  \
         next { count' = count + 1 }\n}\nstep { choose { tick } }\n\
         invariant safe { count <= 50000000 }\nspec main { allow Deadlock }\n",
    )
}

fn temp_session(test: &str, text: &str) -> (Session, PathBuf) {
    let folder = std::env::temp_dir().join(format!("talia-mcp-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let entry = folder.join("model.tal");
    std::fs::write(&entry, text).unwrap();
    (session_on(entry, Engine::Native), folder)
}

fn session_on(entry: impl Into<PathBuf>, engine: Engine) -> Session {
    let entry = entry.into();
    let root = open::root(None, Some(&entry)).unwrap();
    Session::new(serve::app(entry, engine, None), PAGE.into(), root, true)
}

#[test]
fn a_check_that_times_out_is_no_error_and_decides_nothing() {
    let (session, folder) = long_session("timeout");
    let result = &tool(&session, "check", r#"{"timeout_seconds":1}"#)["result"];
    assert_eq!(result["isError"], false, "{result}");
    let report: Value =
        serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap();
    for job in report["jobs"].as_array().unwrap() {
        assert!(
            job["actual"] == "Timeout" || job["actual"] == "NotChecked",
            "{job}"
        );
        assert_ne!(job["actual"], "Holds", "{job}");
    }
    assert_eq!(report["stopped"], "the timeout", "{report}");
    std::fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn a_check_while_another_runs_is_busy() {
    let (session, folder) = long_session("busy");
    std::thread::scope(|scope| {
        let first = scope.spawn(|| tool(&session, "check", r#"{"timeout_seconds":5}"#));
        std::thread::sleep(std::time::Duration::from_millis(1500));
        let second = &tool(&session, "check", r#"{"timeout_seconds":1}"#)["result"];
        assert_eq!(second["isError"], true, "{second}");
        assert!(
            second["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("\"busy\":true")
        );
        assert_eq!(first.join().unwrap()["result"]["isError"], false);
    });
    std::fs::remove_dir_all(&folder).unwrap();
}

const SAFETY: &str = "tests/fixtures/contracts/bool_reflexive.tal";
const LIVENESS: &str = "tests/fixtures/contracts/strong_fairness.tal";
const FULL: &str = "full states, no fingerprints: ";

fn checked(app: &Session, arguments: &str) -> Value {
    let result = &tool(app, "check", arguments)["result"];
    assert_eq!(result["isError"], false, "{result}");
    serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap()
}

fn fingerprint_warnings(report: &Value) -> Vec<&Value> {
    let warnings = report["warnings"].as_array().unwrap().iter();
    warnings
        .filter(|warning| warning["kind"] == "fingerprint_collision")
        .collect()
}

fn reflexive(report: &Value) -> &Value {
    let jobs = report["jobs"].as_array().unwrap();
    jobs.iter()
        .find(|job| job["property"] == "reflexive")
        .unwrap()
}

fn full_states_lines(report: &Value) -> Vec<&str> {
    let clauses = report["clauses"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    clauses
        .iter()
        .filter_map(Value::as_str)
        .filter(|line| line.starts_with(FULL))
        .collect()
}

#[test]
fn the_check_tool_takes_the_fingerprint_default_and_exact_keeps_full_states() {
    let app = session_on(SAFETY, Engine::Native);
    let listed = reply(&app, r#"{"jsonrpc":"2.0","id":4,"method":"tools/list"}"#);
    let exact = &listed["result"]["tools"][1]["inputSchema"]["properties"]["exact"];
    assert_eq!(exact["type"], "boolean", "{listed}");
    assert_eq!(exact["default"], false);
    for arguments in ["{}", r#"{"exact":false}"#] {
        let report = checked(&app, arguments);
        let job = reflexive(&report);
        assert_eq!(job["actual"], "Holds", "{report}");
        assert_eq!(job["states"], 2);
        let warnings = fingerprint_warnings(&report);
        assert_eq!(warnings.len(), 1, "{report}");
        assert_eq!(warnings[0]["states"], 2);
        assert_eq!(warnings[0]["max_state_bytes"], 2);
        assert_eq!(warnings[0]["fingerprint_algorithm"], "polyval_fields");
        assert_eq!(warnings[0]["polyval_blocks"], 4);
        assert_eq!(
            warnings[0]["reference_bound"].as_f64(),
            Some(4.0 / 2f64.powi(128))
        );
        assert!(warnings[0].get("probability").is_none());
        assert!(full_states_lines(&report).is_empty(), "{report}");
    }
    let report = checked(&app, r#"{"exact":true}"#);
    assert!(report.get("cached").is_none(), "{report}");
    assert_eq!(reflexive(&report)["actual"], "Holds");
    assert_eq!(reflexive(&report)["states"], 2);
    assert!(fingerprint_warnings(&report).is_empty(), "{report}");
    let wrong = &tool(&app, "check", r#"{"exact":"yes"}"#)["result"];
    assert_eq!(wrong["isError"], true);
    assert!(wrong.to_string().contains("exact must be true or false"));
    let app = session_on(LIVENESS, Engine::Native);
    let report = checked(&app, "{}");
    assert!(fingerprint_warnings(&report).is_empty(), "{report}");
    let lines = full_states_lines(&report);
    assert_eq!(lines.len(), 1, "{report}");
    assert!(lines[0].ends_with("checks liveness, which reads every state again after the search"));
    assert!(full_states_lines(&checked(&app, r#"{"exact":true}"#)).is_empty());
    let app = session_on(SAFETY, Engine::Tlc);
    let refused = &tool(&app, "check", r#"{"exact":true}"#)["result"];
    assert_eq!(refused["isError"], true);
    assert!(
        refused
            .to_string()
            .contains("exact applies only to --engine native")
    );
}

#[test]
fn the_check_tool_gives_the_same_jobs_with_and_without_exact() {
    let violation = "state count: 0..3\ninit { count = 0 }\naction tick {\n  require count < 3\n  \
        next { count' = count + 1 }\n}\nstep { choose { tick } }\n\
        invariant small { count < 2 }\nspec main { allow Deadlock }\n";
    let holds = "state x: 0..2\nstate y: 0..2\ninit {\n  x = 0\n  y = 0\n}\naction right {\n  \
        require x < 2\n  next { x' = x + 1 }\n}\naction up {\n  require y < 2\n  \
        next { y' = y + 1 }\n}\nstep {\n  choose {\n    right\n    up\n  }\n}\n\
        invariant inside { x + y <= 4 }\nspec main { allow Deadlock }\n";
    for (test, text, property, actual, states) in [
        ("violation", violation, "small", "Counterexample", None),
        ("holds", holds, "inside", "Holds", Some(9)),
    ] {
        let (app, folder) = temp_session(test, text);
        let fingerprints = checked(&app, "{}");
        let exact = checked(&app, r#"{"exact":true}"#);
        assert_eq!(
            fingerprint_warnings(&fingerprints).len(),
            1,
            "{fingerprints}"
        );
        assert!(fingerprint_warnings(&exact).is_empty(), "{exact}");
        assert_eq!(fingerprints["jobs"], exact["jobs"]);
        let jobs = exact["jobs"].as_array().unwrap();
        let job = jobs.iter().find(|job| job["property"] == property).unwrap();
        assert_eq!(job["actual"], actual, "{job}");
        match states {
            Some(states) => assert_eq!(job["states"], states, "{job}"),
            None => assert_eq!(job["trace"]["steps"].as_array().unwrap().len(), 3, "{job}"),
        }
        std::fs::remove_dir_all(&folder).unwrap();
    }
}

#[test]
fn check_tool_keeps_single_scenario_native_graph_on_server() {
    let app = session();
    let result = &tool(&app, "check", r#"{"scenario":["two_workers"]}"#)["result"];
    assert_eq!(result["isError"], false, "{result}");
    let body: Value = serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap();
    assert!(body.get("graph").is_none(), "{body}");
    assert_eq!(body["graph_kept"], true, "{body}");
    let run = body["run"].as_u64().expect("kept run id");

    let graph_req = json!({ "scenario": ["two_workers"], "property": [], "run": run });
    let (status, graph_text) = app.app.graph_json(&graph_req.to_string());
    assert_eq!(status, 200, "{graph_text}");
    let graph: Value = serde_json::from_str(&graph_text).unwrap();
    assert!(graph.get("omitted").is_none(), "{graph}");
    assert!(
        !graph["states"].as_array().unwrap().is_empty(),
        "server kept concrete states: {graph}"
    );

    let (status, grid_text) = app.app.grid_json(&graph_req.to_string());
    assert_eq!(status, 200, "{grid_text}");
    let grid: Value = serde_json::from_str(&grid_text).unwrap();
    assert!(grid["states"].as_u64().unwrap() > 0, "{grid}");
}

#[test]
fn model_index_tells_a_fallback_machine_from_an_enum_machine() {
    let body = r#"{"diagnostics": [], "model": {"machines": [
        {"state": "busy", "kind": "bool", "nodes": [{"name": "False", "kind": "variant"}]},
        {"state": "phase", "kind": "enum", "nodes": [{"name": "Idle", "kind": "variant"}]}
    ]}}"#;
    let index = index::model_index(body).unwrap();
    assert_eq!(index["diagrams"][0]["kind"], "bool");
    assert_eq!(index["diagrams"][0]["note"], crate::view::FALLBACK_NOTE);
    assert_eq!(index["diagrams"][1]["kind"], "enum");
    assert!(index["diagrams"][1]["note"].is_null());
}
