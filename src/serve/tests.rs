use super::checking::check_selection;
use super::events::{preview_json_from_files, sse_event};
use super::http::response_for;
use super::model::model_json_from_sources;
use super::*;

fn request(method: &str, path: &str) -> Request {
    Request {
        method: method.into(),
        path: path.into(),
        host: Some("127.0.0.1:4870".into()),
        origin: None,
        body: String::new(),
    }
}

#[test]
fn requests_keep_their_host_and_origin_headers() {
    let parsed = Request::parse(
        "POST /api/check?x=1 HTTP/1.1\r\nhost: localhost:4870\r\nORIGIN:  http://localhost:4870 \r\nContent-Length: 2\r\n\r\n{}",
    )
    .unwrap();
    assert_eq!(parsed.path, "/api/check");
    assert_eq!(parsed.host.as_deref(), Some("localhost:4870"));
    assert_eq!(parsed.origin.as_deref(), Some("http://localhost:4870"));
    assert_eq!(parsed.body, "{}");
    let bare = Request::parse("GET / HTTP/1.1\r\n\r\nHost: localhost").unwrap();
    assert_eq!(bare.host, None);
    assert_eq!(bare.origin, None);
}

#[test]
fn routes_endpoints_and_unknown_paths() {
    let model = "{\"protocol\":\"talia-serve-v1\"}";
    assert_eq!(response_for(&request("GET", "/"), model, false).status, 200);
    assert_eq!(
        response_for(&request("GET", "/api/model"), model, false).body,
        model
    );
    assert_eq!(
        response_for(&request("GET", "/api/events"), model, false).kind,
        ResponseKind::Events
    );
    assert_eq!(
        response_for(&request("POST", "/api/check"), model, false).kind,
        ResponseKind::Check
    );
    assert_eq!(
        response_for(&request("POST", "/api/step/start"), model, false).kind,
        ResponseKind::StepStart
    );
    assert_eq!(
        response_for(&request("POST", "/api/views"), model, false).kind,
        ResponseKind::Views
    );
    assert_eq!(
        response_for(&request("GET", "/api/views"), model, false).status,
        405
    );
    assert_eq!(
        response_for(&request("POST", "/mcp"), model, false).kind,
        ResponseKind::Mcp
    );
    let get_mcp = response_for(&request("GET", "/mcp"), model, false);
    assert_eq!(get_mcp.status, 405);
    assert_eq!(get_mcp.allow, Some("POST"));
    assert_eq!(
        response_for(&request("GET", "/missing"), model, false).status,
        404
    );
    assert_eq!(
        response_for(&request("POST", "/api/model"), model, false).status,
        405
    );
}

#[test]
fn simple_model_json_has_publish_observe_done_edges() {
    let json = model_json_from_sources(&[
        (
            "simple.tal".into(),
            include_str!("../../examples/public/drafts/simple.tal").into(),
        ),
        (
            "simple-execution.tal".into(),
            include_str!("../../examples/public/drafts/simple-execution.tal").into(),
        ),
    ]);
    let value: serde_json::Value = serde_json::from_str(&json).unwrap();
    assert_eq!(value["protocol"], "talia-serve-v1");
    let model = &value["model"];
    assert_eq!(model["format"], "talia-view-v1");
    let machine = &model["machines"][0];
    let edge = |from: &str, to: &str| {
        machine["edges"].as_array().unwrap().iter().any(|edge| {
            edge["from"] == from && edge["to"] == serde_json::json!({"kind": "state", "name": to})
        })
    };
    assert!(edge("Publish", "Observe"), "{json}");
    assert!(edge("Observe", "Done"), "{json}");
    let finished = machine["edges"]
        .as_array()
        .unwrap()
        .iter()
        .find(|edge| edge["action"] == "finished")
        .unwrap();
    assert_eq!(finished["from"], "Done");
    assert_eq!(finished["preserves"], true);
    assert_eq!(finished["qualifier"], "all");
    let nodes = machine["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|node| node["name"].as_str().unwrap())
        .collect::<Vec<_>>();
    for name in ["Publish", "Observe", "Done"] {
        assert!(nodes.contains(&name), "{json}");
    }
    assert_eq!(
        machine["instances"],
        serde_json::json!({"keys": ["key"], "total": 0, "generic": true})
    );
    assert_eq!(
        machine["scenario_instances"][0],
        serde_json::json!({
            "scenario": "two_workers",
            "instances": {"keys": ["0", "1"], "total": 2, "generic": false},
        })
    );
    assert_eq!(machine["source"]["file"], "simple.tal");
}

#[test]
fn broken_model_json_has_parse_diagnostic() {
    let json = model_json_from_sources(&[("broken.tal".into(), "state".into())]);
    assert!(json.contains("\"model\":null"));
    assert!(json.contains("\"stage\":\"parse\""));
    assert!(json.contains("\"file\":\"broken.tal\""));
}

#[test]
fn busy_check_is_a_clear_conflict() {
    let response = response_for(&request("POST", "/api/check"), "", true);
    assert_eq!(response.status, 409);
    assert!(response.body.contains("\"busy\":true"));
    assert!(response.body.contains("a check is already running"));
}

#[test]
fn check_request_accepts_optional_selection_arrays() {
    assert_eq!(
        check_selection("").unwrap(),
        plan::SelectionRequest::default()
    );
    assert_eq!(
        check_selection(
            r#"{"scenario":["two_workers","three_workers"],"property":["safe","<structural>"]}"#
        )
        .unwrap(),
        plan::SelectionRequest {
            scenario: vec!["two_workers".into(), "three_workers".into()],
            property: vec!["safe".into(), "<structural>".into()],
        }
    );
    assert!(check_selection(r#"{"scenario":"two_workers"}"#).is_err());
    assert!(check_selection(r#"{"scenarios":[]}"#).is_err());
    assert!(check_selection(r#"{"graph":true}"#).is_ok());
    assert!(check_selection(r#"{"graph":1}"#).is_err());
    assert!(check_selection(r#"{"graph":true,"decision_flow":true}"#).is_ok());
    assert!(check_selection(r#"{"decision_flow":1}"#).is_err());
    assert!(check_selection(r#"{"human":true}"#).is_ok());
    assert!(check_selection(r#"{"human":"yes"}"#).is_err());
}

#[test]
fn check_sends_the_text_report_only_on_request() {
    let files = vec![PathBuf::from("examples/public/drafts/simple-execution.tal")];
    let run = |body: &str| {
        let (status, response) =
            check_json_from_files(&RevisionCache::new(files.clone()), body, Engine::Native);
        assert_eq!(status, 200);
        serde_json::from_str::<serde_json::Value>(&response).unwrap()
    };
    assert!(run("").get("human").is_none());
    let report = run(r#"{"human":true}"#);
    let human = report["human"].as_str().unwrap();
    let property = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|job| job["property"].as_str())
        .find(|name| !name.starts_with('<'))
        .unwrap();
    assert!(human.contains(property));
    assert!(!human.contains('\u{1b}'));
}

#[test]
fn the_same_request_at_the_same_source_gets_the_kept_result() {
    let cache = RevisionCache::new(vec![PathBuf::from(
        "examples/public/drafts/simple-execution.tal",
    )]);
    let kept = KeptResults::default();
    let run = |body: &str| check_json_within(&cache, &kept, body, Engine::Native, CHECK_TIMEOUT);
    assert_eq!(run(r#"{"kept":true}"#), (204, String::new()));
    let value = |body: &str| {
        let (status, response) = run(body);
        assert_eq!(status, 200);
        serde_json::from_str::<serde_json::Value>(&response).unwrap()
    };
    let first = value(r#"{"graph":true}"#);
    assert!(first.get("cached").is_none());
    let again = value(r#"{"graph":true}"#);
    assert_eq!(again["cached"], true);
    assert_eq!(again["jobs"], first["jobs"]);
    assert_eq!(again["graph"], first["graph"]);
    let small = value(r#"{"graph":true,"decision_flow":true}"#);
    assert!(small.get("cached").is_none());
    assert!(small.get("decision_flow").is_none());
    for field in ["states", "edges", "initial"] {
        assert_eq!(
            small["graph"][field].as_array().unwrap().len(),
            first["graph"][field].as_array().unwrap().len()
        );
    }
    assert!(value("").get("cached").is_none());
    let opened = value(r#"{"kept":true,"human":true}"#);
    assert_eq!(opened["cached"], true);
    assert!(opened.get("graph").is_none());
    assert!(opened["human"].is_string());
}

#[test]
fn a_page_that_opens_gets_the_result_file_until_the_source_changes() {
    let cache = RevisionCache::new(vec![PathBuf::from(
        "examples/public/drafts/simple-execution.tal",
    )]);
    let revision = cache.snapshot().revision;
    let (snapshot, record) = (cache.snapshot(), kept::tests::record(&cache));
    let files = snapshot.files();
    let folder = std::env::temp_dir().join(format!("talia-serve-report-{}", std::process::id()));
    fs::create_dir_all(&folder).unwrap();
    let file = folder.join("result.json");
    fs::write(
        &file,
        format!(
            r#"{{"format":"talia-check-v1","jobs":[{{"property":"p","actual":"Holds"}}],{record}}}"#
        ),
    )
    .unwrap();
    let kept = KeptResults::default();
    kept.set_file(Some(file.clone()), revision);
    let opened = |kept: &KeptResults| {
        check_json_within(
            &cache,
            kept,
            r#"{"kept":true}"#,
            Engine::Native,
            CHECK_TIMEOUT,
        )
    };
    let (status, body) = opened(&kept);
    assert_eq!(status, 200);
    let report = serde_json::from_str::<serde_json::Value>(&body).unwrap();
    assert_eq!(report["protocol"], PROTOCOL);
    assert_eq!(report["cached"], true);
    assert_eq!(report["jobs"][0]["property"], "p");
    assert!(
        report["report_file"]
            .as_str()
            .unwrap()
            .ends_with("result.json")
    );
    kept.set_file(Some(file.clone()), revision + 1);
    assert_eq!(opened(&kept).0, 204);
    let job = |scenario: &str| format!(r#"{{"property":"p","scenario":"{scenario}"}}"#);
    let with_graph = |jobs: String| {
        fs::write(
            &file,
            format!(r#"{{"format":"talia-check-v1","graph":{{}},"jobs":[{jobs}],{record}}}"#),
        )
        .unwrap();
        kept::read_report_file(&file, false, &files)
            .unwrap()
            .contains("\"graph\"")
    };
    assert!(with_graph(job("a")));
    assert!(!with_graph(format!("{},{}", job("a"), job("b"))));
    let large = format!(
        r#"{{"format":"talia-check-v1","graph":{{"values":"{}"}},"jobs":[],{record}}}"#,
        "x".repeat(3_000_000)
    );
    fs::write(&file, large).unwrap();
    let report = kept::read_report_file(&file, false, &files).unwrap();
    assert!(report.len() < 1_000 && report.contains(r#""graph_omitted":"too_many_states""#));
    fs::write(&file, r#"{"jobs":[]}"#).unwrap();
    assert!(
        kept::read_report_file(&file, false, &files)
            .unwrap_err()
            .contains("talia-check-v1")
    );
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn the_workbench_never_accepts_an_unverified_view() {
    let files = vec![PathBuf::from(
        "tests/fixtures/view-safety/safe-unknown/tautology_guard.tal",
    )];
    let (status, response) =
        check_json_from_files(&RevisionCache::new(files.clone()), "", Engine::Native);
    assert_eq!(status, 200);
    let report = serde_json::from_str::<serde_json::Value>(&response).unwrap();
    let conditional = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["view"]["conditional"].is_string())
        .collect::<Vec<_>>();
    assert!(!conditional.is_empty());
    for job in conditional {
        assert_eq!(job["view"]["accepted"], false);
        assert_eq!(job["matched"], false);
    }
    for body in [
        r#"{"unverified_view":true}"#,
        r#"{"unverified_view":false}"#,
    ] {
        let (status, response) =
            check_json_from_files(&RevisionCache::new(files.clone()), body, Engine::Native);
        assert_eq!(status, 400, "{response}");
        assert!(
            response.contains("talia check --unverified-view"),
            "{response}"
        );
    }
}

#[test]
fn check_request_rejects_unknown_selection_before_starting_engine() {
    let files = vec![PathBuf::from("examples/public/drafts/simple-execution.tal")];
    let (status, response) = check_json_from_files(
        &RevisionCache::new(files),
        r#"{"scenario":["two_worker"]}"#,
        Engine::Native,
    );
    assert_eq!(status, 422, "{response}");
    assert!(
        response.contains("Did you mean \\\"two_workers\\\"?"),
        "{response}"
    );
}

#[test]
fn stepping_returns_initial_state_and_enabled_leaf_actions() {
    let files = vec![PathBuf::from(
        "examples/public/drafts/handshake-execution.tal",
    )];
    let cache = RevisionCache::new(files);
    let session = Mutex::new(None);
    let (status, start) = step_start_json(&cache, "{\"scenario\":\"main\"}", &session);
    assert_eq!(status, 200, "{start}");
    assert!(start.contains("\"id\":\"0\""), "{start}");
    assert!(start.contains("\"name\":\"p\",\"value\":0"), "{start}");

    let (status, successors) = step_successors_json(&cache, "{\"state\":\"0\"}", &session);
    assert_eq!(status, 200, "{successors}");
    assert!(
        successors.contains("\"action\":\"produce\""),
        "{successors}"
    );
    assert!(successors.contains("\"successor\":\"1\""), "{successors}");
    assert!(successors.contains("\"changes\":"), "{successors}");
}

#[test]
fn preview_event_uses_native_check_jobs() {
    let files = vec![PathBuf::from("examples/public/drafts/simple-execution.tal")];
    let cancelled = AtomicBool::new(false);
    let payload = preview_json_from_files(&RevisionCache::new(files), &cancelled).unwrap();
    let event = sse_event("preview", &payload);
    assert!(event.starts_with("event: preview\ndata: "), "{event}");
    assert!(payload.contains("\"preview\":true"), "{payload}");
    assert!(payload.contains("\"engine\":\"native\""), "{payload}");
    assert!(
        payload.contains("\"property\":\"everyone_eventually_finishes\"")
            && payload.contains("\"actual\":\"Counterexample\""),
        "{payload}"
    );
}

#[test]
fn cancelled_preview_is_not_emitted() {
    let files = vec![PathBuf::from("examples/public/drafts/simple-execution.tal")];
    let cancelled = AtomicBool::new(true);
    assert!(preview_json_from_files(&RevisionCache::new(files), &cancelled).is_none());
}

#[test]
fn layout_route_returns_the_engine_output() {
    let mut post = request("POST", "/api/layout");
    post.body = "v 2\ndir R\nnode 60 30 1 0\nnode 60 30 0 0\nedge 0 1 40 12\n".into();
    let response = response_for(&post, "", true);
    assert_eq!(response.status, 200);
    assert_eq!(response.kind, ResponseKind::Fixed);
    assert_eq!(
        response.body,
        crate::view::diagram_layout::layout(&post.body)
    );
    assert_eq!(
        response
            .body
            .lines()
            .filter(|line| line.starts_with("node "))
            .count(),
        2
    );
    let body = "dir R\nnode 600 360 1 0\nnode 600 360 0 0\nnode 600 360 0 0\nedge 0 1 400 120\nedge 0 2 400 120\n";
    let height = |rows: u32| {
        let mut p = request("POST", "/api/layout");
        p.body = format!("v 2\nroute {rows} 160 140 170 120 90 140 70 15\n{body}");
        let out = response_for(&p, "", false).body;
        out.lines()
            .nth(1)
            .and_then(|l| l.split(' ').nth(2)?.parse::<i64>().ok())
            .unwrap_or(0)
    };
    assert!(height(2000) > height(200));
    post.body = "not a diagram".into();
    assert!(
        response_for(&post, "", false)
            .body
            .starts_with("v 2\nerror 1 the request has no version line")
    );
    post.body = "v 1\nnode 600 360 1 0\n".into();
    assert!(
        response_for(&post, "", false)
            .body
            .starts_with("v 2\nerror 1 the request is in version `v 1`")
    );
    assert_eq!(
        response_for(&request("GET", "/api/layout"), "", false).status,
        405
    );
}
