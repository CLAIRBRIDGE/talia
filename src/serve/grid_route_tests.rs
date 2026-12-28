use super::super::{checking::check_selection, http::response_for};
use super::*;
use serde_json::{Value, json};
use std::collections::BTreeMap;

const CASES: &str = include_str!("../../serve-ui/src/fixtures/grid-cases.json");

#[derive(Deserialize)]
struct Case {
    name: String,
    graph: Box<RawValue>,
    candidates: Vec<String>,
    ranked: Value,
    auto: Value,
    grids: Vec<GridCase>,
}

#[derive(Deserialize)]
struct GridCase {
    x: String,
    y: String,
    grid: Value,
}

fn source() -> RevisionCache {
    RevisionCache::new(vec![PathBuf::from(
        "examples/public/drafts/simple-execution.tal",
    )])
}

fn cases() -> Vec<Case> {
    serde_json::from_str(CASES).unwrap()
}

fn case(name: &str) -> Case {
    cases().into_iter().find(|case| case.name == name).unwrap()
}

fn folder(test: &str) -> PathBuf {
    let folder =
        std::env::temp_dir().join(format!("talia-serve-grid-{}-{test}", std::process::id()));
    fs::create_dir_all(&folder).unwrap();
    folder
}

fn result_file(cache: &RevisionCache, file: &Path, graph: &str, scenarios: &[&str]) -> KeptResults {
    let jobs: Vec<String> = scenarios
        .iter()
        .map(|scenario| format!(r#"{{"property":"p","scenario":"{scenario}","actual":"Holds"}}"#))
        .collect();
    let text = format!(
        r#"{{"format":"talia-check-v1","graph":{graph},"jobs":[{}],{}}}"#,
        jobs.join(","),
        kept::tests::record(cache)
    );
    fs::write(file, text).unwrap();
    let kept = KeptResults::default();
    kept.set_file(Some(file.to_path_buf()), cache.snapshot().revision);
    kept
}

fn ask(cache: &RevisionCache, kept: &KeptResults, body: Value) -> (u16, Value) {
    let (status, text) = grid_json(cache, kept, &body.to_string());
    (status, serde_json::from_str(&text).unwrap())
}

fn slim(grid: &Value) -> Value {
    let cells = grid["cells"].as_array().unwrap();
    let index = |cell: &Value| {
        cells
            .iter()
            .position(|other| other["key"] == cell["key"])
            .unwrap()
    };
    let sent_cells: Vec<Value> = cells
        .iter()
        .map(|cell| {
            json!({
                "key": cell["key"], "col": cell["col"], "row": cell["row"],
                "count": cell["count"], "initial": cell["initial"],
            })
        })
        .collect();
    let links: Vec<Value> = grid["links"]
        .as_array()
        .unwrap()
        .iter()
        .map(|link| {
            json!({
                "from": index(&link["from"]), "to": index(&link["to"]), "count": link["count"],
                "actions": link["actions"], "back": link["back"], "blocked": link["blocked"],
                "span": link["span"],
            })
        })
        .collect();
    json!({
        "x": grid["x"], "y": grid["y"], "cols": grid["cols"], "rows": grid["rows"],
        "cells": sent_cells, "links": links,
        "shared": grid["shared"], "steps": grid["steps"], "inside": grid["inside"],
    })
}

fn axes_of(auto: &Value) -> Value {
    if auto.is_null() {
        return Value::Null;
    }
    json!({"x": auto["x"], "y": auto["y"]})
}

#[test]
fn the_grid_of_a_result_file_is_the_grid_of_the_page() {
    let cache = source();
    let folder = folder("cases");
    for (index, case) in cases().iter().enumerate() {
        let name = &case.name;
        let file = folder.join(format!("case-{index}.json"));
        let kept = result_file(&cache, &file, case.graph.get(), &["main"]);
        let (status, answer) = ask(&cache, &kept, json!({}));
        assert_eq!(status, 200, "{name}: {answer}");
        assert_eq!(answer["protocol"], PROTOCOL);
        assert_eq!(answer["candidates"], json!(case.candidates), "{name}");
        assert_eq!(answer["ranked"], case.ranked, "{name}");
        assert_eq!(answer["auto"], axes_of(&case.auto), "{name}");
        assert_eq!(answer["states"], json!(states_of(case)), "{name}");
        assert!(answer.get("grid").is_none(), "{name}");
        for grid in &case.grids {
            let (x, y) = (&grid.x, &grid.y);
            let body = json!({"axes": {"x": x, "y": y}});
            let (status, answer) = ask(&cache, &kept, body);
            if case.candidates.contains(x) && case.candidates.contains(y) {
                assert_eq!(status, 200, "{name}: {x} {y}: {answer}");
                assert_eq!(answer["grid"], slim(&grid.grid), "{name}: {x} {y}");
                assert_eq!(answer["candidates"], json!(case.candidates), "{name}");
            } else {
                assert_eq!(status, 400, "{name}: {x} {y}: {answer}");
                assert!(answer["diagnostics"][0]["message"].is_string());
            }
        }
    }
    fs::remove_dir_all(&folder).unwrap();
}

fn states_of(case: &Case) -> usize {
    let graph: Value = serde_json::from_str(case.graph.get()).unwrap();
    graph["states"].as_array().unwrap().len()
}

#[test]
fn a_cell_request_gives_the_states_of_the_cell() {
    let cache = source();
    let folder = folder("cells");
    for (name, x, y) in [
        ("real two_phase", "rm_state[R2]", "rm_state[R1]"),
        ("map with missing keys", "m[2]", "m[1]"),
    ] {
        let file = folder.join("result.json");
        let kept = result_file(&cache, &file, case(name).graph.get(), &["main"]);
        let axes = json!({"x": x, "y": y});
        let (status, answer) = ask(&cache, &kept, json!({"axes": axes}));
        assert_eq!(status, 200, "{name}: {answer}");
        let grid = &answer["grid"];
        let mut most = 0;
        for cell in grid["cells"].as_array().unwrap() {
            let value = |axis: &str, at: &str| {
                let at = cell[at].as_i64().unwrap();
                usize::try_from(at).map_or(Value::Null, |at| grid[axis][at].clone())
            };
            let (at_x, at_y) = (value("cols", "col"), value("rows", "row"));
            let body = json!({"axes": axes, "cell": {"x": at_x, "y": at_y}});
            let (status, answer) = ask(&cache, &kept, body);
            assert_eq!(status, 200, "{name}: {answer}");
            let count = cell["count"].as_u64().unwrap();
            assert_eq!(answer["cell_total"], count, "{name}: {cell}");
            assert!(answer.get("grid").is_none());
            let states = answer["cell_states"].as_array().unwrap();
            assert_eq!(states.len() as u64, count.min(50), "{name}: {cell}");
            for state in states {
                let at = |axis: &str| state.get(axis).cloned().unwrap_or(Value::Null);
                assert_eq!((at(x), at(y)), (at_x.clone(), at_y.clone()), "{name}");
            }
            most = most.max(count);
        }
        assert!(most > 1, "{name}");
    }
    let kept = result_file(
        &cache,
        &folder.join("result.json"),
        case("real two_phase").graph.get(),
        &["main"],
    );
    let body = json!({
        "axes": {"x": "rm_state[R2]", "y": "rm_state[R1]"},
        "cell": {"x": "nowhere", "y": null},
    });
    let (status, answer) = ask(&cache, &kept, body);
    assert_eq!((status, answer["cell_total"].clone()), (200, json!(0)));
    let (status, _) = ask(&cache, &kept, json!({"cell": {"x": "a", "y": "b"}}));
    assert_eq!(status, 400);
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn with_no_graph_the_grid_route_says_not_found() {
    let cache = source();
    let kept = KeptResults::default();
    let (status, answer) = ask(&cache, &kept, json!({}));
    assert_eq!(status, 404);
    assert_eq!(answer["protocol"], PROTOCOL);
    assert!(answer["diagnostics"][0]["message"].is_string());
    let (status, _) = check_json_within(&cache, &kept, "", Engine::Native, CHECK_TIMEOUT);
    assert_eq!(status, 200);
    assert_eq!(ask(&cache, &kept, json!({})).0, 404);
    assert_eq!(ask(&cache, &kept, json!({"graph": true})).0, 400);
    assert_eq!(ask(&cache, &kept, json!({"scenario": "main"})).0, 400);
}

#[test]
fn a_check_on_the_server_leaves_its_graph_there() {
    let cache = source();
    let kept = KeptResults::default();
    let check = |body: &str| {
        let (status, text) = check_json_within(&cache, &kept, body, Engine::Native, CHECK_TIMEOUT);
        assert_eq!(status, 200, "{text}");
        text
    };
    let page = check(r#"{"graph":true}"#);
    let fields: BTreeMap<String, Box<RawValue>> = serde_json::from_str(&page).unwrap();
    let graph = fields["graph"].get();
    let served: Value =
        serde_json::from_str(&check(r#"{"graph":true,"graph_on_server":true}"#)).unwrap();
    assert!(served.get("graph").is_none());
    assert!(served.get("graph_omitted").is_none());
    assert_eq!(served["graph_kept"], true);
    assert_eq!(served["cached"], true);
    let opened: Value =
        serde_json::from_str(&check(r#"{"kept":true,"graph_on_server":true}"#)).unwrap();
    assert!(opened.get("graph").is_none());
    assert_eq!(opened["graph_kept"], true);
    let again: Value = serde_json::from_str(&check(r#"{"graph":true}"#)).unwrap();
    assert!(again.get("graph").is_some() && again.get("graph_kept").is_none());
    assert!(check_selection(r#"{"graph_on_server":1}"#).is_err());
    let data = GridData::from_json(graph).unwrap();
    let (status, answer) = ask(&cache, &kept, json!({"scenario": [], "property": []}));
    assert_eq!(status, 200, "{answer}");
    assert_eq!(answer["candidates"], json!(data.candidates()));
    assert_eq!(
        answer["ranked"],
        serde_json::to_value(data.rank_axes()).unwrap()
    );
    assert_eq!(answer["states"], json!(data.states()));
    let auto = serde_json::to_value(data.auto_axes()).unwrap();
    assert_eq!(answer["auto"], axes_of(&auto));
    if !auto.is_null() {
        let (x, y) = (auto["x"].as_str().unwrap(), auto["y"].as_str().unwrap());
        let (status, answer) = ask(&cache, &kept, json!({"axes": {"x": x, "y": y}}));
        assert_eq!(status, 200, "{answer}");
        let orders = cache
            .snapshot()
            .checked()
            .ok()
            .map(super::enum_orders)
            .unwrap_or_default();
        let full = serde_json::to_value(data.build_grid_with_orders(x, y, &orders)).unwrap();
        assert_eq!(answer["grid"], slim(&full));
    }
    let (status, _) = ask(&cache, &kept, json!({"property": ["<structural>"]}));
    assert_eq!(status, 404);
}

#[test]
fn a_result_file_leaves_its_graph_on_the_server_on_request() {
    let cache = source();
    let folder = folder("file");
    let file = folder.join("result.json");
    let graph = case("real tickets").graph;
    let kept = result_file(&cache, &file, graph.get(), &["main"]);
    let opened = |kept: &KeptResults, body: &str| {
        let (status, text) = check_json_within(&cache, kept, body, Engine::Native, CHECK_TIMEOUT);
        assert_eq!(status, 200, "{text}");
        text
    };
    let served: Value =
        serde_json::from_str(&opened(&kept, r#"{"kept":true,"graph_on_server":true}"#)).unwrap();
    assert!(served.get("graph").is_none());
    assert_eq!(served["graph_kept"], true);
    assert!(
        served["report_file"]
            .as_str()
            .unwrap()
            .ends_with("result.json")
    );
    let sent = opened(&kept, r#"{"kept":true}"#);
    assert!(sent.contains(graph.get()));
    assert!(!sent.contains("graph_kept"));
    assert_eq!(ask(&cache, &kept, json!({})).0, 200);
    assert_eq!(ask(&cache, &kept, json!({"file": true})).0, 200);
    assert_eq!(ask(&cache, &kept, json!({"file": false})).0, 404);
    let joined = result_file(&cache, &file, graph.get(), &["a", "b"]);
    let served: Value =
        serde_json::from_str(&opened(&joined, r#"{"kept":true,"graph_on_server":true}"#)).unwrap();
    assert!(served.get("graph").is_none() && served.get("graph_kept").is_none());
    assert_eq!(ask(&cache, &joined, json!({})).0, 404);
    let large = format!(r#"{{"values":"{}"}}"#, "x".repeat(3_000_000));
    let kept = result_file(&cache, &file, &large, &["main"]);
    let snapshot = cache.snapshot();
    let files = snapshot.files();
    assert!(
        kept::read_report_file(&file, false, &files)
            .unwrap()
            .contains(r#""graph_omitted":"too_many_states""#)
    );
    let served: Value =
        serde_json::from_str(&kept::read_report_file(&file, true, &files).unwrap()).unwrap();
    assert_eq!(served["graph_kept"], true);
    assert!(served.get("graph_omitted").is_none());
    assert_eq!(ask(&cache, &kept, json!({})).0, 422);
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn a_result_file_with_a_graph_folder_answers_the_grid() {
    let cache = source();
    let folder = folder("graph-dir");
    let case = case("real two_phase");
    super::super::grid::tests::write_folder(case.graph.get(), &folder.join("graph"));
    kept::tests::stamp_folder(&folder.join("graph"), &cache, "r1");
    let file = folder.join("result.json");
    let record = kept::tests::record(&cache);
    let write_run = |graph_dir: &str, scenarios: &str, run: &str| {
        let text = format!(
            r#"{{"format":"talia-check-v1","graph_dir":{},"graph_run":"{run}","jobs":[{scenarios}],{record}}}"#,
            json!(graph_dir)
        );
        fs::write(&file, text).unwrap();
        let kept = KeptResults::default();
        kept.set_file(Some(file.clone()), cache.snapshot().revision);
        kept
    };
    let write = |graph_dir: &str, scenarios: &str| write_run(graph_dir, scenarios, "r1");
    let main = r#"{"property":"p","scenario":"main","actual":"Holds"}"#;
    let kept = write("graph", main);
    let (status, answer) = ask(&cache, &kept, json!({"file": true}));
    assert_eq!(status, 200, "{answer}");
    assert_eq!(answer["candidates"], json!(case.candidates));
    assert_eq!(answer["ranked"], case.ranked);
    assert_eq!(answer["auto"], axes_of(&case.auto));
    assert_eq!(answer["states"], json!(states_of(&case)));
    for grid in &case.grids {
        let (x, y) = (&grid.x, &grid.y);
        if case.candidates.contains(x) && case.candidates.contains(y) {
            let (status, answer) = ask(&cache, &kept, json!({"axes": {"x": x, "y": y}}));
            assert_eq!(status, 200, "{x} {y}: {answer}");
            assert_eq!(answer["grid"], slim(&grid.grid), "{x} {y}");
        }
    }
    let files = cache.snapshot();
    let files = files.files();
    let served: Value =
        serde_json::from_str(&kept::read_report_file(&file, true, &files).unwrap()).unwrap();
    assert_eq!(served["graph_kept"], true);
    let sent: Value =
        serde_json::from_str(&kept::read_report_file(&file, false, &files).unwrap()).unwrap();
    assert_eq!(sent["graph_omitted"], "too_many_states");
    assert!(sent.get("graph").is_none() && sent.get("graph_kept").is_none());
    let absolute = folder.join("graph").display().to_string();
    let kept = write(&absolute, main);
    assert_eq!(ask(&cache, &kept, json!({})).0, 200);
    let kept = write("/another/machine/out/graph", main);
    assert_eq!(ask(&cache, &kept, json!({})).0, 200);
    let kept = write("out/graph", main);
    assert_eq!(ask(&cache, &kept, json!({})).0, 200);
    let kept = write("missing", main);
    assert_eq!(ask(&cache, &kept, json!({})).0, 422);
    let named = folder.join("runs").join("a").join("graph");
    let other = cases()
        .into_iter()
        .find(|case| case.name == "real tickets")
        .unwrap();
    super::super::grid::tests::write_folder(other.graph.get(), &named);
    kept::tests::stamp_folder(&named, &cache, "r2");
    let kept = write_run("runs/a/graph", main, "r2");
    let (status, answer) = ask(&cache, &kept, json!({"file": true}));
    assert_eq!(status, 200, "{answer}");
    assert_eq!(answer["candidates"], json!(other.candidates));
    let kept = write_run("elsewhere/graph", main, "r3");
    let (status, answer) = ask(&cache, &kept, json!({"file": true}));
    assert_eq!(status, 422, "{answer}");
    assert!(answer.to_string().contains("hold another run"), "{answer}");
    let other = main.replace("main", "other");
    let kept = write("graph", &format!("{main},{other}"));
    assert_eq!(ask(&cache, &kept, json!({})).0, 404);
    let served: Value =
        serde_json::from_str(&kept::read_report_file(&file, true, &files).unwrap()).unwrap();
    assert!(served.get("graph_kept").is_none() && served.get("graph_dir").is_none());
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn grid_route_preserves_declared_enum_variant_order() {
    let dir = folder("enum-order");
    let model = dir.join("login.tal");
    fs::write(
        &model,
        "type Session {\n  SignedOut\n  Checking\n  SignedIn\n}\n\
         type WrongTries {\n  NoWrongTries\n  OneWrongTry\n  TwoWrongTries\n  LockedOut\n}\n\
         state session: Session\n\
         state wrong_tries: WrongTries\n\
         init {\n\
           session = SignedOut\n\
           wrong_tries = NoWrongTries\n\
         }\n\
         action submit {\n\
           require session == SignedOut\n\
           next { session' = Checking }\n\
         }\n\
         action ok {\n\
           require session == Checking\n\
           next {\n\
             session' = SignedIn\n\
             wrong_tries' = NoWrongTries\n\
           }\n\
         }\n\
         action fail {\n\
           require session == Checking\n\
           next {\n\
             session' = SignedOut\n\
             wrong_tries' = case wrong_tries {\n\
               NoWrongTries -> OneWrongTry\n\
               OneWrongTry -> TwoWrongTries\n\
               TwoWrongTries -> LockedOut\n\
               LockedOut -> LockedOut\n\
             }\n\
           }\n\
         }\n\
         action reset {\n\
           require wrong_tries == LockedOut\n\
           next { wrong_tries' = NoWrongTries }\n\
         }\n\
         step { choose {\n  submit\n  ok\n  fail\n  reset\n} }\n\
         spec main { allow Deadlock }\n",
    )
    .unwrap();
    let cache = RevisionCache::new(vec![model]);
    let kept = KeptResults::default();
    let (status, body) = check_json_within(
        &cache,
        &kept,
        r#"{"graph":true,"graph_on_server":true}"#,
        Engine::Native,
        CHECK_TIMEOUT,
    );
    assert_eq!(status, 200, "{body}");
    let (status, answer) = ask(
        &cache,
        &kept,
        json!({"axes": {"x": "wrong_tries", "y": "session"}}),
    );
    assert_eq!(status, 200, "{answer}");
    assert_eq!(
        answer["grid"]["cols"],
        json!(["NoWrongTries", "OneWrongTry", "TwoWrongTries", "LockedOut"]),
        "{answer}"
    );
    assert_eq!(
        answer["grid"]["rows"],
        json!(["SignedOut", "Checking", "SignedIn"]),
        "{answer}"
    );
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_grid_route_runs_while_a_check_runs() {
    let request = Request {
        method: "POST".into(),
        path: "/api/grid".into(),
        host: Some("127.0.0.1:4870".into()),
        origin: None,
        body: String::new(),
    };
    let response = response_for(&request, "", true);
    assert_eq!((response.status, response.kind), (200, ResponseKind::Grid));
    let mut get = request;
    get.method = "GET".into();
    assert_eq!(response_for(&get, "", false).status, 405);
}
