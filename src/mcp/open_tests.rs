use super::tests::{PAGE, reply, session, tool};
use super::*;

const TWO_FAILURES: &str = "state count: 0..5\ninit { count = 0 }\naction tick {\n  require count < 5\n  \
     next { count' = count + 1 }\n}\nstep { choose { tick } }\ninvariant early { count <= 1 }\n\
     invariant late { count <= 3 }\ninvariant bounded { count <= 5 }\nspec main { allow Deadlock }\n";

const OTHER: &str = "state light: 0..2\ninit { light = 0 }\naction turn {\n  next { light' = (light + 1) % 3 }\n}\n\
     step { choose { turn } }\ninvariant dim { light <= 1 }\nspec main {}\n";

const SECRET: &str = "a line that must never show in a reply";

fn folder(test: &str) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("talia-mcp-open-{}-{test}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(folder.join("root")).unwrap();
    folder.canonicalize().unwrap()
}

fn empty_session(root: &std::path::Path) -> Session {
    let root = open::root(Some(root), None).unwrap();
    Session::new(
        serve::app_without_model(None, Engine::Native, None),
        PAGE.into(),
        root,
        false,
    )
}

fn result(app: &Session, name: &str, arguments: &str) -> (bool, String) {
    let reply = tool(app, name, arguments);
    let result = &reply["result"];
    (
        result["isError"] == true,
        result["content"][0]["text"]
            .as_str()
            .unwrap_or_default()
            .to_string(),
    )
}

#[test]
fn a_session_without_a_model_asks_for_open_first() {
    let folder = folder("none");
    let app = empty_session(&folder.join("root"));
    for (name, arguments) in [
        ("model", "{}"),
        ("check", "{}"),
        ("select_trace", r#"{"job":"early"}"#),
        ("focus_step", r#"{"step":0}"#),
    ] {
        let (error, text) = result(&app, name, arguments);
        assert!(error, "{name}: {text}");
        assert!(
            text.starts_with("No model is open. Call open"),
            "{name}: {text}"
        );
    }
    let initialized = reply(
        &app,
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18"}}"#,
    );
    let instructions = initialized["result"]["instructions"].as_str().unwrap();
    assert!(instructions.contains("call open"), "{instructions}");
    assert!(app.app.model_json().contains("no model is open"));
    let _ = std::fs::remove_dir_all(folder);
}

#[test]
fn open_takes_a_valid_model_and_keeps_the_model_it_had_for_an_invalid_one() {
    let folder = folder("valid");
    let root = folder.join("root");
    std::fs::write(root.join("two.tal"), TWO_FAILURES).unwrap();
    std::fs::write(root.join("broken.tal"), "state count: 0..\n").unwrap();
    let app = empty_session(&root);
    let (error, text) = result(&app, "open", r#"{"path":"two.tal"}"#);
    assert!(!error, "{text}");
    let index: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(index["opened"], "two.tal");
    assert_eq!(index["url"], PAGE);
    let checks: Vec<&str> = index["checks"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|check| check["name"].as_str())
        .collect();
    assert_eq!(checks, ["early", "late", "bounded"]);
    let (error, text) = result(&app, "open", r#"{"path":"broken.tal"}"#);
    assert!(error, "{text}");
    assert!(text.contains("\"diagnostics\":[{"), "{text}");
    let (error, text) = result(&app, "model", "{}");
    assert!(!error, "{text}");
    assert!(
        text.contains("\"early\""),
        "the session keeps two.tal: {text}"
    );
    let _ = std::fs::remove_dir_all(folder);
}

#[test]
fn open_refuses_paths_outside_the_root_and_quotes_nothing_of_the_file() {
    let folder = folder("refuse");
    let root = folder.join("root");
    std::fs::write(folder.join("outside.tal"), format!("# {SECRET}\n{OTHER}")).unwrap();
    std::fs::write(root.join("notes.txt"), format!("{SECRET}\n")).unwrap();
    std::fs::create_dir_all(root.join("folder.tal")).unwrap();
    std::os::unix::fs::symlink(folder.join("outside.tal"), root.join("link.tal")).unwrap();
    let big = std::fs::File::create(root.join("big.tal")).unwrap();
    big.set_len(open::MAX_BYTES + 1).unwrap();
    let app = empty_session(&root);
    let outside = folder.join("outside.tal").display().to_string();
    for (path, rule) in [
        ("../outside.tal", "outside the root"),
        (outside.as_str(), "outside the root"),
        ("link.tal", "outside the root"),
        ("notes.txt", "not a .tal file"),
        ("folder.tal", "not a regular file"),
        ("missing.tal", "there is no file"),
        ("big.tal", "at most 4194304 bytes"),
        ("", "must name a .tal file"),
    ] {
        let arguments = json!({ "path": path }).to_string();
        let (error, text) = result(&app, "open", &arguments);
        assert!(error, "{path}: {text}");
        assert!(text.contains(rule), "{path}: {text}");
        assert!(!text.contains(SECRET), "{path}: {text}");
    }
    let (error, text) = result(&app, "open", r#"{"file":"two.tal"}"#);
    assert!(error && text.contains("no argument \"file\""), "{text}");
    assert!(
        result(&app, "model", "{}")
            .1
            .starts_with("No model is open")
    );
    let _ = std::fs::remove_dir_all(folder);
}

fn answering_page(app: &Session, commands: usize) -> std::thread::JoinHandle<Vec<Value>> {
    let open = app.app.views.open_page();
    let id = open.id;
    std::mem::forget(open);
    let shared = std::sync::Arc::clone(&app.app);
    std::thread::spawn(move || {
        let mut seen = Vec::new();
        while seen.len() < commands {
            for command in shared.views.take_commands(id) {
                let command: Value = serde_json::from_str(&command).unwrap();
                let step = command["index"].as_u64().unwrap_or(3);
                let report = json!({ "page": id, "shown": [], "path": { "kind": "trace", "check": "late", "step": step } });
                shared.views.report(&report.to_string()).unwrap();
                seen.push(command);
            }
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
        seen
    })
}

#[test]
fn select_trace_and_focus_step_check_the_job_and_the_step_before_the_page_gets_them() {
    let folder = folder("select");
    let root = folder.join("root");
    std::fs::write(root.join("two.tal"), TWO_FAILURES).unwrap();
    std::fs::write(root.join("other.tal"), OTHER).unwrap();
    let app = empty_session(&root);
    assert!(!result(&app, "open", r#"{"path":"two.tal"}"#).0);
    let (error, text) = result(&app, "select_trace", r#"{"job":"late"}"#);
    assert!(error && text.starts_with("Run check first"), "{text}");
    let (error, text) = result(&app, "focus_step", r#"{"step":1}"#);
    assert!(
        error && text.starts_with("Call select_trace first"),
        "{text}"
    );
    assert!(!result(&app, "check", "{}").0);
    let (error, text) = result(&app, "select_trace", r#"{"job":"nope"}"#);
    assert!(
        error && text.contains("no check \"nope\". Its checks are early, late, bounded"),
        "{text}"
    );
    let (error, text) = result(&app, "select_trace", r#"{"job":"bounded"}"#);
    assert!(
        error && text.contains("has no counterexample trace: its result is Holds"),
        "{text}"
    );
    let (error, text) = result(&app, "select_trace", r#"{"job":"late","scenario":"other"}"#);
    assert!(error && text.contains("in scenario \"other\""), "{text}");
    let (error, text) = result(&app, "select_trace", r#"{"job":"late"}"#);
    assert!(error && text.starts_with("No page is open"), "{text}");
    let page = answering_page(&app, 2);
    let (error, text) = result(&app, "select_trace", r#"{"job":"late"}"#);
    assert!(!error, "{text}");
    let (error, text) = result(&app, "focus_step", r#"{"step":5}"#);
    assert!(
        error && text.contains("from 0 (the initial state) through 4"),
        "{text}"
    );
    let (error, text) = result(&app, "focus_step", r#"{"step":2}"#);
    assert!(!error, "{text}");
    let sent = page.join().unwrap();
    assert_eq!(sent[0]["action"], "select");
    assert_eq!(
        sent[0]["report"]["jobs"][sent[0]["job"].as_u64().unwrap() as usize]["property"],
        "late"
    );
    assert_eq!(sent[1], json!({ "action": "step", "index": 2 }));
    assert!(!result(&app, "open", r#"{"path":"other.tal"}"#).0);
    let (error, text) = result(&app, "select_trace", r#"{"job":"late"}"#);
    assert!(
        error && text.starts_with("Run check first"),
        "a new model needs a new check: {text}"
    );
    let (error, text) = result(&app, "focus_step", r#"{"step":0}"#);
    assert!(
        error && text.starts_with("Call select_trace first"),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(folder);
}

#[test]
fn the_new_tools_follow_the_old_ones_in_the_list() {
    let app = session();
    let listed = reply(&app, r#"{"jsonrpc":"2.0","id":4,"method":"tools/list"}"#);
    let names: Vec<&str> = listed["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|tool| tool["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        names,
        [
            "model",
            "check",
            "page",
            "views",
            "show_view",
            "arrange_views",
            "focus_view",
            "tidy_views",
            "hide_view",
            "control_view",
            "open",
            "select_trace",
            "focus_step"
        ]
    );
}

#[test]
fn a_path_outside_the_root_gets_one_answer_whether_it_exists_or_not() {
    let folder = folder("oracle");
    let root = folder.join("root");
    std::fs::write(folder.join("there.tal"), OTHER).unwrap();
    std::os::unix::fs::symlink(&folder, root.join("up")).unwrap();
    let app = empty_session(&root);
    let answer = |path: &str| {
        let (error, text) = result(&app, "open", &json!({ "path": path }).to_string());
        assert!(error, "{path}: {text}");
        text.replace(&format!("{path:?}"), "PATH")
    };
    let outside = answer("../there.tal");
    assert!(outside.contains("is outside the root"), "{outside}");
    for path in [
        "../not-there.tal",
        "../no-folder/not-there.tal",
        "up/there.tal",
        "up/not-there.tal",
        "missing/../../not-there.tal",
        "up/root/../../there.tal",
        "up/root/../not-there.tal",
    ] {
        assert_eq!(answer(path), outside, "{path}");
    }
    assert!(answer("not-there.tal").starts_with("there is no file at PATH"));
    let _ = std::fs::remove_dir_all(folder);
}
