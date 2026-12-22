use super::super::grid_route::grid_json;
use super::*;
use serde_json::{Value, json};

pub(in crate::serve) fn record(cache: &RevisionCache) -> String {
    let snapshot = cache.snapshot();
    let sources = source_record::record(snapshot.files(), true);
    format!(r#""sources":{}"#, serde_json::to_string(&sources).unwrap())
}

pub(in crate::serve) fn stamp_folder(dir: &Path, cache: &RevisionCache, run: &str) {
    let meta = dir.join(crate::graph_file::META_FILE);
    let snapshot = cache.snapshot();
    let text = fs::read_to_string(&meta).unwrap();
    let text = source_record::with_field(text, "run", run);
    let sources = source_record::record(snapshot.files(), true);
    fs::write(&meta, source_record::with_sources(text, &sources)).unwrap();
}

fn model(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("talia-kept-{}-{test}", std::process::id()));
    fs::create_dir_all(&folder).unwrap();
    for (name, text) in files {
        fs::write(folder.join(name), text).unwrap();
    }
    folder
}

const MAIN: &str = "use lib\nstate x: Int\ninit { x = lib.value }\nstep { next {} }\n\
    invariant safe { x == x }\nspec main {}\n";

fn counter(limit: u32) -> String {
    format!(
        "state count: 0..{limit}\ninit {{ count = 0 }}\naction tick {{\n  require count < {limit}\n  \
         next {{ count' = count + 1 }}\n}}\nstep {{ choose {{ tick }} }}\n\
         invariant safe {{ count <= {limit} }}\nspec main {{ allow Deadlock }}\n"
    )
}

fn opened(entry: &Path, file: &Path) -> (u16, String) {
    let cache = RevisionCache::new(vec![entry.to_path_buf()]);
    let kept = KeptResults::default();
    kept.set_file(Some(file.to_path_buf()), cache.snapshot().revision);
    check_json_within(
        &cache,
        &kept,
        r#"{"kept":true}"#,
        Engine::Native,
        CHECK_TIMEOUT,
    )
}

#[test]
fn a_result_of_another_version_of_the_model_is_refused() {
    let folder = model(
        "edited",
        &[("main.tal", MAIN), ("lib.tal", "pub const value = 0\n")],
    );
    let entry = folder.join("main.tal");
    let file = folder.join("r.json");
    let cache = RevisionCache::new(vec![entry.clone()]);
    for text in [true, false] {
        fs::write(folder.join("lib.tal"), "pub const value = 0\n").unwrap();
        let snapshot = cache.snapshot();
        let sources = source_record::record(snapshot.files(), text);
        let report = json!({"format": "talia-check-v1", "jobs": [{"property": "safe",
            "actual": "Holds"}], "sources": sources});
        fs::write(&file, report.to_string()).unwrap();
        let (status, body) = opened(&entry, &file);
        assert_eq!(status, 200, "{body}");
        assert!(
            !body.contains("\"sources\""),
            "the page gets no record: {body}"
        );
        fs::write(folder.join("lib.tal"), "pub const value = 10\n").unwrap();
        let (status, body) = opened(&entry, &file);
        assert_eq!(status, 422, "{body}");
        assert!(!body.contains("Holds"), "{body}");
        assert!(
            body.contains("another version of the model")
                && body.contains("lib.tal is not the text that the check read"),
            "{body}"
        );
    }
    fs::write(&file, r#"{"format":"talia-check-v1","jobs":[]}"#).unwrap();
    let (status, body) = opened(&entry, &file);
    assert_eq!(status, 422);
    assert!(body.contains("no record of the model's source"), "{body}");
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn the_graph_of_one_selected_scenario_stays_in_a_result_file() {
    let folder = model("selected", &[]);
    let file = folder.join("r.json");
    fs::write(
        &file,
        r#"{"format":"talia-check-v1","graph":{},"graph_dir":"g","graph_run":"r","jobs":[
            {"property":"p","scenario":"a","actual":"Holds"},
            {"property":"p","scenario":"b","actual":"NotChecked","reason":"not selected"}]}"#,
    )
    .unwrap();
    let fields = read_report(&file).unwrap();
    assert!(fields.contains_key("graph") && fields.contains_key("graph_dir"));
    assert!(fields.contains_key("graph_run"));
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn a_grid_request_of_an_older_run_is_refused() {
    let folder = model("runs", &[("main.tal", &counter(3))]);
    let cache = RevisionCache::new(vec![folder.join("main.tal")]);
    let kept = KeptResults::default();
    let run = |cache: &RevisionCache| {
        let body = r#"{"graph":true,"graph_on_server":true}"#;
        let (status, text) = check_json_within(cache, &kept, body, Engine::Native, CHECK_TIMEOUT);
        assert_eq!(status, 200, "{text}");
        let report: Value = serde_json::from_str(&text).unwrap();
        assert_eq!(report["graph_kept"], true, "{text}");
        report["run"].as_u64().unwrap()
    };
    let first = run(&cache);
    let grid = |body: Value| {
        let (status, text) = grid_json(&cache, &kept, &body.to_string());
        (status, serde_json::from_str::<Value>(&text).unwrap())
    };
    assert_eq!(grid(json!({"run": first})).1["states"], 4);
    fs::write(folder.join("main.tal"), counter(10)).unwrap();
    let second = run(&cache);
    assert_ne!(first, second);
    let (status, answer) = grid(json!({"run": first}));
    assert_eq!(status, 409, "{answer}");
    assert!(
        answer.to_string().contains("no longer holds run"),
        "{answer}"
    );
    assert_eq!(grid(json!({"run": second})).1["states"], 11);
    fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn a_tool_error_is_not_kept() {
    let cache = RevisionCache::new(vec![PathBuf::from(
        "examples/public/drafts/simple-execution.tal",
    )]);
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let mut report = explore::check_with_options(
        &compilation.source,
        checked,
        &compilation.artifacts.jobs,
        &explore::Options::default(),
        true,
    );
    let kept = KeptResults::default();
    let selection = plan::SelectionRequest::default();
    assert!(
        kept.keep(snapshot.revision, &selection, Default::default(), &report)
            .is_some()
    );
    for actual in [trace::Actual::ToolError, trace::Actual::Timeout] {
        report.jobs[0].actual = actual;
        let kept = KeptResults::default();
        assert_eq!(
            kept.keep(snapshot.revision, &selection, Default::default(), &report),
            None
        );
        assert!(
            kept.find(snapshot.revision, &selection, Default::default())
                .is_none()
        );
    }
}

#[test]
fn a_full_check_of_the_server_keeps_to_its_memory_limit() {
    let options = super::super::checking::native_options(CHECK_TIMEOUT, Some(512), true);
    assert_eq!(options.memory_limit_mb, Some(512));
    assert_eq!(options.timeout, Some(CHECK_TIMEOUT));
    assert!(options.graph);
    assert_eq!(
        super::super::checking::native_options(CHECK_TIMEOUT, None, false).memory_limit_mb,
        None
    );
}

const WIDE: &str = include_str!("../../tests/fixtures/observe/stop_wide.tal");

#[test]
fn a_full_check_of_the_server_stops_at_its_memory_limit_and_the_next_check_runs() {
    if !crate::test_tools::own_process::proceed(
        module_path!(),
        "a_full_check_of_the_server_stops_at_its_memory_limit_and_the_next_check_runs",
    ) {
        return;
    }
    let folder = model("memory-stop", &[("wide.tal", WIDE)]);
    let cache = RevisionCache::new(vec![folder.join("wide.tal")]);
    let limits = (CHECK_TIMEOUT, Some(64));
    let (status, body) = check_json_limited(
        &cache,
        &KeptResults::default(),
        "{}",
        Engine::Native,
        limits,
        Asker::Page,
    );
    assert_eq!(status, 200, "{body}");
    assert!(body.contains(r#""reason":"memory limit""#), "{body}");
    assert!(body.contains("is over the limit of 64 MB"), "{body}");
    let folder = model("memory-next", &[("count.tal", &counter(3))]);
    let cache = RevisionCache::new(vec![folder.join("count.tal")]);
    let (status, body) = check_json_limited(
        &cache,
        &KeptResults::default(),
        "{}",
        Engine::Native,
        limits,
        Asker::Page,
    );
    assert_eq!(status, 200, "{body}");
    assert!(body.contains(r#""actual":"Holds""#), "{body}");
    assert!(!body.contains("memory limit"), "{body}");
}
