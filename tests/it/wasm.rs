use serde_json::Value;

fn sources(name: &str, text: &str) -> String {
    serde_json::to_string(&serde_json::json!([{ "name": name, "text": text }])).unwrap()
}

#[test]
fn paxos_source_matches_the_cli_view_json_golden() {
    let output = talia::wasm::view_json(
        &sources(
            "tests/fixtures/paxos-view.tal",
            include_str!("../fixtures/paxos-view.tal"),
        ),
        None,
    );
    let actual: Value = serde_json::from_str(&output).unwrap();
    let expected: Value =
        serde_json::from_str(include_str!("../fixtures/view-json/paxos.json")).unwrap();

    assert_eq!(actual, expected);
}

#[test]
fn type_error_returns_check_diagnostic_with_span() {
    let output = talia::wasm::view_json(
        &sources(
            "type-error.tal",
            "state count: Int\ninit { count = True }\nstep { next {} }\n",
        ),
        None,
    );
    let report: Value = serde_json::from_str(&output).unwrap();
    assert_eq!(report["format"], "talia-check-v1");
    assert_eq!(report["jobs"], serde_json::json!([]));
    assert_eq!(report["warnings"], serde_json::json!([]));
    assert_eq!(report["diagnostics"].as_array().unwrap().len(), 1);
    assert_eq!(report["diagnostics"][0]["stage"], "check");
    assert!(report["diagnostics"][0]["message"].is_string());
    assert_eq!(report["diagnostics"][0]["source"]["file"], "type-error.tal");
    assert!(report["diagnostics"][0]["source"]["line"].is_number());
    assert!(report["diagnostics"][0]["source"]["column"].is_number());
    assert!(report["diagnostics"][0]["source"]["start"].is_number());
    assert!(report["diagnostics"][0]["source"]["end"].is_number());
}

#[test]
fn parse_error_returns_readable_diagnostic_with_span() {
    let output = talia::wasm::view_json(
        &sources("parse-error.tal", "state count: Int\ninit { ! }\n"),
        None,
    );
    let report: Value = serde_json::from_str(&output).unwrap();
    let diagnostic = &report["diagnostics"][0];
    assert_eq!(diagnostic["stage"], "parse");
    assert_eq!(
        diagnostic["message"],
        "unexpected `!`, expected an expression or `choose`"
    );
    assert_eq!(diagnostic["source"]["file"], "parse-error.tal");
    assert_eq!(diagnostic["source"]["line"], 2);
    assert_eq!(diagnostic["source"]["column"], 8);
}

#[test]
fn project_file_map_loads_only_entry_transitive_imports() {
    let files = serde_json::json!({
        "spec.tal": "use state *\nuse action *\ninvariant safe { count >= 0 }\nspec main {}\n",
        "state.tal": "state count: Int\ninit { count = 0 }\n",
        "action.tal": "use state *\naction increment { next { count' = count + 1 } }\nstep { choose { increment } }\n",
        "ignored.tal": "this is not valid Talia"
    });
    let output = talia::wasm::view_project_json(&files.to_string(), "spec.tal", None);
    let view: Value = serde_json::from_str(&output).unwrap();
    assert_eq!(view["format"], "talia-view-v1", "{output}");
    let files = view["files"].as_array().unwrap();
    assert_eq!(files.len(), 3);
    assert!(!files.iter().any(|file| file == "ignored.tal"));
}

#[test]
fn project_file_map_accepts_already_resolved_dependency_files() {
    let files = serde_json::json!({
        "talia.toml": "[project]\nname = \"site\"\nminimum-talia-version = \"0.1.0\"\n\n[dependencies]\nzseq = { git = \"https://invalid.example/zseq.git\", version = \"v1.0.0\" }\n",
        "spec.tal": "use zseq/rotate\nstate value: Int\ninit { value = rotate.answer }\nstep { next {} }\ninvariant safe { value == 1 }\nspec main {}\n",
        "@deps/zseq/talia.toml": "[project]\nname = \"zseq\"\nminimum-talia-version = \"0.1.0\"\n",
        "@deps/zseq/helper.tal": "const internal = 1\n",
        "@deps/zseq/rotate.tal": "use helper\npub const answer = helper.internal\n"
    });
    let output = talia::wasm::view_project_json(&files.to_string(), "spec.tal", None);
    let view: Value = serde_json::from_str(&output).unwrap();
    assert_eq!(view["format"], "talia-view-v1", "{output}");
    assert_eq!(view["files"].as_array().unwrap().len(), 3);
}

#[test]
fn the_playground_check_keeps_full_states() {
    let output = talia::wasm::check_json(
        &sources(
            "bool_reflexive.tal",
            include_str!("../fixtures/contracts/bool_reflexive.tal"),
        ),
        None,
        1_000,
        60_000,
        0,
        0,
        0,
    );
    let report: Value = serde_json::from_str(&output).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    let job = jobs.iter().find(|job| job["property"] == "reflexive");
    let job = job.expect("the job of the invariant");
    assert_eq!(job["actual"], "Holds", "{output}");
    assert_eq!(job["states"], 2, "{output}");
    let warnings = report["warnings"].as_array().unwrap();
    assert!(
        warnings
            .iter()
            .all(|warning| warning["kind"] != "fingerprint_collision"),
        "{output}"
    );
}
