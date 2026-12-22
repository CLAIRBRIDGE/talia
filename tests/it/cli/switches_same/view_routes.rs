use super::*;

const UNSAFE: &str = "tests/fixtures/view_routes/unsafe.tal";
const UNKNOWN: &str = "tests/fixtures/contracts/view_division_holds.tal";

const ROUTES: &[&[&str]] = &[
    &["--disable-opt", "seen-disk"],
    &["--disable-opt", "ram-levels"],
    &["--disable-opt", "edge-ids-at-once"],
    &["--disable-opt", "deterministic-at-once"],
    &["--disable-opt", "level-disk"],
    &["--disable-opt", "batch-publication"],
    &["--disable-opt", "ordered-frontier-disk"],
    &["--disable-opt", "liveness-search"],
    &["--deterministic"],
    &["--tlc-parity"],
    &["--workers", "4"],
    &["--disable-opt", "seen-disk", "--workers", "4"],
    &["--disable-opt", "seen-disk", "--deterministic"],
    &["--disable-opt", "seen-disk", "--tlc-parity"],
    &["--disable-opt", "seen-disk", "--max-states", "2"],
    &["--disable-opt", "seen-disk", "--max-states", "100"],
    &["--disable-opt", "seen-disk", "--exact"],
    &["--disable-opt", "seen-disk", "--fingerprint"],
    &["--disable-opt", "seen-disk", "--stop-at-first"],
    &["--disable-opt", "ram-levels", "--deterministic"],
    &["--disable-opt", "level-disk", "--deterministic"],
];

fn answers(model: &str, extra: &[&str]) -> (Option<i32>, Vec<(String, String, String)>) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            model,
            "--engine",
            "native",
            "--json",
            "--memory-limit",
            "2048",
        ])
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model} {extra:?}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let jobs = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let view = match &job["view"] {
                Value::Object(map) => map["state"].to_string(),
                other => other.to_string(),
            };
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                view,
            )
        })
        .collect();
    (output.status.code(), jobs)
}

#[test]
fn a_view_that_is_unsafe_gives_the_answer_of_the_default_run_on_every_route() {
    let default = answers(UNSAFE, &[]);
    assert!(
        default
            .1
            .iter()
            .any(|(_, actual, view)| actual == "ToolError" && view.contains("proved_unsafe")),
        "the default run does not prove the view unsafe: {default:?}"
    );
    for route in ROUTES {
        assert_eq!(answers(UNSAFE, route), default, "{route:?}");
    }
}

#[test]
fn a_view_that_is_not_proved_safe_gives_the_answer_of_the_default_run_on_every_route() {
    let default = answers(UNKNOWN, &[]);
    for route in ROUTES {
        assert_eq!(answers(UNKNOWN, route), default, "{route:?}");
    }
}
