use serde_json::Value;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

const ASSERT_BEFORE_REQUIRE: &str = "  assert ok { n < 1 }\n  require n < 1\n  next { n' = n + 1 }";

struct Model {
    name: &'static str,
    body: String,
    deadlock: bool,
    verdicts: &'static [(&'static str, &'static str)],
}

fn models() -> Vec<Model> {
    let plain = |action: &str, tail: &str| {
        format!("state n: 0..3\n\ninit {{ n = 0 }}\n\n{action}\n\nstep {{ go }}\n\n{tail}")
    };
    vec![
        Model {
            name: "assert_before_a_failing_require",
            body: plain(
                &format!("action go {{\n{ASSERT_BEFORE_REQUIRE}\n}}"),
                "spec main {}\n",
            ),
            deadlock: true,
            verdicts: &[("<structural>", "Deadlock"), ("ok", "Counterexample")],
        },
        Model {
            name: "assert_after_the_require",
            body: plain(
                "action go {\n  require n < 1\n  assert ok { n < 1 }\n  next { n' = n + 1 }\n}",
                "spec main {}\n",
            ),
            deadlock: true,
            verdicts: &[("<structural>", "Deadlock"), ("ok", "Deadlock")],
        },
        Model {
            name: "another_action_has_a_real_step",
            body: format!(
                "state n: 0..3\n\ninit {{ n = 0 }}\n\naction go {{\n{ASSERT_BEFORE_REQUIRE}\n}}\n\naction back {{\n  require n == 1\n  next {{ n' = 0 }}\n}}\n\nstep {{\n  choose {{\n    go\n    back\n  }}\n}}\n\nspec main {{}}\n"
            ),
            deadlock: false,
            verdicts: &[("<structural>", "Holds"), ("ok", "Counterexample")],
        },
        Model {
            name: "the_assert_fails_where_a_real_step_exists",
            body: plain(
                "action go {\n  assert ok { n < 1 }\n  next { n' = if n < 3 { n + 1 } else { 0 } }\n}",
                "spec main {}\n",
            ),
            deadlock: false,
            verdicts: &[("<structural>", "Holds"), ("ok", "Counterexample")],
        },
        Model {
            name: "assert_and_require_in_a_called_action",
            body: format!(
                "state n: 0..3\n\ninit {{ n = 0 }}\n\naction inc {{\n{ASSERT_BEFORE_REQUIRE}\n}}\n\naction go {{\n  inc\n}}\n\nstep {{ go }}\n\nspec main {{}}\n"
            ),
            deadlock: true,
            verdicts: &[("<structural>", "Deadlock"), ("ok", "Counterexample")],
        },
        Model {
            name: "the_spec_allows_the_deadlock",
            body: plain(
                &format!("action go {{\n{ASSERT_BEFORE_REQUIRE}\n}}"),
                "spec main {\n  allow Deadlock\n}\n",
            ),
            deadlock: false,
            verdicts: &[("<structural>", "Holds"), ("ok", "Counterexample")],
        },
        Model {
            name: "a_temporal_property_that_the_deadlock_blocks",
            body: plain(
                &format!("action go {{\n{ASSERT_BEFORE_REQUIRE}\n}}"),
                "temporal ev { eventually { n == 1 } }\n\nspec main {\n  fair go\n}\n",
            ),
            deadlock: true,
            verdicts: &[
                ("<structural>", "Deadlock"),
                ("ev", "Deadlock"),
                ("ok", "Counterexample"),
            ],
        },
        Model {
            name: "a_symmetric_spec",
            body: format!(
                "type P {{\n  P1\n  P2\n}}\n\nparam procs: Set(P)\n\nstate n: 0..3\nstate mark[procs]: Int\n\ninit {{\n  n = 0\n  mark |-> 0\n}}\n\naction go {{\n{ASSERT_BEFORE_REQUIRE}\n}}\n\nstep {{ go }}\n\nspec main {{\n  symmetric procs\n}}\n\nscenario s2 {{\n  procs = set.of(P1, P2)\n}}\n"
            ),
            deadlock: true,
            verdicts: &[("<structural>", "Deadlock"), ("ok", "Counterexample")],
        },
        Model {
            name: "the_same_model_without_the_assert",
            body: plain(
                "action go {\n  require n < 1\n  next { n' = n + 1 }\n}",
                "spec main {}\n",
            ),
            deadlock: true,
            verdicts: &[("<structural>", "Deadlock")],
        },
    ]
}

fn write(name: &str, body: &str) -> PathBuf {
    let folder = crate::support::test_folder("deadlock-marker");
    std::fs::create_dir_all(&folder).unwrap();
    let path = folder.join(format!("{name}.tal"));
    std::fs::write(&path, body).unwrap();
    path
}

fn check(path: &PathBuf, arguments: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(path)
        .arg("--json")
        .args(arguments)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{arguments:?}: {error}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn verdicts(report: &Value, what: &str) -> BTreeMap<String, String> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let actual = job["actual"].as_str().unwrap().to_string();
            if actual == "Counterexample" || actual == "Deadlock" {
                assert_eq!(job["replay"]["checked"], true, "{what}: {job}");
            }
            (job["property"].as_str().unwrap().to_string(), actual)
        })
        .collect()
}

fn expected(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(property, actual)| (property.to_string(), actual.to_string()))
        .collect()
}

#[test]
fn a_state_whose_only_entries_are_failed_asserts_is_a_deadlock_in_every_native_mode() {
    let modes: [&[&str]; 7] = [
        &[],
        &["--deterministic"],
        &["--exact"],
        &["--fingerprint"],
        &["--workers", "1"],
        &["--workers", "8"],
        &["--disable-opt", "seen-disk"],
    ];
    for model in models() {
        let path = write(model.name, &model.body);
        for mode in modes {
            let what = format!("{} {mode:?}", model.name);
            let report = check(&path, mode);
            assert_eq!(verdicts(&report, &what), expected(model.verdicts), "{what}");
        }
        let stop_modes: [&[&str]; 3] = [
            &["--stop-at-first", "--deterministic"],
            &[
                "--stop-at-first",
                "--deterministic",
                "--disable-opt",
                "seen-disk",
            ],
            &[
                "--stop-at-first",
                "--graph",
                "--workers",
                "1",
                "--disable-opt",
                "seen-disk",
            ],
        ];
        for stop_mode in stop_modes {
            let stopped = check(&path, stop_mode);
            let found = verdicts(&stopped, model.name);
            assert_eq!(
                found["<structural>"] == "Deadlock",
                model.deadlock,
                "{} {stop_mode:?}",
                model.name
            );
            if model.deadlock
                && let Some(ok) = found.get("ok")
            {
                assert_eq!(ok, "NotChecked", "{} {stop_mode:?}", model.name);
            }
        }
        if model.deadlock
            && expected(model.verdicts).get("ok").map(String::as_str) == Some("Counterexample")
        {
            let full = check(&path, &["--deterministic"]);
            let steps = |job: &str| {
                full["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|found| found["property"] == job)
                    .unwrap()["trace"]["steps"]
                    .as_array()
                    .unwrap()
                    .len()
            };
            assert_eq!(steps("<structural>") + 1, steps("ok"), "{}", model.name);
        }
    }
}

#[test]
fn the_ordered_route_finds_the_deadlock_that_a_failed_assert_hides() {
    let model = models()
        .into_iter()
        .find(|model| model.name == "a_temporal_property_that_the_deadlock_blocks")
        .unwrap();
    let path = write(model.name, &model.body);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(&path)
        .args(["--json", "--disable-opt", "seen-disk", "--engine-log"])
        .arg(path.with_extension("jsonl"))
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let log = std::fs::read_to_string(path.with_extension("jsonl")).unwrap();
    assert!(log.contains(r#""route":"ordered""#), "{log}");
    assert_eq!(verdicts(&report, model.name), expected(model.verdicts));

    let stop_log_path = path.with_extension("stop.jsonl");
    let stopped_output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(&path)
        .args([
            "--json",
            "--deterministic",
            "--stop-at-first",
            "--disable-opt",
            "seen-disk",
            "--engine-log",
        ])
        .arg(&stop_log_path)
        .output()
        .unwrap();
    let stopped_report: Value = serde_json::from_slice(&stopped_output.stdout).unwrap();
    let stop_log = std::fs::read_to_string(&stop_log_path).unwrap();
    assert!(stop_log.contains(r#""route":"ordered""#), "{stop_log}");
    assert_eq!(
        verdicts(&stopped_report, model.name),
        expected(&[
            ("<structural>", "Deadlock"),
            ("ev", "NotChecked"),
            ("ok", "NotChecked"),
        ])
    );
}

#[test]
fn simulation_reports_the_failed_assert_and_no_deadlock() {
    for model in models() {
        let path = write(model.name, &model.body);
        let report = check(&path, &["--simulate", "20", "--depth", "4", "--seed", "1"]);
        let found = verdicts(&report, model.name);
        assert_eq!(
            found["<structural>"], "NotViolatedInSimulation",
            "{}",
            model.name
        );
        if let Some(ok) = found.get("ok") {
            let full = expected(model.verdicts)["ok"].clone();
            let simulated = if full == "Counterexample" {
                "Counterexample"
            } else {
                "NotViolatedInSimulation"
            };
            assert_eq!(ok, simulated, "{}", model.name);
        }
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn the_deadlock_that_tlc_finds_behind_a_failed_assert_replays() {
        if crate::support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "the_deadlock_that_tlc_finds_behind_a_failed_assert_replays",
        ) {
            return;
        }
        let path = write("tlc", &models()[0].body);
        let report = check(&path, &["--engine", "tlc"]);
        assert_eq!(
            verdicts(&report, "tlc"),
            expected(&[("<structural>", "Deadlock"), ("ok", "Counterexample")])
        );
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn the_native_engine_confirms_the_deadlock_that_apalache_finds_behind_a_failed_assert() {
        if crate::support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "the_native_engine_confirms_the_deadlock_that_apalache_finds_behind_a_failed_assert",
        ) {
            return;
        }
        let path = write("apalache", &models()[0].body);
        let report = check(&path, &["--engine", "apalache", "--length", "4"]);
        let found = verdicts(&report, "apalache");
        assert_eq!(found["<structural>"], "Deadlock", "{report}");
        assert_eq!(found["ok"], "Counterexample", "{report}");
    }
}

#[test]
fn the_view_probe_sees_the_deadlock_that_a_failed_assert_leaves() {
    let path = write(
        "view_probe",
        "state n: 0..3\n\ninit { n = 0 }\n\naction go {\n  assert ok { n < 1 }\n  require n < 1\n  next { n' = 1 }\n}\n\naction jump {\n  require n == 0\n  next { n' = 2 }\n}\n\naction stay {\n  require n == 2\n  next { n' = 2 }\n}\n\nstep {\n  choose {\n    go\n    jump\n    stay\n  }\n}\n\nderived moved = n > 0\n\nspec main {\n  view moved\n}\n",
    );
    let report = check(&path, &["--unverified-view"]);
    let structural = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "<structural>")
        .unwrap();
    let view = &structural["view"];
    assert_eq!(view["state"], "proved_unsafe", "{structural}");
    assert_eq!(view["witness"]["observation"], "deadlock", "{structural}");
    assert_eq!(view["witness"]["kept"], "n = 1", "{structural}");
    assert_eq!(view["witness"]["kept_value"], "true", "{structural}");
    assert_eq!(view["witness"]["dropped"], "n = 2", "{structural}");
    assert_eq!(view["witness"]["dropped_value"], "false", "{structural}");
}
