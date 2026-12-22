use super::*;
use std::os::unix::{fs::PermissionsExt, process::CommandExt};
use std::process::{Child, Stdio};
use std::time::{Duration, Instant};

mod structural_tests;

struct Run {
    folder: PathBuf,
    command: Command,
    child: Option<Child>,
}

impl Run {
    fn new(mode: &str) -> Self {
        let folder = new_folder(&format!("judge-process-{mode}"));
        std::fs::create_dir_all(folder.join("tmp")).unwrap();
        let cfg = folder.join("model.cfg");
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nINVARIANT First Second\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        let tla = fixture("JudgeIsolation.tla");
        let import = talia::tla_input::import_with(&tla, Some(&cfg), true).unwrap();
        let jobs: Vec<_> = import
            .properties
            .iter()
            .map(|(name, part)| {
                let actual = if name == "First" {
                    "Holds"
                } else {
                    "Counterexample"
                };
                serde_json::json!({"property": part, "actual": actual, "states": 2})
            })
            .chain(std::iter::once(serde_json::json!({
                "property": "<structural>", "actual": "Holds", "states": 2
            })))
            .collect();
        let mut clean = serde_json::json!({"jobs": jobs});
        let mut native = clean.clone();
        match mode {
            "native-timeout" => {
                native["jobs"][0]["actual"] = "Timeout".into();
                native["jobs"][0]["error"] = "native exploration timed out".into();
            }
            "native-fault" => {
                native = serde_json::json!({"error": "internal error: shared run"});
            }
            "missing-job" => {
                native["jobs"].as_array_mut().unwrap().remove(0);
            }
            "nested-place" => {
                native["jobs"][0]["actual"] = "ToolError".into();
                native["jobs"][0]["error"] =
                    "Talia JudgeIsolation.tal:8:1: reached unreachable: Model_b.tla:4:13: stop"
                        .into();
                clean = native.clone();
            }
            "selected-states-types" => {
                let structural = native["jobs"].as_array_mut().unwrap().last_mut().unwrap();
                structural["actual"] = "ToolError".into();
                structural["error"] =
                    "Talia JudgeIsolation.tal:8:1: reached unreachable: no arm".into();
                clean["jobs"].as_array_mut().unwrap().last_mut().unwrap()["actual"] =
                    "Counterexample".into();
            }
            "selected-types" => {
                native["jobs"][0]["actual"] = "ToolError".into();
                native["jobs"][0]["error"] =
                    "Talia JudgeIsolation.tal:8:1: reached unreachable: no arm".into();
                clean["jobs"].as_array_mut().unwrap().last_mut().unwrap()["actual"] =
                    "Counterexample".into();
            }
            "types" | "no-property-types" => {
                native["jobs"].as_array_mut().unwrap().last_mut().unwrap()["actual"] =
                    "Counterexample".into();
            }
            _ => {}
        }
        std::fs::write(folder.join("native.json"), native.to_string()).unwrap();
        std::fs::write(folder.join("clean.json"), clean.to_string()).unwrap();
        let runner = folder.join("runner.sh");
        std::fs::write(
            &runner,
            r#"#!/bin/sh
set -eu
case "$1" in
  talia)
    printf 'native %s\n' "$*" >> "$CASE_DIR/calls"
    case "$*" in
      *--property*) cat "$CASE_DIR/clean.json" ;;
      *) cat "$CASE_DIR/native.json" ;;
    esac
    exit 0 ;;
  Java/TLC)
    printf 'tlc\n' >> "$CASE_DIR/calls"
    if [ -f "$CASE_DIR/first" ]; then
      if [ "$CASE_MODE" = block ]; then exec sleep 120; fi
      echo 'Error: Invariant Second is violated.'
      exit 12
    fi
    touch "$CASE_DIR/first"
    if [ "$CASE_MODE" = jvm-memory ]; then
      echo 'a prior stderr line' >&2
      echo 'Exception in thread "main" java.lang.OutOfMemoryError: Java heap space' >&2
      exit 1
    fi
    if [ "$CASE_MODE" = printed-memory ]; then
      echo '/\ text = "java.lang.OutOfMemoryError: Java heap space"'
      echo 'Error: Assert failed: java.lang.OutOfMemoryError: Java heap space'
      exit 75
    fi
    if [ "$CASE_MODE" = nested-place ]; then
      echo 'Error: Evaluating invariant First failed.'
      echo 'detail 1'; echo 'detail 2'; echo 'detail 3'
      echo 'detail 4'; echo 'detail 5'; echo 'detail 6'
      echo 'The error occurred when TLC was evaluating the nested'
      echo 'expressions at the following positions:'
      echo '0. Line 4, column 9 to line 4, column 25 in Model'
      echo '1. Line 4, column 13 to line 4, column 25 in Model_b'
      exit 75
    fi
    if [ "$CASE_MODE" = tlc-timeout ]; then exit 124; fi
    echo '2 states generated, 2 distinct states found, 0 states left on queue.'
    exit 0 ;;
  *) exit 99 ;;
esac
"#,
        )
        .unwrap();
        std::fs::set_permissions(&runner, std::fs::Permissions::from_mode(0o700)).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        command
            .args([
                "check",
                tla.to_str().unwrap(),
                "--cfg",
                cfg.to_str().unwrap(),
                "--engine",
                "parity",
                "--json",
                "--workers",
                "1",
                "--timeout",
                "120",
            ])
            .args(crate::support::tla_flag(&tla))
            .env("TALIA_TEST_JUDGE_RUNNER", runner)
            .env("TALIA_TLA_JUDGE_ROWS", folder.join("rows"))
            .env("CASE_DIR", &folder)
            .env("CASE_MODE", mode)
            .env("TMPDIR", folder.join("tmp"))
            .process_group(0);
        Self {
            folder,
            command,
            child: None,
        }
    }

    fn report(&mut self) -> serde_json::Value {
        let output = self.command.output().unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("warning: a test runner replaced the tools"),
            "{stderr}"
        );
        let report: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
                panic!(
                    "{error}: {}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                )
            });
        assert_eq!(report["judge"], "a test runner (not TLC)");
        assert_eq!(report["equal"], false);
        assert_eq!(report["judged"], false);
        report
    }

    fn calls(&self) -> String {
        std::fs::read_to_string(self.folder.join("calls")).unwrap_or_default()
    }

    fn rows(&self) -> Vec<serde_json::Value> {
        let bytes = std::fs::read(self.folder.join("rows")).unwrap_or_default();
        bytes
            .split_inclusive(|byte| *byte == b'\n')
            .filter(|line| line.last() == Some(&b'\n'))
            .map(|line| serde_json::from_slice(line).unwrap())
            .collect()
    }
}

impl Drop for Run {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            unsafe {
                libc::killpg(child.id() as libc::pid_t, libc::SIGKILL);
            }
            let _ = child.wait();
        }
        let _ = std::fs::remove_dir_all(&self.folder);
    }
}

#[test]
fn rows_survive_killing_a_judge_between_calls() {
    let mut run = Run::new("block");
    run.child = Some(
        run.command
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let deadline = Instant::now() + Duration::from_secs(60);
    while run.rows().is_empty() || run.calls().lines().filter(|line| *line == "tlc").count() < 2 {
        assert!(
            Instant::now() < deadline,
            "the judge did not reach its second call: {}",
            run.calls(),
        );
        assert!(
            run.child.as_mut().unwrap().try_wait().unwrap().is_none(),
            "the judge exited before blocking",
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    let child = run.child.as_mut().unwrap();
    unsafe {
        libc::killpg(child.id() as libc::pid_t, libc::SIGKILL);
    }
    assert!(!child.wait().unwrap().success());
    run.child = None;
    let rows = run.rows();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["job"], "First");
    assert_eq!(rows[0]["judged"], true);
    assert_eq!(rows[0]["equal"], true);
    assert!(rows[0]["tlc"]["verdict"] == "holds");
}

#[test]
fn a_tlc_timeout_does_not_poison_the_next_property() {
    let mut run = Run::new("tlc-timeout");
    let report = run.report();
    assert_eq!(report["rows"][0]["tlc"]["verdict"], "timeout", "{report}");
    assert_eq!(report["rows"][0]["judged"], false, "{report}");
    assert_eq!(report["rows"][1]["job"], "Second", "{report}");
    assert_eq!(report["rows"][1]["tlc"]["verdict"], "violated", "{report}");
    assert_eq!(report["rows"][1]["judged"], true, "{report}");
    assert_eq!(report["rows"][1]["equal"], true, "{report}");
    assert_eq!(run.calls().lines().filter(|line| *line == "tlc").count(), 2);
}

#[test]
fn a_shared_native_timeout_never_selects_properties() {
    let mut run = Run::new("native-timeout");
    let report = run.report();
    assert_eq!(
        report["rows"][0]["native"]["verdict"], "timeout",
        "{report}"
    );
    assert_eq!(
        report["rows"][1]["native"]["verdict"], "violated",
        "{report}"
    );
    assert_eq!(report["rows"][1]["equal"], true, "{report}");
    let calls = run.calls();
    assert_eq!(
        calls
            .lines()
            .filter(|line| line.starts_with("native "))
            .count(),
        1,
        "{calls}"
    );
    assert!(!calls.contains("--property"), "{calls}");
}

#[test]
fn shared_native_faults_survive_selected_runs() {
    for repeated in [false, true] {
        let mut run = Run::new("native-fault");
        if repeated {
            std::fs::copy(
                run.folder.join("native.json"),
                run.folder.join("clean.json"),
            )
            .unwrap();
        }
        let report = run.report();
        for row in report["rows"].as_array().unwrap() {
            assert_eq!(row["native"]["verdict"], "error", "{report}");
            assert_eq!(row["judged"], true, "{report}");
            assert_eq!(row["different"], true, "{report}");
        }
        for rows in [report["rows"].as_array().unwrap().clone(), run.rows()] {
            assert_eq!(rows.len(), 3, "{rows:?}");
            assert_eq!(
                rows.iter()
                    .filter(|row| row["job"] == "native fault")
                    .count(),
                1,
                "{rows:?}"
            );
        }
        assert!(run.calls().contains("--property"));
    }
}

#[test]
fn structural_failure_of_a_property_run_adds_a_types_row() {
    let mut run = Run::new("types");
    let report = run.report();
    let rows = report["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3, "{report}");
    let types = rows.iter().find(|row| row["job"] == "<types>").unwrap();
    assert_eq!(types["tlc"]["verdict"], "holds");
    assert_eq!(types["native"]["verdict"], "violated");
    assert_eq!(types["judged"], true);
    assert_eq!(types["different"], true);
    assert_eq!(
        types["why"],
        "the import's own type or range check fails on a reachable state"
    );
}

#[test]
fn missing_shared_jobs_cannot_be_repaired_by_isolation() {
    let mut run = Run::new("missing-job");
    let report = run.report();
    assert_eq!(report["rows"][0]["job"], "native fault", "{report}");
    assert_eq!(report["rows"][0]["different"], true, "{report}");
    assert!(run.calls().contains("--property"));
}

#[test]
fn spec_printed_memory_text_is_a_difference() {
    let mut run = Run::new("printed-memory");
    let report = run.report();
    let row = &report["rows"][0];
    assert_eq!(row["tlc"]["verdict"], "error", "{report}");
    assert_eq!(row["native"]["verdict"], "holds", "{report}");
    assert_eq!(row["different"], true, "{report}");
    assert!(row["why"].is_null(), "{report}");
}

#[test]
fn split_property_errors_win_in_both_orders() {
    for reversed in [false, true] {
        let mut run = Run::new(if reversed { "split-reversed" } else { "split" });
        let cfg = run.folder.join("model.cfg");
        std::fs::copy(fixture("JudgeIsolationSplit.cfg"), &cfg).unwrap();
        let import =
            talia::tla_input::import_with(&fixture("JudgeIsolation.tla"), Some(&cfg), true)
                .unwrap();
        let mut jobs = Vec::new();
        let mut index = 0;
        for (name, part) in &import.properties {
            let actual = if name == "Split" {
                index += 1;
                if (index == 1) != reversed {
                    "Counterexample"
                } else {
                    "ToolError"
                }
            } else {
                "Holds"
            };
            let mut job = serde_json::json!({"property": part, "actual": actual, "states": 2});
            if actual == "ToolError" {
                job["error"] = "Talia JudgeIsolation.tal:8:1: reached unreachable: split".into();
            }
            jobs.push(job);
        }
        assert_eq!(index, 2);
        jobs.push(serde_json::json!({"property": "<structural>", "actual": "Holds", "states": 2}));
        let report = serde_json::json!({"jobs": jobs});
        for file in ["native.json", "clean.json"] {
            std::fs::write(run.folder.join(file), report.to_string()).unwrap();
        }
        std::fs::write(
            run.folder.join("runner.sh"),
            r#"#!/bin/sh
set -eu
if [ "$1" = talia ]; then cat "$CASE_DIR/native.json"; exit 0; fi
echo '2 states generated, 2 distinct states found, 0 states left on queue.'
exit 0
"#,
        )
        .unwrap();
        let report = run.report();
        let row = report["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["job"] == "Split")
            .unwrap();
        assert_eq!(row["tlc"]["verdict"], "holds", "{report}");
        assert_eq!(row["native"]["verdict"], "error", "{report}");
        assert_eq!(row["different"], true, "{report}");
    }
}

#[test]
fn jvm_memory_reports_are_not_judged() {
    let mut run = Run::new("jvm-memory");
    let report = run.report();
    let row = &report["rows"][0];
    assert_eq!(row["tlc"]["verdict"], "error", "{report}");
    assert_eq!(row["judged"], false, "{report}");
    assert_eq!(
        row["why"], "TLC ran out of memory (OutOfMemoryError)",
        "{report}"
    );
}

#[test]
fn an_equal_simulation_never_claims_a_real_judgement() {
    let mut run = Run::new("equal");
    let report = run.report();
    let rows = report["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().all(|row| row["equal"] == true));
    assert_eq!(report["judge"], "a test runner (not TLC)");
    assert_eq!(report["equal"], false);
    assert_eq!(report["judged"], false);
}

#[test]
fn unreadable_process_output_is_a_tool_failure() {
    let mut run = Run::new("unreadable");
    std::fs::write(run.folder.join("runner.sh"), "#!/bin/sh\nprintf '\\377'\n").unwrap();
    let output = run.command.output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr
            .lines()
            .any(|line| line.starts_with("judge tool failure: cannot read talia output:")),
        "{stderr}"
    );
}

#[test]
fn nested_error_frames_survive_the_diagnostic_excerpt() {
    let mut run = Run::new("nested-place");
    let report = run.report();
    let row = &report["rows"][0];
    assert_eq!(row["tlc"]["verdict"], "error");
    assert_eq!(row["native"]["verdict"], "error");
    assert_eq!(row["places"], "equal");
    assert_eq!(
        row["tlc_place"],
        serde_json::json!({"module": "Model_b", "line": 4})
    );
    assert_eq!(row["native_place"], row["tlc_place"]);
    assert_eq!(row["different"], false);
}
