use crate::support::{GATE_WARNING, remove_kept_import, tla_flag, without_gate};
use serde_json::Value;
use std::path::PathBuf;
use std::process::{Command, Output};

const FIXTURES: &str = "tests/fixtures/tla-input";
const TAL: &str = "tests/fixtures/contracts/bool_reflexive.tal";
const FLAG: [&str; 2] = ["--experimental", "tla-import"];

fn spec(name: &str) -> String {
    format!("{FIXTURES}/{name}.tla")
}

fn talia(args: &[&str]) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    remove_kept_import(&output.stderr);
    output
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn new_folder(label: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "talia-it-experimental-{label}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    path
}

fn gate_error(path: &str, command: &str) -> String {
    format!(
        "error: {path} is a TLA+ file. TLA+ import is experimental in this release. Run it with: talia {command} --experimental tla-import {path}\n"
    )
}

fn sentence() -> &'static str {
    GATE_WARNING.strip_prefix("warning: ").unwrap()
}

#[test]
fn check_of_a_tla_entry_without_the_flag_exits_2_with_the_text() {
    let path = spec("Counter");
    let path = path.as_str();
    let temporary = new_folder("no-flag-tmp");
    std::fs::create_dir_all(&temporary).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path, "--memory-limit", "1024"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("TMPDIR", &temporary)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{}", text(&output.stderr));
    assert_eq!(text(&output.stderr), gate_error(path, "check"));
    assert_eq!(text(&output.stdout), "");
    let made: Vec<_> = std::fs::read_dir(&temporary)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert!(made.is_empty(), "{made:?}");
    std::fs::remove_dir_all(&temporary).unwrap();
}

#[test]
fn each_tla_command_without_the_flag_exits_2() {
    let path = spec("Counter");
    let path = path.as_str();
    let out = new_folder("no-flag-out");
    let out_text = out.to_str().unwrap();
    let report = "tests/fixtures/tla-input/no-such-report.json";
    for (args, command) in [
        (
            vec![
                "check",
                path,
                "--engine",
                "parity",
                "--memory-limit",
                "1024",
            ],
            "check",
        ),
        (
            vec!["check", path, "--engine", "tlc", "--memory-limit", "1024"],
            "check",
        ),
        (vec!["import", path, "--out", out_text], "import"),
        (vec!["serve", path, "--report", report], "import"),
    ] {
        let output = talia(&args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert_eq!(text(&output.stderr), gate_error(path, command), "{args:?}");
        assert_eq!(text(&output.stdout), "", "{args:?}");
    }
    assert!(!out.exists(), "{}", out.display());
    let output = talia(&["serve", path, "--report", report, FLAG[0], FLAG[1]]);
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(
        text(&output.stderr),
        format!(
            "error: {path} is a TLA+ file. talia serve reads a .tal file. Write it with: talia import --experimental tla-import {path}\n"
        )
    );
}

#[test]
fn the_warning_is_the_first_line_of_stderr() {
    let path = spec("LaterMods");
    let path = path.as_str();
    let output = talia(&[
        "check",
        path,
        "--workers",
        "1",
        "--memory-limit",
        "1024",
        FLAG[0],
        FLAG[1],
    ]);
    let stderr = text(&output.stderr);
    let lines: Vec<&str> = stderr.lines().collect();
    assert_eq!(lines.first().copied(), Some(GATE_WARNING), "{stderr}");
    assert_eq!(stderr.matches(GATE_WARNING).count(), 1, "{stderr}");
    let import_warning = lines
        .iter()
        .position(|line| line.starts_with("warning: ") && line.contains("LaterMods.tla:12: "))
        .unwrap_or_else(|| panic!("no import warning in\n{stderr}"));
    assert!(import_warning > 0, "{stderr}");
}

#[test]
fn json_has_the_warning_first_with_its_kind() {
    let path = spec("LaterMods");
    let path = path.as_str();
    let output = talia(&[
        "check",
        path,
        "--json",
        "--workers",
        "1",
        "--memory-limit",
        "1024",
        FLAG[0],
        FLAG[1],
    ]);
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(&output.stdout)));
    assert_eq!(
        text(&output.stderr).lines().next(),
        Some(GATE_WARNING),
        "{}",
        text(&output.stderr)
    );
    let warnings = report["warnings"].as_array().unwrap();
    assert_eq!(
        warnings[0],
        serde_json::json!({
            "kind": "experimental_tla_import",
            "message": sentence(),
            "source": {"file": path, "line": 1, "column": 1, "start": 0, "end": 0},
        }),
        "{report:#}"
    );
    assert!(
        warnings
            .iter()
            .any(|warning| warning["kind"] == "tla_import" && warning["source"]["line"] == 12),
        "{report:#}"
    );
    assert_eq!(
        warnings
            .iter()
            .filter(|warning| warning["kind"] == "experimental_tla_import")
            .count(),
        1,
        "{report:#}"
    );
}

fn verdicts(report: &Value) -> Vec<Value> {
    report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{report:#}"))
        .iter()
        .map(|job| {
            serde_json::json!([
                job["property"],
                job["scenario"],
                job["expected"],
                job["actual"],
                job["matched"],
                job["states"],
                job["transitions"],
                job["trace"]["states"].as_array().map(Vec::len),
            ])
        })
        .collect()
}

#[test]
fn the_warning_changes_no_result() {
    for (name, code) in [("Counter", 0), ("Jugs", 1)] {
        let path = spec(name);
        let path = path.as_str();
        let common = ["--json", "--workers", "1", "--memory-limit", "1024"];
        let imported = talia(&[&["check", path][..], &common[..], &FLAG[..]].concat());
        assert_eq!(
            imported.status.code(),
            Some(code),
            "{name}: {}",
            text(&imported.stderr)
        );
        let out = new_folder(&format!("same-{name}"));
        let wrote = talia(&[
            "import",
            path,
            "--out",
            out.to_str().unwrap(),
            FLAG[0],
            FLAG[1],
        ]);
        assert!(wrote.status.success(), "{}", text(&wrote.stderr));
        let tal = out.join(format!("{name}.tal"));
        let direct = talia(&[&["check", tal.to_str().unwrap()][..], &common[..]].concat());
        std::fs::remove_dir_all(&out).unwrap();
        assert_eq!(
            direct.status.code(),
            Some(code),
            "{name}: {}",
            text(&direct.stderr)
        );
        let parse = |output: &Output| -> Value {
            serde_json::from_slice(&output.stdout)
                .unwrap_or_else(|error| panic!("{name}: {error}: {}", text(&output.stdout)))
        };
        assert_eq!(
            verdicts(&parse(&imported)),
            verdicts(&parse(&direct)),
            "{name}"
        );
    }
}

#[test]
fn import_with_the_flag_warns_first_and_writes() {
    let path = spec("Counter");
    let path = path.as_str();
    let out = new_folder("import-flag");
    let output = talia(&[
        "import",
        path,
        "--out",
        out.to_str().unwrap(),
        FLAG[0],
        FLAG[1],
    ]);
    let stderr = text(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert_eq!(stderr.lines().next(), Some(GATE_WARNING), "{stderr}");
    let tal = out.join("Counter.tal");
    assert_eq!(text(&output.stdout), format!("wrote {}\n", tal.display()));
    assert!(tal.is_file());
    std::fs::remove_dir_all(&out).unwrap();
}

#[test]
fn an_unknown_experimental_name_exits_2() {
    let path = spec("Counter");
    let path = path.as_str();
    let output = talia(&[
        "check",
        path,
        "--experimental",
        "nope",
        "--memory-limit",
        "1024",
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("invalid value 'nope' for '--experimental <NAME>'"),
        "{stderr}"
    );
    assert!(stderr.contains("[possible values: tla-import]"), "{stderr}");
}

#[test]
fn a_tal_entry_is_unchanged() {
    let output = talia(&["check", TAL, "--memory-limit", "1024"]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    assert!(!stderr.contains("experimental"), "{stderr}");
    assert!(tla_flag(TAL).is_empty());
    let out = new_folder("tal-flag");
    let report = "tests/fixtures/tla-input/no-such-report.json";
    for args in [
        vec!["check", TAL, "--memory-limit", "1024", FLAG[0], FLAG[1]],
        vec![
            "import",
            TAL,
            "--out",
            out.to_str().unwrap(),
            FLAG[0],
            FLAG[1],
        ],
        vec!["serve", TAL, "--report", report, FLAG[0], FLAG[1]],
    ] {
        let output = talia(&args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert_eq!(
            text(&output.stderr),
            "--experimental tla-import applies only to a .tla entry\n",
            "{args:?}"
        );
        assert_eq!(text(&output.stdout), "", "{args:?}");
    }
    assert!(!out.exists());
}

#[test]
fn the_other_commands_keep_their_text_on_a_tla_entry() {
    let path = spec("Counter");
    let path = path.as_str();
    let out = new_folder("other-compile");
    let source = format!("expected .tal source: {path}");
    let file = format!("expected a .tal file: {path}");
    for (args, error) in [
        (vec!["view", path], source.as_str()),
        (vec!["mcp", path], source.as_str()),
        (
            vec!["compile", path, "--out", out.to_str().unwrap()],
            source.as_str(),
        ),
        (vec!["validate", path], source.as_str()),
        (vec!["eval", path, "1"], source.as_str()),
        (vec!["fmt", path], file.as_str()),
    ] {
        let output = talia(&args);
        let stderr = text(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {stderr}");
        assert!(stderr.contains(error), "{args:?}: {stderr}");
        assert!(!stderr.contains("experimental"), "{args:?}: {stderr}");
    }
    assert!(!out.exists());
}

#[test]
fn import_writes_the_warning_as_its_first_comment() {
    let path = spec("Counter");
    let path = path.as_str();
    let out = new_folder("import-comment");
    let output = talia(&[
        "import",
        path,
        "--out",
        out.to_str().unwrap(),
        FLAG[0],
        FLAG[1],
    ]);
    assert!(output.status.success(), "{}", text(&output.stderr));
    let tal = out.join("Counter.tal");
    let written = std::fs::read_to_string(&tal).unwrap();
    assert_eq!(
        written.lines().next(),
        Some(format!("# {GATE_WARNING}").as_str()),
        "{written}"
    );
    assert_eq!(
        written.lines().nth(1),
        Some("# Generated by talia import from Counter.tla and Counter.cfg."),
        "{written}"
    );
    let check = talia(&["check", tal.to_str().unwrap(), "--memory-limit", "1024"]);
    std::fs::remove_dir_all(&out).unwrap();
    let stderr = text(&check.stderr);
    assert_eq!(check.status.code(), Some(0), "{stderr}");
    assert_eq!(without_gate(&stderr), stderr);
}

mod tool_tlc {
    use super::*;

    #[test]
    fn parity_json_has_the_warning_first() {
        if crate::support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "parity_json_has_the_warning_first",
        ) {
            return;
        }
        let path = spec("Counter");
        let path = path.as_str();
        let output = talia(&[
            "check",
            path,
            "--engine",
            "parity",
            "--json",
            "--workers",
            "1",
            "--timeout",
            "120",
            FLAG[0],
            FLAG[1],
        ]);
        let stderr = text(&output.stderr);
        assert_eq!(stderr.lines().next(), Some(GATE_WARNING), "{stderr}");
        let report: Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{error}: {}{stderr}", text(&output.stdout)));
        assert_eq!(report["equal"], true, "{report:#}");
        let warnings = report["warnings"].as_array().unwrap();
        assert_eq!(warnings[0]["kind"], "experimental_tla_import", "{report:#}");
        assert_eq!(warnings[0]["message"], sentence(), "{report:#}");
        assert_eq!(warnings[0]["source"]["file"], path, "{report:#}");
        assert_eq!(warnings[0]["source"]["line"], 1, "{report:#}");
    }
}

#[test]
fn the_flag_helper_follows_the_entry() {
    let args = crate::support::tla_args(&["check", "Spec.tla", "--json"]);
    assert_eq!(args, ["check", "Spec.tla", "--json", FLAG[0], FLAG[1]]);
    let args = crate::support::tla_args(&["check", "Model.tal", "--out", "x.tla"]);
    assert_eq!(args, ["check", "Model.tal", "--out", "x.tla"]);
    assert_eq!(
        without_gate(&format!("{GATE_WARNING}\nwarning: other\n")),
        "warning: other\n"
    );
}
