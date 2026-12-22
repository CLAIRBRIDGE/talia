use super::*;
use std::os::unix::fs::PermissionsExt;
use std::time::Duration;
use talia::tla_input::judge::{Failure, Judgement, Options};

fn shell_quote(value: &Path) -> String {
    format!("'{}'", value.to_str().unwrap().replace('\'', "'\\''"))
}

fn imported(cfg: &str) -> talia::tla_input::Import {
    let tla = fixture("JudgeIsolation.tla");
    let cfg = fixture(cfg);
    talia::tla_input::import_with(&tla, Some(&cfg), true).unwrap()
}

fn selection(cfg: &str, source: &str) -> Vec<String> {
    imported(cfg)
        .properties
        .into_iter()
        .filter_map(|(name, part)| (name == source).then_some(part))
        .collect()
}

fn run_judge(cfg: &str, text: Option<&str>, label: &str) -> (Judgement, Vec<Vec<String>>) {
    run_form("JudgeIsolation.tla", cfg, text, label, false)
}

fn run_form(
    spec: &str,
    cfg: &str,
    text: Option<&str>,
    label: &str,
    force_isolated: bool,
) -> (Judgement, Vec<Vec<String>>) {
    let folder = new_folder(label);
    std::fs::create_dir_all(&folder).unwrap();
    let calls = folder.join("calls");
    let executable = folder.join("native.sh");
    let entry = match text {
        Some(text) => {
            let path = folder.join("mutant.tal");
            std::fs::write(&path, text).unwrap();
            format!(
                "case \"$entry\" in */quiet/*) entry={} ;; esac",
                shell_quote(&path)
            )
        }
        None => String::new(),
    };
    let script = format!(
        "#!/bin/sh\nset -eu\nentry=$2\nshift 2\nprintf 'RUN\\n' >> {calls}\nprintf '%s\\n' \"$@\" >> {calls}\n{entry}\nexec {binary} check \"$entry\" \"$@\"\n",
        calls = shell_quote(&calls),
        binary = shell_quote(Path::new(env!("CARGO_BIN_EXE_talia"))),
    );
    std::fs::write(&executable, script).unwrap();
    std::fs::set_permissions(&executable, std::fs::Permissions::from_mode(0o700)).unwrap();
    let options = Options {
        talia: executable,
        workers: 1,
        timeout: Duration::from_secs(120),
        tlc_heap_mb: 256,
        force_isolated,
    };
    let report = talia::tla_input::judge::judge(&fixture(spec), Some(&fixture(cfg)), &options)
        .unwrap_or_else(|failure| match failure {
            Failure::Refused(refusal) => panic!("{refusal}"),
            Failure::Tool(message) => panic!("{message}"),
        });
    let calls = std::fs::read_to_string(calls).unwrap();
    let selections = calls
        .split("RUN\n")
        .skip(1)
        .map(|call| {
            let args: Vec<&str> = call.lines().collect();
            args.windows(2)
                .filter(|pair| pair[0] == "--property")
                .map(|pair| pair[1].to_string())
                .collect()
        })
        .collect();
    std::fs::remove_dir_all(folder).unwrap();
    (report, selections)
}

#[test]
fn judge_isolates_a_violation_an_error_and_deadlock() {
    if !tlc_available("judge_isolates_a_violation_an_error_and_deadlock") {
        return;
    }
    let cfg = "JudgeIsolation.cfg";
    let (report, calls) = run_judge(cfg, None, "judge-isolation");
    assert_eq!(
        calls,
        [
            vec![],
            selection(cfg, "First"),
            selection(cfg, "Second"),
            vec!["<structural>".to_string()],
        ]
    );
    let json = report.json(&fixture("JudgeIsolation.tla"));
    let rows = json["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3, "{json:#}");
    for (row, (job, verdict, judged)) in rows.iter().zip([
        ("First", "violated", true),
        ("Second", "error", false),
        ("deadlock", "deadlock", true),
    ]) {
        assert_eq!(row["job"], job, "{json:#}");
        for side in ["tlc", "native"] {
            assert_eq!(row[side]["verdict"], verdict, "{json:#}");
        }
        assert_eq!(row["equal"], judged, "{json:#}");
        assert_eq!(row["judged"], judged, "{json:#}");
    }
    assert_eq!(json["equal"], false, "{json:#}");
    assert_eq!(json["judged"], false, "{json:#}");
    let text = report.text(&fixture("JudgeIsolation.tla"));
    let first = text.lines().find(|line| line.contains("First")).unwrap();
    let second = text.lines().find(|line| line.contains("Second")).unwrap();
    assert!(first.ends_with("equal"), "{text}");
    assert!(second.ends_with("not judged"), "{text}");
    assert!(text.ends_with("result: not judged\n"), "{text}");
}

#[test]
fn judge_selects_all_parts_of_one_property() {
    if !tlc_available("judge_selects_all_parts_of_one_property") {
        return;
    }
    let cfg = "JudgeIsolationSplit.cfg";
    let (report, calls) = run_judge(cfg, None, "judge-isolation-split");
    let parts = selection(cfg, "Split");
    assert_eq!(parts.len(), 2);
    assert_eq!(
        calls,
        [
            vec![],
            selection(cfg, "First"),
            selection(cfg, "Second"),
            parts
        ]
    );
    let row = report.rows.iter().find(|row| row.job == "Split").unwrap();
    assert_eq!(row.tlc.verdict, "holds");
    assert_eq!(row.native.verdict, "holds");
    assert_eq!(row.tlc.states, Some(2));
    assert_eq!(row.native.states, Some(2));
    assert!(row.equal());
    assert!(row.judged());
}

#[test]
fn judge_keeps_one_native_run_for_one_property() {
    if !tlc_available("judge_keeps_one_native_run_for_one_property") {
        return;
    }
    let cfg = "JudgeIsolationOne.cfg";
    let (report, calls) = run_judge(cfg, None, "judge-isolation-one");
    assert_eq!(calls, [Vec::<String>::new()]);
    assert_eq!(report.rows.len(), 1);
    assert_eq!(report.rows[0].tlc.verdict, "violated");
    assert_eq!(report.rows[0].native.verdict, "violated");
    assert!(report.equal());
    assert!(report.judged());
}

#[test]
fn judge_uses_one_structural_run_without_properties() {
    if !tlc_available("judge_uses_one_structural_run_without_properties") {
        return;
    }
    for (cfg, label, job, verdict) in [
        (
            "JudgeIsolationDeadlock.cfg",
            "judge-isolation-deadlock",
            "deadlock",
            "deadlock",
        ),
        (
            "JudgeIsolationStates.cfg",
            "judge-isolation-states",
            "states",
            "holds",
        ),
    ] {
        let (report, calls) = run_judge(cfg, None, label);
        let expected = if job == "deadlock" {
            vec![vec![], vec!["<structural>".to_string()]]
        } else {
            vec![vec![]]
        };
        assert_eq!(calls, expected);
        assert_eq!(report.rows.len(), 1);
        let row = &report.rows[0];
        assert_eq!(row.job, job);
        assert_eq!(row.tlc.verdict, verdict);
        assert_eq!(row.native.verdict, verdict);
        if job == "states" {
            assert_eq!(row.tlc.states, Some(2));
            assert_eq!(row.native.states, Some(2));
        }
        assert!(report.equal());
        assert!(report.judged());
    }
}

#[test]
fn shared_judge_still_reports_a_mutated_property() {
    if !tlc_available("shared_judge_still_reports_a_mutated_property") {
        return;
    }
    let cfg = "JudgeIsolationOne.cfg";
    let import = imported(cfg);
    let names = selection(cfg, "First");
    let first = &names[0];
    let original = format!("invariant {first} {{\n  x == 1\n}}");
    let replacement = format!("invariant {first} {{\n  x >= 0\n}}");
    assert_eq!(import.text.matches(&original).count(), 1, "{}", import.text);
    let mutant = import.text.replacen(&original, &replacement, 1);
    let (report, calls) = run_judge(cfg, Some(&mutant), "judge-isolation-mutant");
    assert_eq!(calls, [Vec::<String>::new()]);
    assert_eq!(report.rows.len(), 1);
    let row = &report.rows[0];
    assert_eq!(row.job, "First");
    assert_eq!(row.tlc.verdict, "violated");
    assert_eq!(row.native.verdict, "holds");
    assert_eq!(row.native.states, Some(2));
    assert!(!row.equal());
    assert!(row.judged());
    assert!(!report.equal());
    assert!(report.judged());
    let json = report.json(&fixture("JudgeIsolation.tla"));
    assert_eq!(json["rows"][0]["equal"], false, "{json:#}");
    assert_eq!(json["rows"][0]["judged"], true, "{json:#}");
    assert!(
        report
            .text(&fixture("JudgeIsolation.tla"))
            .ends_with("result: DIFFERENT\n")
    );
}

fn replace_invariant(text: &str, name: &str, body: &str) -> String {
    let head = format!("invariant {name} {{\n");
    let start = text
        .find(&head)
        .unwrap_or_else(|| panic!("{head:?} in {text}"));
    let end = start + text[start..].find("\n}").unwrap() + 2;
    format!("{}{}  {body}\n}}{}", &text[..start], head, &text[end..])
}

#[test]
fn differing_row_beside_error_is_a_fault() {
    if !tlc_available("differing_row_beside_error_is_a_fault") {
        return;
    }
    let cfg = "JudgeIsolation.cfg";
    let import = imported(cfg);
    let mutant = replace_invariant(&import.text, &selection(cfg, "First")[0], "x >= 0");
    let (report, _) = run_judge(cfg, Some(&mutant), "judge-mixed-fault");
    let json = report.json(&fixture("JudgeIsolation.tla"));
    assert_eq!(json["rows"][0]["tlc"]["verdict"], "violated", "{json:#}");
    assert_eq!(json["rows"][0]["native"]["verdict"], "holds", "{json:#}");
    assert_eq!(json["rows"][0]["different"], true, "{json:#}");
    assert_eq!(json["rows"][1]["tlc"]["verdict"], "error", "{json:#}");
    assert_eq!(json["rows"][1]["native"]["verdict"], "error", "{json:#}");
    assert_eq!(json["rows"][1]["judged"], false, "{json:#}");
    assert_eq!(json["rows"][2]["equal"], true, "{json:#}");
    assert_eq!(json["different"], true, "{json:#}");
    assert_eq!(json["equal"], false, "{json:#}");
    assert_eq!(json["judged"], false, "{json:#}");
    assert_eq!(report.exit_code(), 1);
    assert!(
        report
            .text(&fixture("JudgeIsolation.tla"))
            .ends_with("result: DIFFERENT\n")
    );
}

#[test]
fn removing_a_stop_is_a_difference() {
    if !tlc_available("removing_a_stop_is_a_difference") {
        return;
    }
    let cfg = "JudgeIsolation.cfg";
    let import = imported(cfg);
    let mutant = replace_invariant(&import.text, &selection(cfg, "Second")[0], "True");
    assert!(import.text.contains("unreachable("), "{}", import.text);
    let (report, calls) = run_judge(cfg, Some(&mutant), "judge-removed-stop");
    assert_eq!(calls, [vec![], vec!["<structural>".to_string()]]);
    let row = report.rows.iter().find(|row| row.job == "Second").unwrap();
    assert_eq!(row.tlc.verdict, "error");
    assert_eq!(row.native.verdict, "holds");
    assert!(row.judged());
    assert!(row.different());
    assert!(row.json()["why"].is_null());
    assert!(report.different());
    assert_eq!(report.exit_code(), 1);
}

#[test]
fn both_native_forms_agree_on_different_engine_paths() {
    if !tlc_available("both_native_forms_agree_on_different_engine_paths") {
        return;
    }
    for (spec, cfg, fallback, states) in [
        ("JudgePaths.tla", "JudgePaths.cfg", false, Some(4)),
        ("JudgePaths.tla", "JudgePathsSym.cfg", false, Some(2)),
        ("FnPointOk.tla", "FnPointActConstraint.cfg", false, Some(2)),
        ("JudgeIsolation.tla", "JudgeIsolation.cfg", true, None),
    ] {
        let (shared, shared_calls) = run_form(spec, cfg, None, "judge-shared", false);
        let (isolated, isolated_calls) = run_form(spec, cfg, None, "judge-isolated", true);
        assert_eq!(shared.rows.len(), isolated.rows.len(), "{spec} {cfg}");
        for (shared, isolated) in shared.rows.iter().zip(&isolated.rows) {
            assert_eq!(shared.job, isolated.job, "{spec} {cfg}");
            for (left, right) in [
                (&shared.tlc, &isolated.tlc),
                (&shared.native, &isolated.native),
            ] {
                assert_eq!(
                    left.verdict, right.verdict,
                    "{spec} {cfg}: {shared:?} {isolated:?}"
                );
                assert_eq!(
                    left.states, right.states,
                    "{spec} {cfg}: {shared:?} {isolated:?}"
                );
            }
            assert_eq!(shared.judged(), isolated.judged());
            assert_eq!(shared.equal(), isolated.equal());
            if shared.job == "TypeOK" {
                assert_eq!(shared.native.states, states, "{spec} {cfg}");
            }
        }
        assert!(shared_calls[0].is_empty(), "{spec} {cfg}");
        assert!(isolated_calls[0].is_empty(), "{spec} {cfg}");
        if fallback {
            assert_eq!(shared_calls, isolated_calls, "{spec} {cfg}");
            assert_eq!(shared_calls.len(), 4);
        } else {
            assert_eq!(shared_calls.len(), 1, "{spec} {cfg}");
            assert_eq!(
                isolated_calls.len(),
                1 + isolated.rows.len(),
                "{spec} {cfg}"
            );
        }
        if spec == "JudgePaths.tla" {
            assert!(shared.equal(), "{}", shared.text(&fixture(spec)));
            let live = shared.rows.iter().find(|row| row.job == "Live").unwrap();
            assert_eq!(live.native.verdict, "violated");
        }
    }
}

#[test]
fn the_rows_file_matches_every_report_row() {
    if !tlc_available("the_rows_file_matches_every_report_row") {
        return;
    }
    let path = new_folder("judge-rows-file");
    std::fs::File::create(&path).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            fixture("JudgeIsolation.tla").to_str().unwrap(),
            "--cfg",
            fixture("JudgeIsolation.cfg").to_str().unwrap(),
            "--engine",
            "parity",
            "--json",
            "--workers",
            "1",
            "--timeout",
            "120",
        ])
        .args(["--experimental", "tla-import"])
        .env("TALIA_TLA_JUDGE_ROWS", &path)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let text = std::fs::read_to_string(&path).unwrap();
    let rows: Vec<serde_json::Value> = text
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), 3);
    assert_eq!(&rows, report["rows"].as_array().unwrap());
    assert!(
        rows[1]["why"]
            .as_str()
            .unwrap()
            .contains("both tools stopped")
    );
    std::fs::remove_file(path).unwrap();
}

#[test]
fn behavior_stops_also_stop_the_structural_row() {
    if !tlc_available("behavior_stops_also_stop_the_structural_row") {
        return;
    }
    for (spec, cfg) in [
        ("ReplWrite", "ReplWritePlain.cfg"),
        ("ReplInit", "ReplInitPlain.cfg"),
        ("InitValue", "InitValueStop.cfg"),
        ("ReplLevel", "ReplLevelStop.cfg"),
    ] {
        let report = judge(spec, cfg);
        let deadlock = report["rows"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["job"] == "deadlock")
            .unwrap();
        assert_eq!(deadlock["tlc"]["verdict"], "error", "{report:#}");
        assert_eq!(deadlock["native"]["verdict"], "error", "{report:#}");
        assert_eq!(deadlock["equal"], false, "{report:#}");
        assert_eq!(deadlock["judged"], false, "{report:#}");
    }
}
