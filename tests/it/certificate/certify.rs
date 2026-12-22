use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

use super::reference::out_folder;

mod tool_lean;

const COUNTER: &str = "tests/fixtures/certificate/counter.tal";
const VERSION: &str = "talia-ref\ttalia-ref-trace\t2\nlean\t4.24.0\n";

pub(crate) fn claims(report: &Value) -> Vec<(usize, String, String, String, Vec<usize>)> {
    fn walk(
        jobs: &[Value],
        prefix: &[usize],
        next: &mut usize,
        out: &mut Vec<(usize, String, String, String, Vec<usize>)>,
    ) {
        for (at, job) in jobs.iter().enumerate() {
            let mut path = prefix.to_vec();
            path.push(at);
            let actual = job["actual"].as_str().unwrap_or("");
            if !job["trace"].is_null()
                && ["Counterexample", "Witness", "Deadlock", "NotInductive"].contains(&actual)
            {
                out.push((
                    *next,
                    job["property"].as_str().unwrap().to_string(),
                    actual.to_string(),
                    job["engine"].as_str().unwrap().to_string(),
                    path.clone(),
                ));
            }
            *next += 1;
            if let Some(inner) = job["index_results"].as_array() {
                walk(inner, &path, next, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(report["jobs"].as_array().unwrap(), &[], &mut 0, &mut out);
    out
}

pub(crate) fn plain_report(entry: &str) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--json",
            "--engine",
            "native",
            "--workers",
            "1",
            entry,
        ])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{error}: {}",
            String::from_utf8_lossy(&[output.stdout, output.stderr].concat())
        )
    })
}

pub(crate) fn stub(folder: &Path, name: &str, version: &str, body: &str) -> PathBuf {
    let answer = folder.join(format!("{name}.version"));
    std::fs::write(&answer, version).unwrap();
    let path = folder.join(name);
    let script = format!(
        "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then\n  cat '{}'\n  exit 0\nfi\n{body}\n",
        answer.display()
    );
    std::fs::write(&path, script).unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn answering(folder: &Path, name: &str, lines: &[String], code: i32) -> PathBuf {
    let out = folder.join(format!("{name}.out"));
    let mut text = String::from("format\ttalia-ref-trace\t2\n");
    for line in lines {
        text.push_str(line);
        text.push('\n');
    }
    std::fs::write(&out, text).unwrap();
    stub(
        folder,
        name,
        VERSION,
        &format!("cat '{}'\nexit {code}", out.display()),
    )
}

pub(crate) fn certify(checker: Option<&Path>, entry: &str, extra: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", "--certify", "--engine", "native", "--workers", "1"])
        .args(extra)
        .arg(entry)
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1");
    match checker {
        Some(path) => command.env("TALIA_REF_BIN", path),
        None => command.env_remove("TALIA_REF_BIN"),
    };
    command.output().unwrap()
}

pub(crate) fn text(output: &Output) -> String {
    format!(
        "exit {:?}\n{}{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

pub(crate) fn report_of(output: &Output) -> (Value, Value) {
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(output)));
    let certificate = report["certificate"].clone();
    assert!(certificate.is_object(), "{}", text(output));
    (report, certificate)
}

pub(crate) fn checked_hash(stdout: &[u8]) -> String {
    let printed = String::from_utf8_lossy(stdout);
    let at = printed
        .rfind(",\"certificate\":")
        .expect("a field certificate");
    talia::certification::checksum(format!("{}}}\n", &printed[..at]).as_bytes())
}

pub(crate) fn remove_kept(certificate: &Value) {
    if let Some(file) = certificate["kept_report"].as_str() {
        let folder = Path::new(file).parent().unwrap();
        assert!(Path::new(file).is_file(), "{file}");
        std::fs::remove_dir_all(folder).unwrap();
    }
}

#[test]
fn a_stub_checker_gives_each_outcome() {
    let folder = out_folder("certify-outcomes");
    let report = plain_report(COUNTER);
    let claims = claims(&report);
    assert_eq!(claims.len(), 3, "{report}");
    let line = |at: usize, answer: &str| {
        let (ordinal, property, actual, engine, _) = &claims[at];
        format!("trace\t{ordinal}\t{property}\t{actual}\t{engine}\t{answer}")
    };
    let accepted: Vec<String> = (0..claims.len()).map(|at| line(at, "accepted")).collect();
    let first = |answer: &str| {
        let mut lines = accepted.clone();
        lines[0] = line(0, answer);
        lines
    };
    let cases: Vec<(&str, PathBuf, Vec<&str>, i32, Vec<&str>, &str)> = vec![
        (
            "accepted",
            answering(&folder, "accepted", &accepted, 0),
            vec![],
            0,
            vec!["accepted", "accepted", "accepted"],
            "",
        ),
        (
            "rejected",
            answering(
                &folder,
                "rejected",
                &first("rejected\tstep 1 is no step"),
                0,
            ),
            vec![],
            1,
            vec!["rejected", "accepted", "accepted"],
            "step 1 is no step",
        ),
        (
            "not-checked",
            answering(&folder, "out", &first("out\tlasso\ta lasso trace"), 0),
            vec![],
            0,
            vec!["not_checked", "accepted", "accepted"],
            "a lasso trace",
        ),
        (
            "error-line",
            answering(&folder, "error", &first("error\tno slot for x"), 0),
            vec![],
            1,
            vec!["error", "accepted", "accepted"],
            "no slot for x",
        ),
        (
            "no-line",
            answering(&folder, "none", &[], 0),
            vec![],
            1,
            vec!["error", "error", "error"],
            "the checker gave no answer for this trace",
        ),
        (
            "duplicate",
            answering(
                &folder,
                "twice",
                &[accepted.clone(), vec![accepted[0].clone()]].concat(),
                0,
            ),
            vec![],
            1,
            vec!["error", "error", "error"],
            "answered twice",
        ),
        (
            "unknown-ordinal",
            answering(
                &folder,
                "unknown",
                &[format!(
                    "trace\t99\t{}\t{}\t{}\taccepted",
                    claims[0].1, claims[0].2, claims[0].3
                )],
                0,
            ),
            vec![],
            1,
            vec!["error", "error", "error"],
            "did not make",
        ),
        (
            "report-rejected",
            answering(
                &folder,
                "unread",
                &["report\trejected\tthe text ends".into()],
                1,
            ),
            vec![],
            1,
            vec!["error", "error", "error"],
            "Talia fault: the checker cannot read",
        ),
        (
            "unbound",
            answering(
                &folder,
                "unbound",
                &["report\tunbound\tthe entry differs".into()],
                1,
            ),
            vec![],
            1,
            vec!["error", "error", "error"],
            "the checker read other model files than talia: the entry differs",
        ),
        (
            "crash",
            stub(&folder, "crash", VERSION, "exit 3"),
            vec![],
            1,
            vec!["error", "error", "error"],
            "exit code 3",
        ),
        (
            "signal",
            stub(&folder, "signal", VERSION, "kill -9 $$"),
            vec![],
            1,
            vec!["error", "error", "error"],
            "signal 9",
        ),
        (
            "not-text",
            stub(&folder, "binary", VERSION, "printf '\\377\\376'"),
            vec![],
            1,
            vec!["error", "error", "error"],
            "not text",
        ),
        (
            "file-changed",
            {
                let out = answering(&folder, "unchanged", &accepted, 0).with_extension("out");
                stub(
                    &folder,
                    "changer",
                    VERSION,
                    &format!("printf ' ' >> \"$3\"\ncat '{}'", out.display()),
                )
            },
            vec![],
            1,
            vec!["error", "error", "error"],
            "changed before the check ended",
        ),
        (
            "timeout",
            stub(&folder, "slow", VERSION, "sleep 20"),
            vec!["--timeout", "2"],
            1,
            vec!["error", "error", "error"],
            "--timeout 2 s",
        ),
    ];
    let mut failures = Vec::new();
    for (case, checker, extra, code, results, reason) in cases {
        let output = certify(
            Some(&checker),
            COUNTER,
            &[&["--json"], extra.as_slice()].concat(),
        );
        let (report, certificate) = report_of(&output);
        let traces = certificate["traces"].as_array().unwrap();
        let got: Vec<&str> = traces
            .iter()
            .map(|t| t["result"].as_str().unwrap())
            .collect();
        let mut fault = Vec::new();
        if output.status.code() != Some(code) {
            fault.push(format!("exit {:?}, wanted {code}", output.status.code()));
        }
        if got != results {
            fault.push(format!("results {got:?}, wanted {results:?}"));
        }
        for trace in traces.iter().filter(|t| t["result"] != "accepted") {
            let why = trace["reason"].as_str().unwrap_or("");
            if !why.contains(reason) {
                fault.push(format!("reason {why:?} has no {reason:?}"));
            }
            if case == "unbound" && why.contains("fault") {
                fault.push(format!("a binding failure is no fault of Talia: {why}"));
            }
        }
        for (trace, claim) in traces.iter().zip(&claims) {
            if trace["ordinal"] != claim.0 || trace["property"] != claim.1.as_str() {
                fault.push(format!("entry {trace} is not claim {claim:?}"));
            }
        }
        let job = &report["jobs"][claims[0].4[0]];
        let no_answer = [
            "crash",
            "signal",
            "timeout",
            "unbound",
            "report-rejected",
            "duplicate",
            "unknown-ordinal",
            "not-text",
            "file-changed",
        ];
        if no_answer.contains(&case) && !certificate["report_sha256"].is_null() {
            fault.push("a report_sha256 after a checker that gave no usable answer".into());
        }
        match case {
            "accepted" => {
                if certificate["report_sha256"] != checked_hash(&output.stdout) {
                    fault.push("report_sha256 is not the hash of the checked bytes".into());
                }
                if certificate["accepted"] != 3
                    || certificate["checker"] != "talia-ref"
                    || certificate["checker_path"] != checker.to_str().unwrap()
                    || certificate["checker_sha256"]
                        != talia::certification::checksum(&std::fs::read(&checker).unwrap())
                {
                    fault.push(format!("certificate {certificate}"));
                }
            }
            "rejected" => {
                let error = job["error"].as_str().unwrap_or("");
                if job["actual"] != "ToolError"
                    || !error.starts_with("Talia fault: the Lean check rejects the trace")
                    || !error.contains("is kept at")
                    || !error.contains("then remove the folder")
                    || job["trace"].is_null()
                {
                    fault.push(format!("the rejected job: {job}"));
                }
                use std::os::unix::fs::PermissionsExt;
                let kept = Path::new(certificate["kept_report"].as_str().unwrap_or("/"));
                let mode = std::fs::metadata(kept.parent().unwrap())
                    .map(|m| m.permissions().mode() & 0o777)
                    .unwrap_or(0);
                if mode != 0o700 {
                    fault.push(format!("the kept folder has mode {mode:o}, not 700"));
                }
                remove_kept(&certificate);
            }
            "error-line" | "unbound" | "crash" => {
                if job["actual"] != "Counterexample" {
                    fault.push(format!("the verdict is not kept: {job}"));
                }
            }
            "file-changed" => {
                if !certificate["report_sha256"].is_null() {
                    fault.push(
                        "a report_sha256 for bytes that the checker may not have read".into(),
                    );
                }
            }
            "not-checked" if traces[0]["class"] != "lasso" => {
                fault.push(format!("class: {}", traces[0]));
            }
            _ => {}
        }
        eprintln!(
            "{case}: {}",
            if fault.is_empty() {
                "as wanted".into()
            } else {
                fault.join("; ")
            }
        );
        if !fault.is_empty() {
            failures.push(format!("{case}: {}\n{}", fault.join("; "), text(&output)));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn the_text_report_has_the_certificate_block() {
    let folder = out_folder("certify-text");
    let claims = claims(&plain_report(COUNTER));
    let lines: Vec<String> = claims
        .iter()
        .map(|(ordinal, property, actual, engine, _)| {
            format!("trace\t{ordinal}\t{property}\t{actual}\t{engine}\taccepted")
        })
        .collect();
    let output = certify(
        Some(&answering(&folder, "accepted", &lines, 0)),
        COUNTER,
        &[],
    );
    let shown = text(&output);
    assert_eq!(output.status.code(), Some(0), "{shown}");
    assert!(
        shown.contains(
            "Lean certificate (talia-ref, Lean 4.24.0, talia-ref-trace 2): 3 accepted, 0 rejected, 0 not checked, 0 errors"
        ),
        "{shown}"
    );
    let (ordinal, property, ..) = &claims[0];
    assert!(
        shown.contains(&format!(
            "  {ordinal} {property} (Counterexample, native, spec main, scenario main): accepted"
        )),
        "{shown}"
    );
    assert!(
        shown.contains("run talia-ref --trace on the --json output"),
        "{shown}"
    );
    assert!(
        shown.contains("talia-ref is the trusted part: compare its hash with your own build"),
        "{shown}"
    );
}

#[test]
fn a_timed_out_checker_gives_no_report_hash() {
    let folder = out_folder("certify-late");
    let checker = stub(&folder, "slow", VERSION, "sleep 20");
    let output = certify(Some(&checker), COUNTER, &["--timeout", "2"]);
    let shown = text(&output);
    assert_eq!(output.status.code(), Some(1), "{shown}");
    assert!(shown.contains("--timeout 2 s"), "{shown}");
    assert!(
        !shown.contains("The checker read the report file"),
        "{shown}"
    );
    let output = certify(Some(&checker), COUNTER, &["--json", "--timeout", "2"]);
    let (_, certificate) = report_of(&output);
    assert!(certificate["report_sha256"].is_null(), "{certificate}");
}

#[test]
fn a_model_file_changed_during_the_run_is_named() {
    let folder = out_folder("certify-changed");
    let model = folder.join("model.tal");
    std::fs::copy(COUNTER, &model).unwrap();
    let checker = stub(
        &folder,
        "editor",
        VERSION,
        &format!(
            "printf '# edited\\n' >> '{}'\nprintf 'format\\ttalia-ref-trace\\t2\\nreport\\tunbound\\tthe entry differs\\n'\nexit 1",
            model.display()
        ),
    );
    let output = certify(Some(&checker), model.to_str().unwrap(), &["--json"]);
    let (_, certificate) = report_of(&output);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let why = certificate["traces"][0]["reason"].as_str().unwrap();
    assert!(why.contains("changed during the run"), "{why}");
    assert!(why.contains("model.tal"), "{why}");
    assert!(!why.contains("fault"), "{why}");
}

#[test]
fn a_checker_that_cannot_be_used_stops_before_the_search() {
    let folder = out_folder("certify-unusable");
    let accepted = answering(&folder, "accepted", &[], 0);
    let old = stub(
        &folder,
        "old",
        "talia-ref\ttalia-ref-trace\t1\nlean\t4.24.0\n",
        "exit 0",
    );
    let missing = folder.join("no-such-checker");
    let mut cases: Vec<(&str, Output, &str)> = vec![
        (
            "missing",
            certify(Some(&missing), COUNTER, &[]),
            "is no file",
        ),
        (
            "old-format",
            certify(Some(&old), COUNTER, &[]),
            "this talia reads talia-ref-trace 2",
        ),
        (
            "no-source-text",
            certify(Some(&accepted), COUNTER, &["--json", "--no-source-text"]),
            "--no-source-text",
        ),
        (
            "tla-parity",
            Command::new(env!("CARGO_BIN_EXE_talia"))
                .args(["check", "--certify", "--engine", "parity"])
                .arg("tests/fixtures/certificate/imported/Counter.tla")
                .args(["--experimental", "tla-import"])
                .env("TALIA_REF_BIN", &accepted)
                .output()
                .unwrap(),
            "--certify does not apply to a .tla entry with --engine parity",
        ),
        (
            "compile",
            Command::new(env!("CARGO_BIN_EXE_talia"))
                .args(["compile", "--certify", "--out"])
                .arg(folder.join("out"))
                .arg(COUNTER)
                .output()
                .unwrap(),
            "--certify-translation",
        ),
    ];
    let beside = Path::new(env!("CARGO_BIN_EXE_talia")).with_file_name("talia-ref");
    if !beside.exists() {
        cases.push(("unset", certify(None, COUNTER, &[]), "is not next to talia"));
    }
    for (case, output, wanted) in cases {
        let shown = text(&output);
        assert_eq!(output.status.code(), Some(2), "{case}: {shown}");
        assert!(output.stdout.is_empty(), "{case}: {shown}");
        assert!(shown.contains(wanted), "{case}: {shown}");
        if matches!(case, "missing" | "unset" | "old-format") {
            assert!(shown.contains("lake build talia-ref"), "{case}: {shown}");
        }
    }
}

#[test]
fn the_checker_next_to_talia_is_found() {
    let folder = out_folder("certify-beside");
    let claims = claims(&plain_report(COUNTER));
    let lines: Vec<String> = claims
        .iter()
        .map(|(ordinal, property, actual, engine, _)| {
            format!("trace\t{ordinal}\t{property}\t{actual}\t{engine}\taccepted")
        })
        .collect();
    let bin = folder.join("bin");
    std::fs::create_dir(&bin).unwrap();
    answering(&bin, "talia-ref", &lines, 0);
    let talia = bin.join("talia");
    std::fs::copy(env!("CARGO_BIN_EXE_talia"), &talia).unwrap();
    let output = Command::new(&talia)
        .args([
            "check",
            "--certify",
            "--json",
            "--engine",
            "native",
            "--workers",
            "1",
            COUNTER,
        ])
        .env_remove("TALIA_REF_BIN")
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .output()
        .unwrap();
    let (_, certificate) = report_of(&output);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(certificate["accepted"], 3, "{certificate}");
    std::fs::remove_dir_all(&bin).unwrap();
}

#[test]
fn a_stop_while_the_checker_runs_checks_nothing() {
    let folder = out_folder("certify-stop");
    let marker = folder.join("started");
    let checker = stub(
        &folder,
        "waiting",
        VERSION,
        &format!("touch '{}'\nsleep 30", marker.display()),
    );
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--certify",
            "--json",
            "--engine",
            "native",
            "--workers",
            "1",
            COUNTER,
        ])
        .env("TALIA_REF_BIN", &checker)
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let began = std::time::Instant::now();
    while !marker.exists() && began.elapsed() < std::time::Duration::from_secs(60) {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    assert!(marker.exists(), "the checker did not start");
    let killed = Command::new("kill")
        .args(["-TERM", &child.id().to_string()])
        .status()
        .unwrap();
    assert!(killed.success());
    let output = child.wait_with_output().unwrap();
    assert!(
        began.elapsed() < std::time::Duration::from_secs(25),
        "{}",
        text(&output)
    );
    assert_eq!(output.status.code(), Some(130), "{}", text(&output));
    let (_, certificate) = report_of(&output);
    assert_eq!(
        certificate["not_run"], "the run was interrupted",
        "{certificate}"
    );
    assert!(certificate["report_sha256"].is_null(), "{certificate}");
    for trace in certificate["traces"].as_array().unwrap() {
        assert_eq!(trace["result"], "not_checked", "{trace}");
    }
}

#[test]
fn a_bare_checker_name_is_the_file_in_the_working_folder() {
    let folder = out_folder("certify-bare");
    let entry = Path::new(COUNTER).canonicalize().unwrap();
    let claims = claims(&plain_report(COUNTER));
    let lines = |answer: &str| -> Vec<String> {
        claims
            .iter()
            .map(|(ordinal, property, actual, engine, _)| {
                format!("trace\t{ordinal}\t{property}\t{actual}\t{engine}\t{answer}")
            })
            .collect()
    };
    let work = folder.join("work");
    let decoys = folder.join("decoys");
    std::fs::create_dir(&work).unwrap();
    std::fs::create_dir(&decoys).unwrap();
    let own = answering(&work, "talia-ref", &lines("accepted"), 0);
    let decoy = answering(&decoys, "talia-ref", &lines("rejected\tthe decoy ran"), 0);
    let path = format!(
        "{}:{}",
        decoys.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--certify",
            "--json",
            "--engine",
            "native",
            "--workers",
            "1",
        ])
        .arg(&entry)
        .current_dir(&work)
        .env("TALIA_REF_BIN", "talia-ref")
        .env("PATH", path)
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .output()
        .unwrap();
    let (_, certificate) = report_of(&output);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(certificate["accepted"], 3, "{certificate}");
    let checker_path = Path::new(
        certificate["checker_path"]
            .as_str()
            .expect("checker_path string"),
    );
    assert!(checker_path.is_absolute(), "{certificate}");
    let resolved = std::fs::canonicalize(checker_path).unwrap();
    assert_eq!(
        resolved,
        std::fs::canonicalize(&own).unwrap(),
        "{certificate}"
    );
    assert_ne!(
        resolved,
        std::fs::canonicalize(&decoy).unwrap(),
        "{certificate}"
    );
}

#[test]
fn a_report_file_that_cannot_be_written_keeps_the_report() {
    let folder = out_folder("certify-tmpdir");
    let claims = claims(&plain_report(COUNTER));
    let lines: Vec<String> = claims
        .iter()
        .map(|(ordinal, property, actual, engine, _)| {
            format!("trace\t{ordinal}\t{property}\t{actual}\t{engine}\taccepted")
        })
        .collect();
    let checker = answering(&folder, "accepted", &lines, 0);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--certify",
            "--json",
            "--engine",
            "native",
            "--workers",
            "1",
            COUNTER,
        ])
        .env("TALIA_REF_BIN", &checker)
        .env("TMPDIR", folder.join("no-such-folder"))
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .output()
        .unwrap();
    let (report, certificate) = report_of(&output);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert_eq!(
        report["jobs"][claims[0].4[0]]["actual"], "Counterexample",
        "{report}"
    );
    for trace in certificate["traces"].as_array().unwrap() {
        assert_eq!(trace["result"], "error", "{trace}");
        let why = trace["reason"].as_str().unwrap();
        assert!(
            why.starts_with("talia cannot write the report file for the checker"),
            "{why}"
        );
    }
    assert!(certificate["report_sha256"].is_null(), "{certificate}");
}

#[test]
fn a_run_with_nothing_to_check_says_so() {
    let folder = out_folder("certify-holds");
    let model = folder.join("holds.tal");
    std::fs::write(
        &model,
        "state x: Int\ninit { x = 0 }\naction up {\n  require x < 3\n  next { x' = x + 1 }\n}\naction reset {\n  require x == 3\n  next { x' = 0 }\n}\nstep {\n  choose {\n    up\n    reset\n  }\n}\ninvariant small { x < 4 }\nspec main {}\n",
    )
    .unwrap();
    let checker = stub(&folder, "never", VERSION, "exit 3");
    let hash = talia::certification::checksum(&std::fs::read(&checker).unwrap());
    let output = certify(Some(&checker), model.to_str().unwrap(), &[]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let block = format!(
        "\nLean certificate (talia-ref, Lean 4.24.0, talia-ref-trace 2): 0 accepted, 0 rejected, 0 not checked, 0 errors\n  checker {} (sha256 {hash})\n  no counterexample trace to check\n",
        checker.display()
    );
    assert!(stdout.ends_with(&block), "{}", text(&output));
    let output = certify(Some(&checker), model.to_str().unwrap(), &["--json"]);
    let (_, certificate) = report_of(&output);
    assert!(certificate["report_sha256"].is_null(), "{certificate}");
    assert_eq!(
        certificate["traces"],
        serde_json::json!([]),
        "{certificate}"
    );
}

#[test]
fn the_memory_last_resort_says_that_nothing_is_checked() {
    let folder = out_folder("certify-memory");
    let model = folder.join("model.tal");
    std::fs::write(
        &model,
        "fn grow(xs: List(Int), n: Int) -> List(Int)\n  decreases n\n{\n  if n <= 0 { xs } else { grow(list.concat(xs, xs), n - 1) }\n}\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant wide { grow([x], 24).size > 0 }\nspec main {}\n",
    )
    .unwrap();
    let checker = stub(&folder, "never", VERSION, "exit 3");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--certify", "--engine", "native", "--workers", "1"])
        .args(["--memory-limit", "64", "--timeout", "120"])
        .arg(&model)
        .env("TALIA_REF_BIN", &checker)
        .env("XDG_CACHE_HOME", &folder)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("did not stop before the hard limit"),
        "{}",
        text(&output)
    );
    assert!(
        stdout.contains("Lean certificate: not checked: the memory limit stopped the run"),
        "{}",
        text(&output)
    );
}
