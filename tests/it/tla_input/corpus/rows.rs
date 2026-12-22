use super::*;
use serde_json::Value;

pub(super) fn read(path: &Path) -> Vec<Value> {
    let text = std::fs::read(path).unwrap_or_default();
    text.split_inclusive(|byte| *byte == b'\n')
        .filter(|line| line.last() == Some(&b'\n'))
        .filter_map(|line| serde_json::from_slice::<Value>(line).ok())
        .filter(|row| row["job"].is_string() && row["judged"].is_boolean())
        .collect()
}

fn tlc_verdict(row: &Value) -> bool {
    match row["tlc"]["verdict"].as_str() {
        Some("holds") => row["job"] == "assumptions" || row["tlc"]["states"].as_u64().is_some(),
        Some("violated" | "deadlock") => true,
        _ => false,
    }
}

fn different(row: &Value) -> bool {
    tlc_verdict(row) && row["judged"] == true && row["equal"] == false
}

pub(super) fn differences(report: Option<&Value>, decided: &[Value]) -> String {
    report_rows(report)
        .into_iter()
        .flatten()
        .chain(decided)
        .filter(|row| different(row))
        .map(Value::to_string)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>()
        .join("\n")
}

fn report_rows(report: Option<&Value>) -> Option<&[Value]> {
    report?.get("rows")?.as_array().map(Vec::as_slice)
}

fn gate_failure(row: &Value) -> Option<String> {
    if row["job"] == "native fault" {
        return Some(format!("native failed: {}", row["native"]["detail"]));
    }
    let detail = row["tlc"]["detail"].as_str().unwrap_or_default();
    let setup = detail.starts_with("no judge")
        || [
            "Cannot find source file for module ",
            "Could not find or load main class",
            "NoClassDefFoundError",
            "ClassNotFoundException",
            "UnsupportedClassVersionError",
            "NoSuchMethodError",
        ]
        .iter()
        .any(|text| detail.contains(text));
    if !tlc_verdict(row) && (setup || row["judged"] == true || row["equal"] == true) {
        Some(format!(
            "{}: no TLC verdict ({}) {detail}",
            row["job"], row["tlc"]["verdict"]
        ))
    } else {
        None
    }
}

pub(super) fn expected(cfg: &Path) -> Option<usize> {
    let cfg = talia::tla_input::read_cfg(cfg).ok()?;
    let names: std::collections::BTreeSet<_> = cfg
        .invariants
        .iter()
        .chain(cfg.properties.iter())
        .map(|(name, _)| name)
        .collect();
    Some((names.len() + usize::from(cfg.check_deadlock)).max(1))
}

pub(super) fn verdict(rows: &[Value], expected: Option<usize>) -> String {
    if rows.iter().any(different) {
        return "NO".into();
    }
    let count = expected.map_or_else(
        || format!("{} rows decided", rows.len()),
        |total| format!("{} of {total} rows decided", rows.len()),
    );
    format!("not judged: the judge ran out of time ({count})")
}

#[test]
fn a_decided_difference_survives_a_missing_report() {
    let path = new_folder("judge-rows-reader");
    let equal = serde_json::json!({"job": "Inv", "judged": true, "equal": true,
        "tlc": {"verdict": "holds", "states": 2}});
    let unknown = serde_json::json!({"job": "Stop", "judged": false, "equal": false});
    let fault = serde_json::json!({"job": "Bad", "judged": true, "equal": false,
        "tlc": {"verdict": "violated"}});
    std::fs::write(&path, format!("{equal}\n{unknown}\n{{\"job\":")).unwrap();
    let rows = read(&path);
    assert_eq!(rows.len(), 2);
    assert_eq!(
        verdict(&rows, Some(3)),
        "not judged: the judge ran out of time (2 of 3 rows decided)"
    );
    assert_eq!(
        verdict(&rows, None),
        "not judged: the judge ran out of time (2 rows decided)"
    );
    std::fs::write(&path, format!("{fault}\n{unknown}\n")).unwrap();
    let rows = read(&path);
    assert!(rows.iter().any(different));
    assert_eq!(verdict(&rows, Some(3)), "NO");
    std::fs::remove_file(path).unwrap();
}

pub(super) struct Cell {
    pub text: String,
    pub fault: bool,
    pub different: bool,
    pub equal: bool,
    pub pinned: bool,
    pub places: usize,
}

pub(super) fn classify(
    report: Option<&Value>,
    decided: &[Value],
    code: Option<i32>,
    stderr: &str,
    expected: Option<usize>,
    skipped: Option<&str>,
) -> Cell {
    let rows = report_rows(report);
    let places = rows
        .unwrap_or(decided)
        .iter()
        .filter(|row| row["places"] == "differ")
        .count();
    let all = || rows.into_iter().flatten().chain(decided);
    let different = all().any(different);
    let failed: std::collections::BTreeSet<_> = all().filter_map(gate_failure).collect();
    let died = match code {
        Some(-1) => Some("a signal".to_string()),
        Some(101 | 70) => Some(format!("a panic: {stderr}")),
        _ => None,
    };
    let pinned = report.is_some_and(|report| report["judge"] == "the pinned 1.8 build");
    let tool_failure = (code == Some(1))
        .then(|| stderr.strip_prefix("judge tool failure: "))
        .flatten();
    let empty = rows.is_some_and(<[Value]>::is_empty);
    let equal = !different
        && died.is_none()
        && tool_failure.is_none()
        && failed.is_empty()
        && !empty
        && rows.is_some_and(|rows| rows.iter().all(tlc_verdict))
        && report.is_some_and(|report| report["equal"] == true && report["judged"] == true);
    let (text, fault) = if let Some(cause) = died {
        (format!("NO: the judge died: {cause}; {stderr}"), true)
    } else if let Some(message) = tool_failure {
        (format!("NO: the judge's tool failed: {message}"), true)
    } else if !failed.is_empty() {
        (
            format!(
                "not judged: {}",
                failed.into_iter().collect::<Vec<_>>().join("; ")
            ),
            true,
        )
    } else if different {
        ("NO".into(), false)
    } else if empty {
        ("NO: empty judge report".into(), true)
    } else if equal {
        (
            if pinned {
                "yes, judged by the pinned 1.8 build (counted apart)"
            } else {
                "yes"
            }
            .into(),
            false,
        )
    } else if let Some(report) = report {
        if report["judged"] == false {
            let why = rows
                .into_iter()
                .flatten()
                .filter(|row| row["judged"] == false)
                .filter_map(|row| row["why"].as_str())
                .collect::<Vec<_>>()
                .join("; ");
            (format!("not judged: {why}"), false)
        } else {
            ("NO: incomplete judge report".into(), true)
        }
    } else {
        match code {
            Some(2) => (format!("refused: {stderr}"), false),
            None => (verdict(decided, expected), false),
            Some(0) if skipped.is_some() => (format!("not judged: {}", skipped.unwrap()), false),
            other => (format!("NO: judge exit {other:?}: {stderr}"), true),
        }
    };
    Cell {
        text,
        fault,
        different,
        equal,
        pinned,
        places,
    }
}

pub(super) fn side(report: Option<&Value>, decided: &[Value], side: &str) -> String {
    report_rows(report)
        .unwrap_or(decided)
        .iter()
        .map(|row| {
            let job = row["job"].as_str().unwrap_or_default();
            let verdict = row[side]["verdict"].as_str().unwrap_or_default();
            match row[side]["states"].as_u64() {
                Some(states) => format!("{job}: {verdict} {states}"),
                None => format!("{job}: {verdict}"),
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

#[cfg(test)]
#[path = "classify_tests.rs"]
mod classify_tests;

pub(super) fn tlc_millis(log: &Path) -> u64 {
    std::fs::read_to_string(log)
        .unwrap_or_default()
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|event| {
            event["event"] == "child_end"
                && event["tool"]
                    .as_str()
                    .is_some_and(|tool| tool.contains("TLC"))
        })
        .filter_map(|event| event["ms"].as_f64())
        .sum::<f64>()
        .round() as u64
}

pub(super) fn append_model_time(folder: &Path, line: &str) {
    use std::io::Write;
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(folder.join("model-times.txt"))
    {
        let _ = writeln!(file, "{line}");
    }
}

pub(super) fn run_limited(
    args: &[&str],
    limit: Duration,
    rows: &Path,
) -> (Option<i32>, String, String) {
    use std::io::Read;

    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    super::super::judge_store::use_store(&mut command);
    std::fs::File::create(rows).unwrap();
    command.env("TALIA_TLA_JUDGE_ROWS", rows);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut child = command
        .args(crate::support::tla_args(args))
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    fn drain(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            pipe.read_to_end(&mut bytes).unwrap();
            bytes
        })
    }
    let stdout = drain(child.stdout.take().unwrap());
    let stderr = drain(child.stderr.take().unwrap());
    let started = Instant::now();
    while child.try_wait().unwrap().is_none() && started.elapsed() < limit {
        std::thread::sleep(Duration::from_millis(50));
    }
    let timed_out = child.try_wait().unwrap().is_none();
    if timed_out {
        #[cfg(unix)]
        unsafe {
            libc::killpg(child.id() as libc::pid_t, libc::SIGKILL);
        }
        let _ = child.kill();
    }
    let status = child.wait().unwrap();
    (
        if timed_out {
            None
        } else {
            Some(status.code().unwrap_or(-1))
        },
        String::from_utf8_lossy(&stdout.join().unwrap()).into_owned(),
        String::from_utf8_lossy(&stderr.join().unwrap()).into_owned(),
    )
}
