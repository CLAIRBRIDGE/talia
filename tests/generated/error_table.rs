//! The obligation table of run-time errors (tests/README.md, "Run-time error
//! tests"): `errors/table.txt` names each run-time error of the native engine,
//! the place in `src/explore` that raises it, a model that reaches it, and the
//! answer of TLC, Z3 and Apalache for one job of that model. The test runs the
//! engines and fails when an engine gives no error, or another error, than its
//! cell says. Also the answers that the error forms compare (error_run.rs).

mod tool_apalache;
mod tool_tlc;

use std::{
    fmt,
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};

use crate::generated::harness::{Outcome, classify, talia, talia_bin, write_files};

/// The answer of one engine for one job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// Holds, BoundedHolds, Counterexample, Witness, ...
    Verdict(String),
    /// A ToolError: its place in the model (line, column) and its text.
    Error(Option<(u32, u32)>, String),
    /// A located refusal: "not supported ...".
    Refused(String),
    /// No answer: a crash, a run over its limit, a Timeout, a missing job.
    Failed(String),
}

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Answer::Verdict(v) => write!(f, "{v}"),
            Answer::Error(Some((l, c)), text) => write!(f, "{text:?}@{l}:{c}"),
            Answer::Error(None, text) => write!(f, "{text:?}"),
            Answer::Refused(text) => write!(f, "refused ({})", short(text)),
            Answer::Failed(text) => write!(f, "no answer ({})", short(text)),
        }
    }
}

fn short(text: &str) -> String {
    text.chars().take(120).collect()
}

/// Splits "Talia m.tal:5:15: text" into the place and the text.
pub fn parse_error(error: &str) -> (Option<(u32, u32)>, String) {
    let Some(at) = error.find(".tal:") else {
        return (None, error.trim().to_string());
    };
    let rest = &error[at + 5..];
    let mut parts = rest.splitn(3, ':');
    let line = parts.next().and_then(|l| l.parse().ok());
    let column = parts.next().and_then(|c| c.parse().ok());
    match (line, column, parts.next()) {
        (Some(l), Some(c), Some(text)) => (Some((l, c)), text.trim().to_string()),
        _ => (None, error.trim().to_string()),
    }
}

/// The answer for `job` in the outcome of one run.
pub fn answer(outcome: &Outcome, job: &str) -> Answer {
    match outcome {
        Outcome::Crash(sig) => Answer::Failed(format!("crash: {sig}")),
        Outcome::Hang => Answer::Failed("over the run limit".into()),
        Outcome::Rejected(m) if m.contains("not supported") => Answer::Refused(m.clone()),
        Outcome::Rejected(m) => Answer::Failed(format!("rejected: {m}")),
        Outcome::Report(jobs, _) => match jobs.iter().find(|j| j.property == job) {
            None => Answer::Failed(format!("no job {job}")),
            Some(j) => {
                let error = j.error.clone().unwrap_or_default();
                match j.actual.as_str() {
                    "ToolError" if error.contains("not supported") => Answer::Refused(error),
                    "ToolError" if error.contains("memory limit") => Answer::Failed(error),
                    "ToolError" => {
                        let (place, text) = parse_error(&error);
                        Answer::Error(place, text)
                    }
                    "Timeout" | "NotChecked" | "NotRun" => {
                        Answer::Failed(format!("{} {error}", j.actual))
                    }
                    actual => Answer::Verdict(actual.into()),
                }
            }
        },
    }
}

/// `talia check FILE` on one engine in `dir`, for one job alone or the whole model.
pub fn run_engine(
    dir: &Path,
    file: &str,
    engine: &str,
    length: usize,
    property: Option<&str>,
) -> (Outcome, String) {
    let mut args: Vec<String> = ["check", file, "--json", "--timeout", "60"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let extra: &[&str] = match engine {
        "native" => &["--workers", "1"],
        "tlc" => &[
            "--engine",
            "tlc",
            "--workers",
            "1",
            "--memory-limit",
            "1024",
        ],
        "symbolic" => &["--engine", "symbolic", "--memory-limit", "4000"],
        _ => &["--engine", "apalache", "--memory-limit", "3072"],
    };
    args.extend(extra.iter().map(|s| s.to_string()));
    if matches!(engine, "symbolic" | "apalache") {
        args.extend(["--length".into(), length.to_string()]);
    }
    if let Some(property) = property {
        args.extend(["--property".into(), property.into()]);
    }
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let outcome = classify(&talia(dir, &refs, Duration::from_secs(120)));
    (outcome, format!("{} {}", talia_bin(), args.join(" ")))
}

/// What a cell of the table asks for.
#[derive(Clone, Debug)]
enum Expect {
    /// The native answer.
    Native,
    Error(Option<(u32, u32)>, String),
    /// A text with no source place.
    Text(String),
    Verdict(String),
    Refused,
    NotRun,
    /// The right answer, the name of an open fault, and its answer today.
    Known(Box<Expect>, String, Box<Expect>),
}

fn place(text: &str) -> Option<(u32, u32)> {
    let (l, c) = text.split_once(':')?;
    Some((l.parse().ok()?, c.parse().ok()?))
}

fn parse_cell(cell: &str, row_text: &str) -> Expect {
    let cell = cell.trim();
    if let Some((right, rest)) = cell.split_once(" !") {
        let (fault, today) = rest.split_once(' ').expect("a mark is: RIGHT !FAULT TODAY");
        return Expect::Known(
            Box::new(parse_cell(right, row_text)),
            fault.into(),
            Box::new(parse_cell(today, row_text)),
        );
    }
    match cell {
        "=" => Expect::Native,
        "refused" => Expect::Refused,
        "-" => Expect::NotRun,
        _ if cell.starts_with('@') => Expect::Error(place(&cell[1..]), row_text.into()),
        _ if cell.starts_with('"') => {
            let end = cell[1..].find('"').expect("a closing quote") + 1;
            let text = cell[1..end].to_string();
            match cell[end + 1..].strip_prefix('@') {
                Some(at) => Expect::Error(place(at), text),
                None => Expect::Text(text),
            }
        }
        _ if place(cell).is_some() => Expect::Error(place(cell), row_text.into()),
        _ => Expect::Verdict(cell.into()),
    }
}

fn matches(expect: &Expect, native: &Expect, got: &Answer) -> bool {
    match (expect, got) {
        (Expect::Native, _) => matches(native, native, got),
        (Expect::Error(p, t), Answer::Error(q, u)) => p == q && u.starts_with(t.as_str()),
        (Expect::Text(t), Answer::Error(_, u)) => u.contains(t.as_str()),
        (Expect::Verdict(v), Answer::Verdict(w)) => v == w,
        (Expect::Refused, Answer::Refused(_)) => true,
        _ => false,
    }
}

pub struct TableRow {
    pub id: String,
    pub text: String,
    pub job: String,
    cells: Vec<(String, String)>,
}

pub fn errors_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/generated/errors")
}

pub fn table() -> Vec<TableRow> {
    let text = std::fs::read_to_string(errors_dir().join("table.txt")).unwrap();
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('|').map(str::trim).collect();
        assert!(fields.len() >= 8, "table.txt: 9 fields: {line}");
        let engines = ["native", "tlc", "symbolic", "apalache"];
        rows.push(TableRow {
            id: fields[0].into(),
            text: fields[1].into(),
            job: fields[3].into(),
            cells: engines
                .iter()
                .zip(&fields[4..8])
                .map(|(e, c)| (e.to_string(), c.to_string()))
                .collect(),
        });
    }
    rows
}

/// One line of the result: the row, the engine, the answer, and a problem.
pub struct Line {
    pub row: String,
    pub engine: String,
    pub answer: String,
    pub problem: Option<String>,
    pub known: Option<String>,
}

fn check_row(row: &TableRow, engines: &[&str], work: &Path) -> Vec<Line> {
    let dir = work.join(&row.id);
    let file = format!("{}.tal", row.id);
    let model = std::fs::read_to_string(errors_dir().join(&file)).unwrap();
    write_files(&dir, &[(file.clone(), model)]);
    let cell = |engine: &str| {
        let text = &row.cells.iter().find(|(e, _)| e == engine).unwrap().1;
        parse_cell(text, &row.text)
    };
    let native = cell("native");
    let mut lines = Vec::new();
    for engine in engines {
        let expect = cell(engine);
        if matches!(expect, Expect::NotRun) {
            continue;
        }
        let (outcome, command) = run_engine(&dir, &file, engine, 3, None);
        let got = answer(&outcome, &row.job);
        let (problem, known) = match &expect {
            Expect::Known(right, fault, today) => {
                if matches(today, &native, &got) {
                    (None, Some(fault.clone()))
                } else if matches(right, &native, &got) {
                    (
                        Some(format!(
                            "the open fault {fault} no longer shows: the cell is now the right answer; remove the mark"
                        )),
                        None,
                    )
                } else {
                    (
                        Some(format!(
                            "expected {right:?} (or {today:?} while {fault} is open)"
                        )),
                        None,
                    )
                }
            }
            _ if matches(&expect, &native, &got) => (None, None),
            _ => (
                Some(format!("expected {expect:?}; command: {command}")),
                None,
            ),
        };
        lines.push(Line {
            row: row.id.clone(),
            engine: engine.to_string(),
            answer: got.to_string(),
            problem,
            known,
        });
    }
    lines
}

/// Runs the table on `engines` (native first) and fails on any problem.
pub fn run_table(test: &str, engines: &[&str]) {
    let work = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("generated-work")
        .join(test);
    let _ = std::fs::remove_dir_all(&work);
    let rows = table();
    let jobs = std::env::var("TALIA_GEN_JOBS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4usize)
        .max(1);
    let next = AtomicUsize::new(0);
    let results = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                loop {
                    let n = next.fetch_add(1, Ordering::SeqCst);
                    let Some(row) = rows.get(n) else { break };
                    let lines = check_row(row, engines, &work);
                    results.lock().unwrap().push((n, lines));
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|(n, _)| *n);
    let mut report = String::new();
    let mut problems = 0;
    for line in results.iter().flat_map(|(_, lines)| lines) {
        let mark = match (&line.problem, &line.known) {
            (Some(p), _) => {
                problems += 1;
                format!("  PROBLEM: {p}")
            }
            (None, Some(fault)) => format!("  known open fault {fault}"),
            _ => String::new(),
        };
        report.push_str(&format!(
            "{:<26} {:<9} {}{mark}\n",
            line.row, line.engine, line.answer
        ));
    }
    let out = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("generated")
        .join(test);
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join("answers.txt"), &report).unwrap();
    eprintln!("{test}: {} rows, engines {engines:?}\n{report}", rows.len());
    let _ = std::fs::remove_dir_all(&work);
    assert_eq!(
        problems, 0,
        "{test}: {problems} answers differ from tests/generated/errors/table.txt; the models are in tests/generated/errors/"
    );
}
