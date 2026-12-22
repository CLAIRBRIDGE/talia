//! Runs one form of a cell on one engine and reads the report: the jobs with
//! their shown names, the warnings, and the raw text for the name checks.

use std::{path::Path, time::Duration};

use crate::generated::{cell_forms::Project, harness::*};

/// The verdict of a job for which the solver answers `unknown`.
pub const UNKNOWN: &str = "SolverUnknown";
/// `--length` of the Z3 runs.
pub const LENGTH: usize = 8;

#[derive(Clone, Debug)]
pub struct RJob {
    /// The name as the report shows it (`cs[1].small`).
    pub property: String,
    /// The name with no index (`cs.small`).
    pub shown: String,
    /// The text of the first index (`1`), if the name has one.
    pub index: Option<String>,
    pub scenario: String,
    pub actual: String,
    pub reason: String,
    pub kind: String,
    pub engine: String,
    pub steps: Option<usize>,
    pub error: String,
}

pub struct Run {
    pub engine: String,
    pub command: String,
    /// `None`: a report was read.
    pub failed: Option<String>,
    pub rejected: bool,
    pub jobs: Vec<RJob>,
    /// Kind and message of each warning.
    pub warnings: Vec<(String, String)>,
    pub report: serde_json::Value,
    /// Standard output and standard error as printed.
    pub text: String,
}

/// `cs[1].small` gives `cs.small` and `1`.
pub fn strip_index(property: &str) -> (String, Option<String>) {
    let mut shown = String::new();
    let mut first = None;
    let mut current = String::new();
    let mut inside = false;
    for c in property.chars() {
        match c {
            '[' => inside = true,
            ']' => {
                inside = false;
                if first.is_none() {
                    first = Some(current.clone());
                }
                current.clear();
            }
            _ if inside => current.push(c),
            _ => shown.push(c),
        }
    }
    (shown, first)
}

pub fn engine_args(engine: &str, timeout: u64) -> Vec<String> {
    let mut args: Vec<String> = ["check", "main.tal", "--json", "--engine", engine]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let extra: &[&str] = match engine {
        "native" => &["--workers", "1"],
        "tlc" | "parity" => &["--workers", "1", "--memory-limit", "3000"],
        _ => &[],
    };
    args.extend(extra.iter().map(|s| s.to_string()));
    if engine == "symbolic" {
        args.extend(["--length".to_string(), LENGTH.to_string()]);
    }
    args.extend(["--timeout".into(), timeout.to_string()]);
    args
}

fn run_limit() -> Duration {
    Duration::from_secs(
        std::env::var("TALIA_GEN_RUN_LIMIT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(300),
    )
}

/// Writes the files of `project` into `dir` and runs `talia check` there.
pub fn run_project(cfg: &Config, dir: &Path, project: &Project, engine: &str) -> Run {
    run_with(cfg, dir, project, engine, &[])
}

/// The same with more arguments (`--property NAME`).
pub fn run_with(cfg: &Config, dir: &Path, project: &Project, engine: &str, more: &[String]) -> Run {
    write_files(dir, &project.files);
    let mut args = engine_args(engine, cfg.timeout);
    args.extend(more.iter().cloned());
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let cli = talia(dir, &refs, run_limit());
    let text = format!("{}\n{}", cli.stdout, cli.stderr);
    let command = format!("{} {}", talia_bin(), args.join(" "));
    let mut run = Run {
        engine: engine.to_string(),
        command,
        failed: None,
        rejected: false,
        jobs: Vec::new(),
        warnings: Vec::new(),
        report: serde_json::Value::Null,
        text,
    };
    match classify(&cli) {
        Outcome::Crash(sig) => run.failed = Some(format!("crash: {sig}")),
        Outcome::Hang => run.failed = Some("hang".into()),
        Outcome::Rejected(message) => {
            run.rejected = true;
            run.failed = Some(format!("rejected: {}", normalize(&message)));
        }
        Outcome::Report(_, report) => {
            for job in report["jobs"].as_array().into_iter().flatten() {
                let s = |key: &str| job[key].as_str().unwrap_or("").to_string();
                let property = s("property");
                let (shown, index) = strip_index(&property);
                // Z3 gives no verdict (`(incomplete quantifiers)`): counted apart.
                let mut actual = s("actual");
                if actual == "ToolError" && s("error").contains("returned unknown") {
                    actual = UNKNOWN.to_string();
                }
                run.jobs.push(RJob {
                    property,
                    shown,
                    index,
                    scenario: s("scenario"),
                    actual,
                    reason: s("reason"),
                    kind: s("kind"),
                    engine: s("engine"),
                    steps: job["trace"]["steps"].as_array().map(|a| a.len()),
                    error: s("error"),
                });
            }
            for warning in report["warnings"].as_array().into_iter().flatten() {
                run.warnings.push((
                    warning["kind"].as_str().unwrap_or("").to_string(),
                    warning["message"].as_str().unwrap_or("").to_string(),
                ));
            }
            run.report = report;
        }
    }
    run
}

/// The verdict of a job, or of the jobs that stand for one property.
#[derive(Clone, Debug, PartialEq)]
pub enum Class {
    /// Holds, or a reach has its witness.
    Good,
    /// Counterexample, or a reach is unreachable.
    Bad,
    /// No job with the name.
    Missing,
    /// ToolError, Timeout, NotChecked.
    Other(String),
}

impl Class {
    pub fn text(&self) -> String {
        match self {
            Class::Good => "holds".into(),
            Class::Bad => "fails".into(),
            Class::Missing => "has no job".into(),
            Class::Other(actual) => actual.clone(),
        }
    }
    /// The solver gave no verdict: `unknown`, or the job ran into `--timeout`.
    pub fn unknown(&self) -> bool {
        matches!(self, Class::Other(actual) if actual == UNKNOWN || actual == "Timeout")
    }
    pub fn decided(&self) -> bool {
        matches!(self, Class::Good | Class::Bad)
    }
}

pub fn class_of(actual: &str) -> Class {
    match actual {
        "Holds" | "BoundedHolds" | "Witness" => Class::Good,
        "Counterexample" | "Unreachable" | "BoundedUnreachable" => Class::Bad,
        other => Class::Other(other.to_string()),
    }
}

impl Run {
    /// The jobs of one engine with the shown name `name` in `scenario`
    /// (`None`: each scenario but `skip`).
    pub fn jobs_named<'a>(
        &'a self,
        name: &'a str,
        scenario: Option<&'a str>,
        skip: Option<&'a str>,
    ) -> impl Iterator<Item = &'a RJob> {
        self.jobs.iter().filter(move |job| {
            job.shown == name
                && scenario.is_none_or(|s| job.scenario == s)
                && skip.is_none_or(|s| job.scenario != s)
        })
    }

    /// The jobs of one engine of an `--engine parity` report, as a run of it.
    pub fn only(&self, engine: &str) -> Run {
        Run {
            engine: engine.to_string(),
            command: self.command.clone(),
            failed: self.failed.clone(),
            rejected: self.rejected,
            jobs: self
                .jobs
                .iter()
                .filter(|job| job.engine == engine)
                .cloned()
                .collect(),
            warnings: self.warnings.clone(),
            report: self.report.clone(),
            text: self.text.clone(),
        }
    }

    /// One verdict for the names of one property: fails when one job fails.
    pub fn group(&self, project: &Project, names: &[String]) -> Class {
        let mut out = Class::Good;
        for name in names {
            let mut found = false;
            for job in self.jobs_named(name, project.scenario.as_deref(), project.empty.as_deref())
            {
                found = true;
                match class_of(&job.actual) {
                    Class::Bad => return Class::Bad,
                    Class::Other(actual) => out = Class::Other(actual),
                    _ => {}
                }
            }
            if !found && out == Class::Good {
                out = Class::Missing;
            }
        }
        out
    }

    /// A warning of kind `not_checked_yet` names the job: its first word is
    /// the name, or ends with `.name` (an assert `a0_ok` shows as `c.a0_ok`).
    pub fn not_checked_yet(&self, name: &str) -> bool {
        self.warnings.iter().any(|(kind, message)| {
            let first = strip_index(message.split(' ').next().unwrap_or("")).0;
            kind == "not_checked_yet" && (first == name || first.ends_with(&format!(".{name}")))
        })
    }
}

/// O7, hidden names: a generated name in the output (`__talia_`, `_each_index`,
/// `$local_`, `a__n`). A user name never holds `__`, so each `__` between two
/// name characters is one.
pub fn hidden_name(text: &str) -> Option<String> {
    for needle in ["__talia_", "_each_index", "$local_", "$index_"] {
        if let Some(at) = text.find(needle) {
            return Some(word_at(text, at));
        }
    }
    let bytes = text.as_bytes();
    let name = |b: u8| b.is_ascii_alphanumeric();
    for at in 1..bytes.len().saturating_sub(2) {
        if bytes[at] == b'_' && bytes[at + 1] == b'_' && name(bytes[at - 1]) && name(bytes[at + 2])
        {
            return Some(word_at(text, at));
        }
    }
    None
}

fn word_at(text: &str, at: usize) -> String {
    let ok = |c: char| c.is_alphanumeric() || c == '_' || c == '$' || c == '.';
    let start = text[..at].rfind(|c: char| !ok(c)).map_or(0, |i| i + 1);
    let end = text[at..]
        .find(|c: char| !ok(c))
        .map_or(text.len(), |i| at + i);
    text[start..end].chars().take(80).collect()
}

/// O7, places: a `file` label of the report that names no file of the project.
pub fn foreign_file(report: &serde_json::Value, project: &Project) -> Option<String> {
    let mut labels = Vec::new();
    collect_files(report, &mut labels);
    for label in labels {
        for part in label.split(['[', ']']) {
            let file = part.split("::").next().unwrap_or("");
            if file.is_empty() {
                continue;
            }
            let base = file.rsplit('/').next().unwrap_or(file);
            if !project.files.iter().any(|(path, _)| path == base) {
                return Some(label);
            }
        }
    }
    None
}

fn collect_files(value: &serde_json::Value, out: &mut Vec<String>) {
    match value {
        serde_json::Value::Object(map) => {
            for (key, inner) in map {
                match inner.as_str() {
                    Some(text) if key == "file" => out.push(text.to_string()),
                    _ => collect_files(inner, out),
                }
            }
        }
        serde_json::Value::Array(list) => list.iter().for_each(|inner| collect_files(inner, out)),
        _ => {}
    }
}

/// The text report of the native engine (no `--json`), and the command.
pub fn run_text(cfg: &Config, dir: &Path, project: &Project) -> (String, String) {
    write_files(dir, &project.files);
    let timeout = cfg.timeout.to_string();
    // The whole path of the entry: a label that is cut at a `/` shows only then.
    let entry = dir.join("main.tal").to_string_lossy().to_string();
    let args = [
        "check",
        entry.as_str(),
        "--engine",
        "native",
        "--workers",
        "1",
        "--timeout",
        timeout.as_str(),
    ];
    let cli = talia(dir, &args, run_limit());
    (
        format!("{}\n{}", cli.stdout, cli.stderr),
        format!("{} {}", talia_bin(), args.join(" ")),
    )
}

/// O7, places in a text report: a place whose brackets do not close (a cut
/// label, `main.tal::os]::cs]:16`), or that names no file of the project.
pub fn bad_place(text: &str, project: &Project) -> Option<String> {
    for token in text.split_whitespace() {
        if !token.contains(".tal") {
            continue;
        }
        let token = token.trim_matches(|c| c == '(' || c == ')' || c == ',' || c == ':');
        let open = token.matches('[').count();
        let close = token.matches(']').count();
        if open != close {
            return Some(token.to_string());
        }
        for part in token.split(['[', ']']) {
            let file = part.split("::").next().unwrap_or("");
            let file = file.split(':').next().unwrap_or("");
            if !file.ends_with(".tal") {
                continue;
            }
            let base = file.rsplit('/').next().unwrap_or(file);
            if !project.files.iter().any(|(path, _)| path == base) {
                return Some(token.to_string());
            }
        }
    }
    None
}
