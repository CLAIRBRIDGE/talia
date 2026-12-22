use std::{
    collections::BTreeMap,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, AtomicUsize, Ordering},
    time::{Duration, Instant},
};

use serde_json::Value;

use crate::support;

mod offline;
mod tool_lean;

pub(crate) fn ref_bin() -> Option<PathBuf> {
    std::env::var_os("TALIA_REF_BIN")
        .map(PathBuf::from)
        .filter(|path| path.is_file())
}

pub(crate) fn reference_for(test: &str) -> Option<PathBuf> {
    let bin = ref_bin();
    if support::skip_without(
        "Lean reference talia-ref (TALIA_REF_BIN)",
        bin.is_some(),
        test,
    ) {
        return None;
    }
    bin
}

pub(crate) struct Ran {
    pub stdout: String,
    pub stderr: String,
    pub success: bool,
    pub code: Option<i32>,
    pub timed_out: bool,
}

pub(crate) fn run(command: &mut Command, limit: Duration) -> Ran {
    run_limited(command, limit, None)
}

pub(crate) fn run_cpu_limited(command: &mut Command, cpu: Duration) -> Ran {
    run_limited(command, cpu * 8, Some(cpu))
}

fn cpu_time(pid: u32) -> Option<Duration> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let rest = stat.rsplit_once(')')?.1;
    let mut fields = rest.split_whitespace();
    let user: u64 = fields.nth(11)?.parse().ok()?;
    let system: u64 = fields.next()?.parse().ok()?;
    Some(Duration::from_millis((user + system) * 10))
}

fn run_limited(command: &mut Command, limit: Duration, cpu_limit: Option<Duration>) -> Ran {
    let mut child = match command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(error) => {
            return Ran {
                stdout: String::new(),
                stderr: format!("cannot start: {error}"),
                success: false,
                code: None,
                timed_out: false,
            };
        }
    };
    let mut out = child.stdout.take().unwrap();
    let mut err = child.stderr.take().unwrap();
    let reader = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = out.read_to_string(&mut text);
        text
    });
    let err_reader = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = err.read_to_string(&mut text);
        text
    });
    let began = Instant::now();
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if began.elapsed() > limit
            || cpu_limit.is_some_and(|cpu| cpu_time(child.id()).is_some_and(|used| used > cpu))
        {
            let _ = child.kill();
            timed_out = true;
            break child.wait().unwrap();
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    Ran {
        stdout: reader.join().unwrap_or_default(),
        stderr: err_reader.join().unwrap_or_default(),
        success: status.success(),
        code: status.code(),
        timed_out,
    }
}

fn certificate_output() -> PathBuf {
    std::env::var_os("TMPDIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("target"))
        .join("certificate")
}

pub(crate) fn out_folder(name: &str) -> PathBuf {
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let base = certificate_output();
    let folder = base.join(format!(
        "{name}-{}-{}",
        std::process::id(),
        SERIAL.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

#[derive(Default)]
pub(crate) struct RefRun {
    pub states: Option<u64>,
    pub jobs: BTreeMap<String, (String, Vec<String>)>,
    pub pairs: BTreeMap<(String, String), BTreeMap<String, (String, Vec<String>)>>,
    pub all: Option<String>,
    pub failed: Option<String>,
}

pub(crate) fn run_reference(bin: &Path, entry: &Path) -> RefRun {
    let ran = run_cpu_limited(Command::new(bin).arg(entry), Duration::from_secs(120));
    let mut out = RefRun::default();
    if ran.timed_out || !ran.success {
        out.failed = Some(if ran.timed_out {
            "the time limit (120 s of CPU time)".into()
        } else {
            format!("exit with an error: {}", ran.stderr.trim())
        });
        return out;
    }
    let mut pair: Option<(String, String)> = None;
    for line in ran.stdout.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        match parts.as_slice() {
            ["pair", spec, scenario] => pair = Some((spec.to_string(), scenario.to_string())),
            ["states", count] => out.states = count.parse().ok(),
            ["all", reason] => out.all = Some(reason.to_string()),
            ["job", name, verdict, rest @ ..] => {
                let indexes: Vec<String> = rest
                    .first()
                    .map(|text| {
                        text.split(", ")
                            .filter(|index| !index.is_empty())
                            .map(str::to_string)
                            .collect()
                    })
                    .unwrap_or_default();
                if let Some(pair) = &pair {
                    out.pairs
                        .entry(pair.clone())
                        .or_default()
                        .insert(name.to_string(), (verdict.to_string(), indexes.clone()));
                }
                out.jobs
                    .insert(name.to_string(), (verdict.to_string(), indexes));
            }
            _ => {}
        }
    }
    out
}

pub(crate) fn talia_report(entry: &Path) -> Result<Value, String> {
    talia_report_with(entry, &["--engine", "native", "--workers", "1"])
}

pub(crate) fn talia_report_with(entry: &Path, engine: &[&str]) -> Result<Value, String> {
    let ran = run(
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", "--json"])
            .args(engine)
            .args(["--timeout", "120"])
            .arg(entry),
        Duration::from_secs(180),
    );
    if ran.timed_out {
        return Err("talia: the time limit (180 s)".into());
    }
    serde_json::from_str::<Value>(&ran.stdout)
        .ok()
        .filter(|report| report["jobs"].is_array())
        .ok_or_else(|| {
            let text = format!("{}{}", ran.stdout, ran.stderr);
            format!("talia gives no report: {}", first_line(&text))
        })
}

fn first_line(text: &str) -> String {
    text.lines()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("")
        .chars()
        .take(120)
        .collect()
}

pub(crate) struct TraceLine {
    pub ordinal: usize,
    pub job: String,
    pub actual: String,
    pub engine: String,
    pub answer: String,
    pub class: Option<String>,
}

pub(crate) const TRACE_FORMAT: &str = "format\ttalia-ref-trace\t2";

pub(crate) fn trace_lines(ran: &Ran) -> Result<Vec<TraceLine>, String> {
    if ran.timed_out || ran.code != Some(0) {
        return Err(format!(
            "talia-ref --trace gives no result (exit {:?}{}): {}{}",
            ran.code,
            if ran.timed_out {
                ", the time limit"
            } else {
                ""
            },
            ran.stdout.trim(),
            ran.stderr.trim()
        ));
    }
    let mut out = ran.stdout.lines();
    if out.next() != Some(TRACE_FORMAT) {
        return Err(format!("no line {TRACE_FORMAT:?}: {}", ran.stdout));
    }
    let mut lines = Vec::new();
    for line in out {
        let fields: Vec<&str> = line.split('\t').collect();
        let ["trace", ordinal, job, actual, engine, rest @ ..] = fields.as_slice() else {
            return Err(format!("a line that is not of the format: {line:?}"));
        };
        let Ok(ordinal) = ordinal.parse::<usize>() else {
            return Err(format!("a line with no ordinal: {line:?}"));
        };
        let (answer, class) = match rest {
            ["accepted"] => ("accepted".to_string(), None),
            ["rejected", why] => (format!("rejected({why})"), None),
            ["error", why] => (format!("error({why})"), None),
            ["out", class, why] => (format!("out({class}: {why})"), Some(class.to_string())),
            _ => return Err(format!("a line that is not of the format: {line:?}")),
        };
        lines.push(TraceLine {
            ordinal,
            job: job.to_string(),
            actual: actual.to_string(),
            engine: engine.to_string(),
            answer,
            class,
        });
    }
    Ok(lines)
}

pub(crate) fn run_trace_check(bin: &Path, entry: &Path, report: &Path) -> Ran {
    run_cpu_limited(
        Command::new(bin).arg("--trace").arg(entry).arg(report),
        Duration::from_secs(120),
    )
}

pub(crate) fn check_traces(
    bin: &Path,
    entry: &Path,
    report: &Path,
) -> Result<Vec<TraceLine>, String> {
    trace_lines(&run_trace_check(bin, entry, report))
}

pub(crate) fn strip_index(property: &str) -> (String, Option<String>) {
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

pub(crate) fn models_with_expect(folders: &[&str]) -> Vec<PathBuf> {
    fn walk(path: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(path) else {
            return;
        };
        let mut entries: Vec<PathBuf> = entries.map(|entry| entry.unwrap().path()).collect();
        entries.sort();
        for entry in entries {
            if entry.is_dir() {
                walk(&entry, out);
            } else if entry
                .extension()
                .is_some_and(|extension| extension == "tal")
                && std::fs::read_to_string(&entry)
                    .is_ok_and(|text| !expected_names(&text).is_empty())
            {
                out.push(entry);
            }
        }
    }
    let mut out = Vec::new();
    for folder in folders {
        walk(Path::new(folder), &mut out);
    }
    out
}

pub(crate) fn expected_names(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let code = line.split('#').next().unwrap_or("");
        let words: Vec<&str> = code
            .split(|c: char| c.is_whitespace() || c == '{' || c == '}' || c == ',')
            .filter(|word| !word.is_empty())
            .collect();
        let mut at = 0;
        while at < words.len() {
            if words[at] == "expect"
                && words
                    .get(at + 1)
                    .is_some_and(|word| word.starts_with(char::is_uppercase))
                && words.get(at + 2) == Some(&"for")
            {
                let verdict = words[at + 1];
                let mut next = at + 3;
                while next < words.len()
                    && !matches!(words[next], "expect" | "fair" | "allow" | "check")
                {
                    out.insert(words[next].to_string(), verdict.to_string());
                    next += 1;
                }
                at = next;
            } else {
                at += 1;
            }
        }
    }
    out
}

pub(crate) fn parallel<T: Sync, R: Send>(
    items: &[T],
    threads: usize,
    work: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let mut slots: Vec<Option<R>> = (0..items.len()).map(|_| None).collect();
    let results = std::sync::Mutex::new(&mut slots);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    if at >= items.len() {
                        break;
                    }
                    let result = work(&items[at]);
                    results.lock().unwrap()[at] = Some(result);
                }
            });
        }
    });
    slots.into_iter().map(Option::unwrap).collect()
}

pub(crate) fn reason_of(verdict: &str) -> String {
    let inner = verdict
        .strip_prefix("refused(")
        .and_then(|text| text.strip_suffix(')'))
        .unwrap_or(verdict);
    let inner = inner.strip_prefix("refused: ").unwrap_or(inner);
    let words: Vec<&str> = inner.split(' ').collect();
    let mut out: Vec<&str> = Vec::new();
    let mut at = 0;
    while at < words.len() {
        let word = words[at];
        out.push(word);
        at += 1;
        let names = matches!(
            word,
            "state" | "const" | "of" | "action" | "named" | "to" | "call" | "for" | "inst"
        );
        let common = [
            "a", "an", "the", "its", "this", "each", "one", "no", "two", "built-in",
        ];
        if names && at < words.len() && !common.contains(&words[at]) {
            out.push("NAME");
            at += 1;
        }
    }
    let text = out.join(" ");
    let text = text
        .split([':', '('])
        .next()
        .unwrap_or(&text)
        .trim()
        .to_string();
    text.chars().take(100).collect()
}

#[test]
fn a_cpu_limit_counts_work_and_not_waiting() {
    let waited = run_cpu_limited(Command::new("sleep").arg("3"), Duration::from_secs(1));
    assert!(
        waited.success && !waited.timed_out,
        "waiting is no CPU time"
    );
    let looped = run_cpu_limited(
        Command::new("sh").args(["-c", "while :; do :; done"]),
        Duration::from_secs(1),
    );
    assert!(looped.timed_out, "a loop uses CPU time past the limit");
    let wall = run(Command::new("sleep").arg("3"), Duration::from_secs(1));
    assert!(wall.timed_out, "the wall-clock limit of `run` is unchanged");
}
