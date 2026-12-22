//! Shared plumbing: configuration, CLI runs, report parsing, findings and the
//! parallel seed loop.

use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        Mutex, Once,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use crate::generated::printer::SourceFile;

// ----- configuration -----

#[derive(Clone)]
pub struct Config {
    pub test: &'static str,
    pub seeds: Range<u64>,
    pub budget: Duration,
    pub out: PathBuf,
    pub work: PathBuf,
    pub jobs: usize,
    pub minimize: bool,
    pub minimize_budget: Duration,
    pub timeout: u64,
    pub length: usize,
    pub apalache_every: u64,
    pub engines: Vec<String>,
    /// Seeds of the range that the time budget left out (`for_each_seed`). A cut run fails in `finish`: a run on a
    /// part of its seeds must not pass as the whole.
    pub cut: std::sync::Arc<AtomicU64>,
    pub mutants: usize,
}

/// The temporary folder of the test binary. Another crate that includes this file (tools/talia-fuzz) has none.
fn target_tmpdir() -> &'static str {
    option_env!("CARGO_TARGET_TMPDIR").unwrap_or("target/tmp")
}

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(default)
}

pub fn parse_seeds(text: &str) -> Range<u64> {
    let text = text.trim();
    if let Some((a, b)) = text.split_once("..=") {
        let a: u64 = a.parse().expect("TALIA_GEN_SEEDS start");
        let b: u64 = b.parse().expect("TALIA_GEN_SEEDS end");
        return a..b + 1;
    }
    if let Some((a, b)) = text.split_once("..") {
        return a.parse().expect("TALIA_GEN_SEEDS start")..b.parse().expect("TALIA_GEN_SEEDS end");
    }
    let n: u64 = text.parse().expect("TALIA_GEN_SEEDS: a..b, a..=b or n");
    n..n + 1
}

impl Config {
    pub fn from_env(test: &'static str, default_jobs: usize) -> Config {
        let seeds = std::env::var("TALIA_GEN_SEEDS")
            .map(|s| parse_seeds(&s))
            .unwrap_or(0..20);
        let root = std::env::var("TALIA_GEN_OUT")
            .map(PathBuf::from)
            .unwrap_or_else(|_| Path::new(target_tmpdir()).join("generated"));
        let out = root.join(test);
        let work = Path::new(target_tmpdir()).join("generated-work").join(test);
        let _ = fs::remove_dir_all(&out);
        let _ = fs::remove_dir_all(&work);
        fs::create_dir_all(&out).unwrap();
        fs::create_dir_all(&work).unwrap();
        let cores = std::thread::available_parallelism().map_or(4, |n| n.get());
        Config {
            test,
            seeds,
            budget: Duration::from_secs(env_u64("TALIA_GEN_BUDGET", 600)),
            cut: std::sync::Arc::new(AtomicU64::new(0)),
            out,
            work,
            jobs: env_u64("TALIA_GEN_JOBS", default_jobs.min(cores) as u64).max(1) as usize,
            minimize: env_u64("TALIA_GEN_MINIMIZE", 1) == 1,
            minimize_budget: Duration::from_secs(env_u64("TALIA_GEN_MINIMIZE_SECS", 120)),
            timeout: env_u64("TALIA_GEN_TIMEOUT", 60),
            length: env_u64("TALIA_GEN_LENGTH", 3) as usize,
            apalache_every: env_u64("TALIA_GEN_APALACHE_EVERY", 1).max(1),
            engines: std::env::var("TALIA_GEN_ENGINES")
                .unwrap_or_else(|_| "tlc,symbolic,apalache".into())
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect(),
            mutants: env_u64("TALIA_GEN_MUTANTS", 20) as usize,
        }
    }

    pub fn describe(&self) -> String {
        format!(
            "seeds {}..{}, budget {}s, {} workers, out {}",
            self.seeds.start,
            self.seeds.end,
            self.budget.as_secs(),
            self.jobs,
            self.out.display()
        )
    }
}

// ----- running seeds in parallel -----

#[derive(Default)]
pub struct Stats {
    counters: Mutex<BTreeMap<String, u64>>,
}

impl Stats {
    pub fn add(&self, name: &str, n: u64) {
        *self
            .counters
            .lock()
            .unwrap()
            .entry(name.to_string())
            .or_default() += n;
    }
    pub fn render(&self) -> String {
        self.counters
            .lock()
            .unwrap()
            .iter()
            .map(|(k, v)| format!("  {k}: {v}"))
            .collect::<Vec<_>>()
            .join("\n")
    }
}

/// Runs `each(seed)` over the seed range on `cfg.jobs` threads until the
/// range or the time budget runs out. Returns the number of seeds run.
pub fn for_each_seed(cfg: &Config, each: impl Fn(u64) + Sync) -> u64 {
    let next = AtomicU64::new(cfg.seeds.start);
    let done = AtomicU64::new(0);
    let start = Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..cfg.jobs {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(scope, || {
                    loop {
                        if start.elapsed() > cfg.budget {
                            break;
                        }
                        let seed = next.fetch_add(1, Ordering::SeqCst);
                        if seed >= cfg.seeds.end {
                            break;
                        }
                        each(seed);
                        done.fetch_add(1, Ordering::SeqCst);
                    }
                })
                .unwrap();
        }
    });
    let ran = done.load(Ordering::SeqCst);
    let asked = cfg.seeds.end.saturating_sub(cfg.seeds.start);
    if ran < asked {
        cfg.cut.fetch_add(asked - ran, Ordering::SeqCst);
    }
    ran
}

// ----- files -----

static DIR_ID: AtomicUsize = AtomicUsize::new(0);

pub fn write_files(dir: &Path, files: &[(String, String)]) {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).unwrap();
    for (path, text) in files {
        let full = dir.join(path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(full, text).unwrap();
    }
}

// ----- panics in this process -----

thread_local! {
    static LAST_PANIC: RefCell<Option<String>> = const { RefCell::new(None) };
    static QUIET: RefCell<bool> = const { RefCell::new(false) };
}

/// The first panic since the last `catch`, from any thread. Only meaningful in
/// the fuzz worker, which runs one case at a time: a panic in a thread the
/// compiler spawns reaches the caller as "a scoped thread panicked", and this
/// keeps the original location.
static FIRST_PANIC: Mutex<Option<String>> = Mutex::new(None);
static SINGLE_CASE: AtomicBool = AtomicBool::new(false);

pub fn single_case_mode() {
    SINGLE_CASE.store(true, Ordering::SeqCst);
}

/// Installs a panic hook that records the location and message of a panic,
/// and stays silent while `catch` runs.
pub fn install_panic_hook() {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let default = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let message = info
                .payload()
                .downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| info.payload().downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "panic".into());
            let location = info
                .location()
                .map(|l| format!("{}:{}:{}", l.file(), l.line(), l.column()))
                .unwrap_or_default();
            let text = format!("panicked at {location}: {message}");
            if let Ok(mut first) = FIRST_PANIC.try_lock()
                && first.is_none()
            {
                *first = Some(text.clone());
            }
            LAST_PANIC.with(|p| *p.borrow_mut() = Some(text));
            if !QUIET.with(|q| *q.borrow()) && !SINGLE_CASE.load(Ordering::SeqCst) {
                default(info);
            }
        }));
    });
}

/// Runs `f`, turning a panic into `Err("panicked at file:line:col: message")`.
pub fn catch<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    install_panic_hook();
    QUIET.with(|q| *q.borrow_mut() = true);
    LAST_PANIC.with(|p| *p.borrow_mut() = None);
    let single = SINGLE_CASE.load(Ordering::SeqCst);
    if single {
        *FIRST_PANIC.lock().unwrap() = None;
    }
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    QUIET.with(|q| *q.borrow_mut() = false);
    result.map_err(|payload| {
        let first = if single {
            FIRST_PANIC.lock().unwrap().take()
        } else {
            None
        };
        first
            .or_else(|| LAST_PANIC.with(|p| p.borrow_mut().take()))
            .unwrap_or_else(|| {
                let message = payload
                    .downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| payload.downcast_ref::<String>().cloned())
                    .unwrap_or_else(|| "panic in another thread".into());
                format!("panicked at <unknown>: {message}")
            })
    })
}

// ----- formatting generated sources -----

pub enum FmtIssue {
    Refused(String),
    NotIdempotent,
    Panicked(String),
}

/// Formats every file with `talia fmt`'s code path. Files `fmt` cannot handle
/// stay as printed; the issue is returned.
pub fn format_files(files: Vec<SourceFile>) -> (Vec<(String, String)>, Vec<(String, FmtIssue)>) {
    let mut out = Vec::new();
    let mut issues = Vec::new();
    for f in files {
        match catch(|| talia::format::format_checked(&f.path, &f.text)) {
            Ok(Ok(formatted)) => {
                match catch(|| talia::format::format_checked(&f.path, &formatted)) {
                    Ok(Ok(again)) if again == formatted => {}
                    Ok(_) => issues.push((f.path.clone(), FmtIssue::NotIdempotent)),
                    Err(panic) => issues.push((f.path.clone(), FmtIssue::Panicked(panic))),
                }
                out.push((f.path, formatted));
            }
            Ok(Err(error)) => {
                issues.push((f.path.clone(), FmtIssue::Refused(error.to_string())));
                out.push((f.path, f.text));
            }
            Err(panic) => {
                issues.push((f.path.clone(), FmtIssue::Panicked(panic)));
                out.push((f.path, f.text));
            }
        }
    }
    (out, issues)
}

// ----- running the CLI -----

pub struct CliRun {
    pub code: Option<i32>,
    pub timed_out: bool,
    pub stdout: String,
    pub stderr: String,
}

/// The talia binary that the tests run: the one of this build, or the file
/// that `TALIA_GEN_BIN` names (an older build, for the self-check of an oracle).
pub fn talia_bin() -> &'static str {
    static BIN: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    BIN.get_or_init(|| {
        std::env::var("TALIA_GEN_BIN").unwrap_or_else(|_| {
            option_env!("CARGO_BIN_EXE_talia")
                .unwrap_or("talia")
                .to_string()
        })
    })
}

/// Stops a talia run at its limit. SIGTERM first: talia then stops its TLC or
/// Apalache child and removes its temporary files. A SIGKILL alone leaves the
/// child running where the OS does not end it with talia (macOS). SIGKILL after
/// 5 s.
fn stop(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        // SAFETY: this signals the spawned talia process only.
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) };
        let deadline = Instant::now() + Duration::from_secs(5);
        while Instant::now() < deadline {
            if child.try_wait().ok().flatten().is_some() {
                return;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// Runs `talia <args>` in `dir`, stopped after `limit`.
pub fn talia(dir: &Path, args: &[&str], limit: Duration) -> CliRun {
    let id = DIR_ID.fetch_add(1, Ordering::SeqCst);
    let out_path = dir.join(format!(".stdout-{id}"));
    let err_path = dir.join(format!(".stderr-{id}"));
    let start = Instant::now();
    let mut child = Command::new(talia_bin())
        .args(args)
        .current_dir(dir)
        .env("RUST_BACKTRACE", "0")
        .stdin(Stdio::null())
        .stdout(fs::File::create(&out_path).unwrap())
        .stderr(fs::File::create(&err_path).unwrap())
        .spawn()
        .expect("spawn talia");
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break Some(status);
        }
        if start.elapsed() > limit {
            stop(&mut child);
            timed_out = true;
            break None;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let stdout = fs::read_to_string(&out_path).unwrap_or_default();
    let stderr = fs::read_to_string(&err_path).unwrap_or_default();
    let _ = fs::remove_file(&out_path);
    let _ = fs::remove_file(&err_path);
    CliRun {
        code: status.and_then(|s| s.code()),
        timed_out,
        stdout,
        stderr,
    }
}

#[derive(Clone, Debug)]
pub struct Job {
    pub property: String,
    pub scenario: String,
    pub spec: String,
    pub actual: String,
    pub states: Option<u64>,
    pub steps: Option<usize>,
    pub error: Option<String>,
    pub engine: String,
}

impl Job {
    /// A job that the clock stopped: its verdict and its counts depend on the speed of the run, so two runs of the
    /// same model are not comparable (a limit of the test, not a finding).
    pub fn stopped_by_clock(&self) -> bool {
        self.actual == "Timeout"
            || self.error.as_deref().is_some_and(|e| {
                e.contains("stopped at the timeout")
                    || e.contains("timed out")
                    || e.contains("memory limit")
            })
    }

    pub fn key(&self, unrename: bool) -> (String, String, String) {
        let f = |s: &str| {
            if unrename {
                crate::generated::printer::unrenamed(s)
            } else {
                s.to_string()
            }
        };
        (f(&self.property), f(&self.scenario), f(&self.spec))
    }
}

pub enum Outcome {
    /// A panic, a stack overflow, a signal or an unreadable report.
    Crash(String),
    Hang,
    Rejected(String),
    Report(Vec<Job>, serde_json::Value),
}

impl Outcome {
    pub fn label(&self) -> String {
        match self {
            Outcome::Crash(s) => format!("crash: {s}"),
            Outcome::Hang => "hang".into(),
            Outcome::Rejected(m) => format!("rejected: {m}"),
            Outcome::Report(jobs, _) => format!("accepted, {} jobs", jobs.len()),
        }
    }
}

pub fn panic_signature(text: &str) -> Option<String> {
    let lines: Vec<&str> = text.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        if let Some(rest) = line.split("panicked at ").nth(1) {
            let location = rest.trim_end_matches(':').trim();
            let message = if location.contains(": ") {
                String::new()
            } else {
                lines
                    .get(i + 1)
                    .map(|l| l.trim().to_string())
                    .unwrap_or_default()
            };
            let mut sig = format!("panic at {location}");
            if !message.is_empty() {
                sig.push_str(": ");
                sig.push_str(&message.chars().take(140).collect::<String>());
            }
            return Some(sig);
        }
        if line.contains("has overflowed its stack") {
            return Some("stack overflow".into());
        }
    }
    None
}

/// The notes that Talia prints before the result (`memory:`, `optimize:`, `profile:`) are not the reason of a
/// rejection. The reason is the first line that names a place (`file:line:column:`), else the first line that is
/// not a note.
pub fn rejection_reason(stderr: &str) -> String {
    let note = |l: &str| {
        let l = l.trim();
        l.is_empty()
            || l.starts_with("warning")
            || l.starts_with("help")
            || l.starts_with("memory:")
            || l.starts_with("optimize:")
            || l.starts_with("profile:")
    };
    let placed = |l: &str| {
        let mut parts = l.splitn(4, ':');
        let (file, line, column) = (parts.next(), parts.next(), parts.next());
        matches!((file, line, column), (Some(f), Some(l), Some(c))
            if f.ends_with(".tal") && l.trim().parse::<u32>().is_ok() && c.trim().parse::<u32>().is_ok())
    };
    stderr
        .lines()
        .find(|l| !note(l) && placed(l))
        .or_else(|| stderr.lines().find(|l| !note(l)))
        .unwrap_or("")
        .trim()
        .to_string()
}

#[test]
fn a_rejection_reason_skips_the_notes() {
    let stderr = "memory: no --memory-limit given; disk use of the native search starts at 1.0 GiB (75% of RAM)\noptimize: x = y\ngen_lib.tal:3:37: unknown name n\n";
    assert_eq!(rejection_reason(stderr), "gen_lib.tal:3:37: unknown name n");
    assert_eq!(
        rejection_reason("memory: m\nsomething bad\n"),
        "something bad"
    );
    assert_eq!(rejection_reason(""), "");
}

pub fn classify(run: &CliRun) -> Outcome {
    if run.timed_out {
        return Outcome::Hang;
    }
    let all = format!("{}\n{}", run.stderr, run.stdout);
    if let Some(sig) = panic_signature(&all) {
        return Outcome::Crash(sig);
    }
    match run.code {
        None => return Outcome::Crash("killed by a signal".into()),
        Some(101) => return Outcome::Crash("exit 101".into()),
        // An internal error that Talia caught and reported (`panic_net::INTERNAL_ERROR_EXIT`): a crash too.
        Some(70) => return Outcome::Crash("exit 70 (internal error)".into()),
        Some(2) => {
            let message = rejection_reason(&run.stderr);
            return Outcome::Rejected(message);
        }
        _ => {}
    }
    match serde_json::from_str::<serde_json::Value>(&run.stdout) {
        Ok(report) => {
            let jobs = report["jobs"]
                .as_array()
                .map(|jobs| jobs.iter().map(parse_job).collect())
                .unwrap_or_default();
            Outcome::Report(jobs, report)
        }
        Err(error) => Outcome::Crash(format!(
            "unreadable report (exit {:?}): {error}: {}",
            run.code,
            run.stderr.lines().next().unwrap_or("")
        )),
    }
}

fn parse_job(job: &serde_json::Value) -> Job {
    let s = |key: &str| job[key].as_str().unwrap_or("").to_string();
    Job {
        property: s("property"),
        scenario: s("scenario"),
        spec: s("spec"),
        actual: s("actual"),
        states: job["states"].as_u64(),
        steps: job["trace"]["steps"].as_array().map(|a| a.len()),
        error: job["error"].as_str().map(str::to_string),
        engine: s("engine"),
    }
}

/// A rejection or job error that is an internal compiler error, not a
/// diagnostic about the model.
pub fn internal(message: &str) -> bool {
    let lower = message.to_lowercase();
    [
        "internal error",
        "translation invariant",
        "entered unreachable code",
        "not yet implemented",
        "span: span {",
        "expr { kind",
    ]
    .iter()
    .any(|needle| lower.contains(&needle.to_lowercase()))
}

/// A message with locations, numbers and renamed suffixes removed, so the
/// same failure on two seeds gives the same signature.
pub fn normalize(message: &str) -> String {
    let mut text = String::new();
    for word in message.split_whitespace() {
        // Drop `file.tal:12:3:` locations.
        if word.contains(".tal:") {
            text.push_str("<loc> ");
            continue;
        }
        text.push_str(word);
        text.push(' ');
    }
    let text = text.replace("_rn", "").replace("Rn", "");
    let mut out = String::new();
    let mut last_digit = false;
    for c in text.chars() {
        if c.is_ascii_digit() {
            if !last_digit {
                out.push('N');
            }
            last_digit = true;
        } else {
            out.push(c);
            last_digit = false;
        }
    }
    // Generated names say what was not found: `cN` is a constant, `fN` or
    // `with_one_N` a fn, and so on.
    let words: Vec<&str> = out.split(' ').collect();
    let mut grouped: Vec<String> = Vec::new();
    for (i, word) in words.iter().enumerate() {
        let after_unknown =
            i >= 2 && words[i - 2] == "unknown" && matches!(words[i - 1], "name" | "state");
        let generated = word.ends_with('N')
            && word.len() > 1
            && word[..word.len() - 1]
                .chars()
                .all(|c| c.is_ascii_lowercase() || c == '_');
        if after_unknown && generated {
            grouped.push(
                match &word[..word.len() - 1] {
                    "c" => "<const>",
                    "k" => "<param>",
                    "v" => "<state>",
                    "d" => "<derived>",
                    _ => "<fn>",
                }
                .to_string(),
            );
        } else {
            grouped.push(word.to_string());
        }
    }
    grouped.join(" ").trim().chars().take(200).collect()
}

// ----- findings -----

pub struct Finding {
    pub seed: u64,
    pub form: String,
    pub signature: String,
    pub detail: String,
    pub files: Vec<(String, String)>,
    pub base: Vec<(String, String)>,
    pub command: String,
    /// Test-specific data for minimization (engine, property, scenario).
    pub extra: Vec<String>,
}

#[derive(Default)]
pub struct Findings {
    list: Mutex<Vec<Finding>>,
}

pub struct Group {
    pub signature: String,
    pub count: usize,
    pub seeds: Vec<u64>,
    pub first: usize,
}

impl Findings {
    pub fn add(&self, cfg: &Config, finding: Finding) {
        let mut list = self.list.lock().unwrap();
        let index = list.len();
        let dir = cfg.out.join(format!(
            "{index:04}-seed{}-{}",
            finding.seed,
            finding.form.replace('+', "_")
        ));
        write_files(&dir.join("form"), &finding.files);
        if !finding.base.is_empty() {
            write_files(&dir.join("base"), &finding.base);
        }
        fs::write(
            dir.join("finding.txt"),
            format!(
                "test: {}\nseed: {}\nform: {}\nsignature: {}\ncommand: {}\nreproduce: TALIA_GEN_SEEDS={} cargo test --release --test generated {} -- --ignored --nocapture\n\n{}\n",
                cfg.test,
                finding.seed,
                finding.form,
                finding.signature,
                finding.command,
                finding.seed,
                cfg.test,
                finding.detail
            ),
        )
        .unwrap();
        eprintln!(
            "FINDING {} seed {} form {}: {} ({})",
            cfg.test,
            finding.seed,
            finding.form,
            finding.signature,
            dir.display()
        );
        list.push(finding);
    }

    pub fn len(&self) -> usize {
        self.list.lock().unwrap().len()
    }

    pub fn groups(&self) -> Vec<Group> {
        let list = self.list.lock().unwrap();
        let mut groups: Vec<Group> = Vec::new();
        for (i, f) in list.iter().enumerate() {
            match groups.iter_mut().find(|g| g.signature == f.signature) {
                Some(g) => {
                    g.count += 1;
                    if !g.seeds.contains(&f.seed) {
                        g.seeds.push(f.seed);
                    }
                }
                None => groups.push(Group {
                    signature: f.signature.clone(),
                    count: 1,
                    seeds: vec![f.seed],
                    first: i,
                }),
            }
        }
        groups
    }

    pub fn with<T>(&self, index: usize, f: impl FnOnce(&Finding) -> T) -> T {
        f(&self.list.lock().unwrap()[index])
    }
}

pub fn show_files(files: &[(String, String)]) -> String {
    let mut text = String::new();
    for (path, body) in files {
        text.push_str(&format!("----- {path}\n{body}"));
    }
    text
}

/// Prints the summary, minimizes the first finding of each signature (in
/// parallel), writes `summary.txt`, and fails the test when anything was found.
pub fn finish(
    cfg: &Config,
    stats: &Stats,
    findings: &Findings,
    started: Instant,
    minimize: &(dyn Fn(usize) -> Option<(Vec<(String, String)>, String)> + Sync),
) {
    let groups = findings.groups();
    let elapsed = started.elapsed().as_secs_f64();
    let dirs: Vec<String> = groups
        .iter()
        .map(|group| {
            findings.with(group.first, |f| {
                format!(
                    "{:04}-seed{}-{}",
                    group.first,
                    f.seed,
                    f.form.replace('+', "_")
                )
            })
        })
        .collect();
    let minimized: Vec<Mutex<Option<(Vec<(String, String)>, String)>>> =
        groups.iter().map(|_| Mutex::new(None)).collect();
    if cfg.minimize {
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..cfg.jobs.min(groups.len()) {
                std::thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn_scoped(scope, || {
                        loop {
                            let n = next.fetch_add(1, Ordering::SeqCst);
                            if n >= groups.len() {
                                break;
                            }
                            *minimized[n].lock().unwrap() = minimize(groups[n].first);
                        }
                    })
                    .unwrap();
            }
        });
    }
    let cut = cfg.cut.load(Ordering::SeqCst);
    let asked = cfg.seeds.end.saturating_sub(cfg.seeds.start);
    let mut summary = format!(
        "{}: {} ({elapsed:.1}s before minimization)\n{}\nfindings: {} in {} signatures\n{}",
        cfg.test,
        cfg.describe(),
        stats.render(),
        findings.len(),
        groups.len(),
        if cut > 0 {
            format!(
                "CUT: the budget of {}s stopped the run: {cut} of {asked} seeds not run\n",
                cfg.budget.as_secs()
            )
        } else {
            String::new()
        }
    );
    eprintln!("\n===== {summary}");
    for (n, group) in groups.iter().enumerate() {
        let (seed, form) = findings.with(group.first, |f| (f.seed, f.form.clone()));
        let line = format!(
            "\n[{n}] {} finding(s) on seeds {:?}: {}\n    first: seed {seed}, form {form}, {}\n",
            group.count,
            &group.seeds[..group.seeds.len().min(12)],
            group.signature,
            cfg.out.join(&dirs[n]).display()
        );
        summary.push_str(&line);
        eprint!("{line}");
        match minimized[n].lock().unwrap().take() {
            Some((files, note)) => {
                let target = cfg.out.join(&dirs[n]).join("minimized");
                write_files(&target, &files);
                fs::write(target.join("note.txt"), &note).unwrap();
                let text = format!("    minimized ({note}):\n{}", indent(&show_files(&files)));
                summary.push_str(&text);
                eprint!("{text}");
            }
            None => findings.with(group.first, |f| {
                let text = indent(&show_files(&f.files));
                summary.push_str(&text);
                eprint!("{text}");
            }),
        }
    }
    fs::write(cfg.out.join("summary.txt"), &summary).unwrap();
    let total = findings.len();
    assert!(
        cut == 0 || total > 0,
        "{}: CUT: the budget of {}s stopped the run: {cut} of {asked} seeds not run (raise TALIA_GEN_BUDGET or ask for fewer seeds); see {}",
        cfg.test,
        cfg.budget.as_secs(),
        cfg.out.join("summary.txt").display()
    );
    assert_eq!(
        total,
        0,
        "{}: {total} findings in {} signatures{}; see {}",
        cfg.test,
        groups.len(),
        if cut > 0 {
            format!(", and {cut} of {asked} seeds not run (CUT by the budget)")
        } else {
            String::new()
        },
        cfg.out.join("summary.txt").display()
    );
}

pub fn indent(text: &str) -> String {
    text.lines()
        .map(|l| format!("    {l}\n"))
        .collect::<String>()
}
