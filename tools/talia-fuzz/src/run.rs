use std::{
    fs,
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
    time::{Duration, Instant},
};

use crate::generated::harness::{CliRun, Outcome, classify};

#[derive(Clone, Debug)]
pub struct Limits {
    pub cpus: Option<String>,
    pub memory_limit_mb: u64,
    pub timeout_s: u64,
    pub cap_gb: u64,
    pub apalache_cap_gb: u64,
    pub deadline: Option<Instant>,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            cpus: None,
            memory_limit_mb: 2048,
            timeout_s: 60,
            cap_gb: 3,
            apalache_cap_gb: 5,
            deadline: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Binary {
    pub label: String,
    pub path: PathBuf,
}

pub const ENGINES: [&str; 4] = ["native", "tlc", "symbolic", "apalache"];

pub struct EngineRun {
    pub engine: String,
    pub binary: String,
    pub command: String,
    pub outcome: Outcome,
    pub killed: bool,
    pub cut: bool,
    pub seconds: f64,
    pub stderr: String,
}

fn engine_args(engine: &str, length: usize) -> Vec<String> {
    let text: &[&str] = match engine {
        "native" => &["--workers", "1"],
        "tlc" => &["--engine", "tlc", "--workers", "1"],
        "symbolic" => &["--engine", "symbolic"],
        "apalache" => &["--engine", "apalache"],
        other => panic!("unknown engine {other}"),
    };
    let mut args: Vec<String> = text.iter().map(|s| s.to_string()).collect();
    if matches!(engine, "symbolic" | "apalache") {
        args.extend(["--length".to_string(), length.to_string()]);
    }
    args
}

pub fn command_line(binary: &Binary, engine: &str, length: usize, limits: &Limits) -> Vec<String> {
    let mut words = command_start(binary, engine, limits);
    words.extend(engine_args(engine, length));
    words
}

fn inductive_line(binary: &Binary, engine: &str, name: &str, limits: &Limits) -> Vec<String> {
    let mut words = command_start(binary, engine, limits);
    words.extend(["--engine", engine, "--inductive", name].map(str::to_string));
    words
}

fn command_start(binary: &Binary, engine: &str, limits: &Limits) -> Vec<String> {
    let mut words: Vec<String> = Vec::new();
    let cap = if engine == "apalache" {
        limits.apalache_cap_gb
    } else {
        limits.cap_gb
    };
    if cap > 0 {
        words.extend(
            ["systemd-run", "--user", "--scope", "-q", "-p"]
                .iter()
                .map(|s| s.to_string()),
        );
        words.push(format!("MemoryMax={cap}G"));
        words.extend(["-p".to_string(), "MemorySwapMax=0".to_string()]);
    }
    if let Some(cpus) = &limits.cpus {
        words.extend(["taskset".to_string(), "-c".to_string(), cpus.clone()]);
    }
    words.push(binary.path.display().to_string());
    words.extend(
        ["check", "main.tal", "--json"]
            .iter()
            .map(|s| s.to_string()),
    );
    words.extend([
        "--memory-limit".to_string(),
        limits.memory_limit_mb.to_string(),
        "--timeout".to_string(),
        limits.timeout_s.to_string(),
    ]);
    words
}

static RUN_ID: AtomicUsize = AtomicUsize::new(0);

fn signal_group(child: &std::process::Child, signal: libc::c_int) {
    // SAFETY: the child is the leader of its own process group (`process_group(0)` at the spawn), so the
    // negative id signals the processes of that group (systemd-run, taskset, timeout and talia) and no other
    // process. Talia's tool children are in groups of their own and end by their death signal when talia ends.
    unsafe { libc::kill(-(child.id() as libc::pid_t), signal) };
}

fn stop(child: &mut std::process::Child) {
    signal_group(child, libc::SIGTERM);
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        if child.try_wait().ok().flatten().is_some() {
            signal_group(child, libc::SIGKILL);
            return;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    signal_group(child, libc::SIGKILL);
    let _ = child.wait();
}

pub struct Finished {
    pub code: Option<i32>,
    pub timed_out: bool,
    pub cut: bool,
    pub stdout: String,
    pub stderr: String,
    pub seconds: f64,
}

pub fn run_words(
    words: &[String],
    dir: &Path,
    remove_env: Option<&str>,
    outer: Duration,
    deadline: Option<Instant>,
) -> Finished {
    let start = Instant::now();
    let left = deadline.map_or(outer, |d| d.saturating_duration_since(start));
    let limit = outer.min(left);
    let mut finished = Finished {
        code: None,
        timed_out: false,
        cut: left.is_zero(),
        stdout: String::new(),
        stderr: String::new(),
        seconds: 0.0,
    };
    if finished.cut {
        return finished;
    }
    let id = RUN_ID.fetch_add(1, Ordering::SeqCst);
    let out_path = dir.join(format!(".stdout-{id}"));
    let err_path = dir.join(format!(".stderr-{id}"));
    let mut command = Command::new(&words[0]);
    command
        .args(&words[1..])
        .current_dir(dir)
        .env("RUST_BACKTRACE", "0")
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(fs::File::create(&out_path).expect("create stdout file"))
        .stderr(fs::File::create(&err_path).expect("create stderr file"));
    if let Some(name) = remove_env {
        command.env_remove(name);
    }
    let mut child = command
        .spawn()
        .unwrap_or_else(|e| panic!("spawn {}: {e}", words[0]));
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait for the child") {
            break Some(status);
        }
        if start.elapsed() > limit {
            stop(&mut child);
            finished.timed_out = true;
            finished.cut = left < outer;
            break None;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    finished.stdout = fs::read_to_string(&out_path).unwrap_or_default();
    finished.stderr = fs::read_to_string(&err_path).unwrap_or_default();
    let _ = fs::remove_file(&out_path);
    let _ = fs::remove_file(&err_path);
    finished.code = status.and_then(|s| s.code());
    finished.seconds = start.elapsed().as_secs_f64();
    finished
}

pub fn run_engine(
    binary: &Binary,
    dir: &Path,
    engine: &str,
    length: usize,
    limits: &Limits,
) -> EngineRun {
    let words = command_line(binary, engine, length, limits);
    run_command(binary, dir, engine, engine, words, limits)
}

pub fn run_inductive(
    binary: &Binary,
    dir: &Path,
    engine: &str,
    name: &str,
    limits: &Limits,
) -> EngineRun {
    let words = inductive_line(binary, engine, name, limits);
    let label = format!("{engine} inductive");
    run_command(binary, dir, engine, &label, words, limits)
}

fn run_command(
    binary: &Binary,
    dir: &Path,
    engine: &str,
    label: &str,
    words: Vec<String>,
    limits: &Limits,
) -> EngineRun {
    let outer = Duration::from_secs(limits.timeout_s * 2 + 30);
    let remove = (engine == "symbolic").then_some("TALIA_Z3");
    let done = run_words(&words, dir, remove, outer, limits.deadline);
    let killed = !done.timed_out && !done.cut && done.code.is_none();
    let run = CliRun {
        code: done.code,
        timed_out: done.timed_out || done.cut,
        stdout: done.stdout,
        stderr: done.stderr,
    };
    EngineRun {
        engine: label.to_string(),
        binary: binary.label.clone(),
        command: words.join(" "),
        outcome: classify(&run),
        killed,
        cut: done.cut,
        seconds: done.seconds,
        stderr: run.stderr,
    }
}

pub fn mem_available_gib() -> f64 {
    let text = fs::read_to_string("/proc/meminfo").unwrap_or_default();
    text.lines()
        .find_map(|line| line.strip_prefix("MemAvailable:"))
        .and_then(|rest| {
            rest.trim()
                .trim_end_matches("kB")
                .trim()
                .parse::<f64>()
                .ok()
        })
        .map_or(f64::MAX, |kb| kb / 1024.0 / 1024.0)
}

pub fn load_average() -> String {
    fs::read_to_string("/proc/loadavg")
        .ok()
        .and_then(|t| t.split(' ').next().map(str::to_string))
        .unwrap_or_else(|| "?".into())
}

pub fn write_model(dir: &Path, files: &[(String, String)]) {
    fs::create_dir_all(dir).expect("create model folder");
    for (path, text) in files {
        fs::write(dir.join(path), text).expect("write model file");
    }
}
