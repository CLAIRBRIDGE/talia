use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

#[doc(hidden)]
pub mod tla_examples;

#[doc(hidden)]
pub mod own_process;

pub const REQUIRE_TOOLS: &str = "TALIA_REQUIRE_TOOLS";

fn required() -> bool {
    std::env::var_os(REQUIRE_TOOLS).as_deref() == Some(std::ffi::OsStr::new("1"))
}

#[track_caller]
pub fn require_tool<T>(tool: &str, found: Result<T, String>, test: &str) -> T {
    match found {
        Ok(found) => {
            record("found", tool, test);
            found
        }
        Err(error) => {
            record("skipped", tool, test);
            panic!("{test}: required {tool} is unavailable: {error}");
        }
    }
}

#[cfg(test)]
#[test]
#[should_panic(expected = "missing_selected_tool: required Z3 is unavailable: no test solver")]
fn missing_selected_tool_fails_without_a_gate_flag() {
    let folder = std::env::temp_dir().join(format!("talia-test-tools-skip-{}", std::process::id()));
    let _ = fs::remove_dir_all(&folder);
    fs::create_dir_all(&folder).unwrap();
    SINK.with(|sink| *sink.borrow_mut() = Some((folder.clone(), "skip-unit".to_string())));
    struct Clear;
    impl Drop for Clear {
        fn drop(&mut self) {
            SINK.with(|sink| *sink.borrow_mut() = None);
        }
    }
    let _clear = Clear;
    require_tool::<()>("Z3", Err("no test solver".into()), "missing_selected_tool");
}

pub fn skip_without(tool: &str, available: bool, test: &str) -> bool {
    if available {
        record("found", tool, test);
        return false;
    }
    record("skipped", tool, test);
    if required() {
        panic!("{tool} not found and {REQUIRE_TOOLS}=1");
    }
    eprintln!("SKIPPED {test}: {tool} not found");
    true
}

pub fn skip_when_denied(denied: bool, test: &str, reason: &str) -> bool {
    if !denied {
        record("found", "TLC", test);
        return false;
    }
    record("skipped", "TLC", test);
    if required() {
        panic!("{test}: {reason} and {REQUIRE_TOOLS}=1");
    }
    eprintln!("SKIPPED {test}: {reason}");
    true
}

pub fn skip_optional(tool: &str, available: bool, test: &str) -> bool {
    if available {
        record("found", tool, test);
        return false;
    }
    record("optional-missing", tool, test);
    eprintln!("SKIPPED part of {test}: optional {tool} not found");
    true
}

fn current_test() -> String {
    let thread = std::thread::current();
    let name = thread.name().unwrap_or("unknown");
    name.rsplit("::").next().unwrap_or(name).to_string()
}

fn existing_folder() -> Option<PathBuf> {
    let named = std::env::var_os("TALIA_TOOL_LEDGER_DIR").map(PathBuf::from);
    named.or_else(folder).filter(|folder| folder.is_dir())
}

#[cfg(test)]
thread_local! {
    static SINK: std::cell::RefCell<Option<(PathBuf, String)>> = const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
fn sink() -> Option<(PathBuf, String)> {
    SINK.with(|sink| sink.borrow().clone())
}

#[cfg(not(test))]
fn sink() -> Option<(PathBuf, String)> {
    None
}

pub fn ran(tool: &str) {
    ran_at(tool, None);
}

pub fn ran_at(tool: &str, program: Option<&Path>) {
    let target = match sink() {
        Some((folder, run)) => folder.is_dir().then_some((folder, run)),
        None => existing_folder().map(|folder| (folder, run_id())),
    };
    if let Some((folder, run)) = target {
        let _ = append_line(&folder, &run, "used", tool, &current_test(), program);
    }
}

pub fn ran_child(tool: &str, program: &Path) {
    let label = if tool == "Z3" || tool == "Apalache" || tool == "Lean" {
        tool
    } else if tool.contains("TLC") {
        "Java/TLC"
    } else if tool == "talia-ref" {
        "Lean reference talia-ref (TALIA_REF_BIN)"
    } else {
        return;
    };
    ran_at(label, Some(program));
}

fn canonical(tool: &str) -> Vec<&'static str> {
    let mut tools = Vec::new();
    for name in ["Java", "TLC", "Apalache", "Z3", "Lean"] {
        if tool.contains(name) {
            tools.push(name);
        }
    }
    tools
}

fn run_id() -> String {
    if let Some(id) = std::env::var("NEXTEST_RUN_ID")
        .ok()
        .filter(|id| !id.is_empty())
        .or_else(|| crate::test_hook!("RUN").ok().filter(|id| !id.is_empty()))
    {
        return id.replace(['/', '\\'], "_");
    }
    #[cfg(unix)]
    {
        // SAFETY: getppid has no preconditions.
        let parent = unsafe { libc::getppid() };
        let started = fs::read_to_string(format!("/proc/{parent}/stat"))
            .ok()
            .and_then(|stat| {
                stat.rsplit_once(')')?
                    .1
                    .split_whitespace()
                    .nth(19)
                    .map(str::to_string)
            })
            .unwrap_or_else(|| "0".into());
        format!("cargo-{parent}-{started}")
    }
    #[cfg(not(unix))]
    {
        "run".into()
    }
}

fn folder() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    Some(exe.parent()?.parent()?.parent()?.join("test-tools"))
}

fn record(kind: &str, tool: &str, test: &str) {
    if let Some((folder, run)) = sink() {
        let _ = write_record(&folder, &run, kind, tool, test);
        return;
    }
    let Some(folder) = folder() else {
        return;
    };
    let _ = write_record(&folder, &run_id(), kind, tool, test);
}

fn append_line(
    folder: &std::path::Path,
    run: &str,
    kind: &str,
    tool: &str,
    test: &str,
    program: Option<&Path>,
) -> std::io::Result<()> {
    fs::create_dir_all(folder)?;
    let mut log = OpenOptions::new()
        .create(true)
        .append(true)
        .open(folder.join(format!("{run}.log")))?;
    log.lock()?;
    match program {
        Some(program) => writeln!(log, "{kind}\t{tool}\t{test}\t{}", program.display())?,
        None => writeln!(log, "{kind}\t{tool}\t{test}")?,
    }
    log.unlock()
}

fn write_record(
    folder: &std::path::Path,
    run: &str,
    kind: &str,
    tool: &str,
    test: &str,
) -> std::io::Result<()> {
    fs::create_dir_all(folder)?;
    let log_path = folder.join(format!("{run}.log"));
    let mut log = OpenOptions::new()
        .create(true)
        .append(true)
        .read(true)
        .open(&log_path)?;
    log.lock()?;
    writeln!(log, "{kind}\t{tool}\t{test}")?;
    let text = fs::read_to_string(&log_path)?;
    let summary_path = folder.join(format!("{run}.txt"));
    let known = fs::read_to_string(&summary_path).unwrap_or_default();
    let summary = summary::render(run, &text, &known);
    let temporary = folder.join(format!("{run}.txt.{}", std::process::id()));
    fs::write(&temporary, summary)?;
    fs::rename(&temporary, &summary_path)?;
    log.unlock()
}

mod summary;

#[cfg(test)]
mod ledger_tests {
    use super::*;

    fn lines(log: &std::path::Path) -> Vec<String> {
        fs::read_to_string(log)
            .unwrap_or_default()
            .lines()
            .map(str::to_string)
            .collect()
    }

    #[test]
    fn a_started_tool_writes_one_line_and_no_summary() {
        let folder =
            std::env::temp_dir().join(format!("talia-test-tools-line-{}", std::process::id()));
        let _ = fs::remove_dir_all(&folder);
        fs::create_dir_all(&folder).unwrap();
        struct Sink;
        impl Drop for Sink {
            fn drop(&mut self) {
                SINK.with(|sink| *sink.borrow_mut() = None);
            }
        }
        SINK.with(|sink| *sink.borrow_mut() = Some((folder.clone(), "line-unit".to_string())));
        let _sink = Sink;
        ran_child("Z3", Path::new("/pinned/z3"));
        ran_child("Apalache", Path::new("/pinned/apalache-mc"));
        let names: Vec<String> = fs::read_dir(&folder)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(names, ["line-unit.log"], "{names:?}");
        assert_eq!(lines(&folder.join("line-unit.log")).len(), 2);
        let _ = fs::remove_dir_all(&folder);
    }

    #[test]
    fn a_found_tool_has_no_used_line_until_it_runs() {
        let folder = std::env::temp_dir().join(format!("talia-test-tools-{}", std::process::id()));
        let _ = fs::remove_dir_all(&folder);
        struct Sink;
        impl Drop for Sink {
            fn drop(&mut self) {
                SINK.with(|sink| *sink.borrow_mut() = None);
            }
        }
        SINK.with(|sink| *sink.borrow_mut() = Some((folder.clone(), "ledger-unit".to_string())));
        let _sink = Sink;
        ran("Z3");
        assert!(!folder.exists());
        fs::create_dir_all(&folder).unwrap();
        let log = folder.join("ledger-unit.log");
        assert!(!skip_without("Z3", true, "t_found"));
        assert!(!skip_optional("Apalache", true, "t_found"));
        assert!(!skip_when_denied(false, "t_found", "denied"));
        assert!(require_tool("Z3", Ok::<_, String>(1), "t_found") == 1);
        assert!(
            lines(&log).iter().all(|line| line.starts_with("found\t")),
            "{:?}",
            lines(&log)
        );
        ran_child("git", Path::new("/usr/bin/git"));
        ran_child("Z3", Path::new("/pinned/z3"));
        ran_child("TLC", Path::new("/stub/java"));
        ran_child("talia-ref", Path::new("/pinned/talia-ref"));
        let used: Vec<(String, String)> = lines(&log)
            .into_iter()
            .filter(|line| line.starts_with("used\t"))
            .map(|line| {
                let columns: Vec<&str> = line.split('\t').collect();
                (columns[1].to_string(), columns[3].to_string())
            })
            .collect();
        assert_eq!(
            used,
            [
                ("Z3".to_string(), "/pinned/z3".to_string()),
                ("Java/TLC".to_string(), "/stub/java".to_string()),
                (
                    "Lean reference talia-ref (TALIA_REF_BIN)".to_string(),
                    "/pinned/talia-ref".to_string()
                ),
            ]
        );
        let _ = fs::remove_dir_all(&folder);
    }
}
