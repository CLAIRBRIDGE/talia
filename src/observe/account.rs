use super::engine_log::{engine_event, ms};
use crate::clock::Instant;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

mod last_resort;
pub use last_resort::{end_with_parent, stop_at_last_resort};

pub const REQUIRE_CLEAN_EXIT: &str = "TALIA_REQUIRE_CLEAN_EXIT";

static ACCOUNT: Mutex<Account> = Mutex::new(Account::new());

#[must_use]
pub struct ChildToken(u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Child {
    id: u64,
    tool: String,
    pid: u32,
    group: bool,
}

#[derive(Debug, Default)]
pub(crate) struct Account {
    next: u64,
    children: Vec<(Child, Instant)>,
    groups: Vec<Child>,
    folders: Vec<PathBuf>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Leftover {
    Child { tool: String, pid: u32 },
    Group { tool: String, pgid: u32 },
    Folder { path: PathBuf },
}

impl std::fmt::Display for Leftover {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Child { tool, pid } => write!(f, "child process {pid} ({tool}) still runs"),
            Self::Group { tool, pgid } => write!(
                f,
                "process group {pgid} of a finished {tool} child still has a running process"
            ),
            Self::Folder { path } => write!(f, "temporary folder {} still exists", path.display()),
        }
    }
}

impl Account {
    pub(crate) const fn new() -> Self {
        Self {
            next: 0,
            children: Vec::new(),
            groups: Vec::new(),
            folders: Vec::new(),
        }
    }

    pub(crate) fn start(&mut self, tool: &str, pid: u32, group: bool) -> u64 {
        self.next += 1;
        let child = Child {
            id: self.next,
            tool: tool.to_string(),
            pid,
            group,
        };
        self.children.push((child, Instant::now()));
        self.next
    }

    pub(crate) fn end(&mut self, id: u64, group_alive: bool) -> Option<(Child, Duration)> {
        let at = self.children.iter().position(|(child, _)| child.id == id)?;
        let (child, started) = self.children.remove(at);
        if child.group && group_alive {
            self.groups.push(child.clone());
        }
        Some((child, started.elapsed()))
    }

    fn leader(&self, id: u64) -> Option<u32> {
        self.children
            .iter()
            .find(|(child, _)| child.id == id && child.group)
            .map(|(child, _)| child.pid)
    }

    pub(crate) fn made(&mut self, path: &Path) {
        self.folders.push(path.to_path_buf());
    }

    pub(crate) fn removed(&mut self, path: &Path, gone: bool) {
        if gone {
            self.folders.retain(|folder| folder != path);
        }
    }

    pub(crate) fn any_left(
        &self,
        child_alive: impl Fn(u32) -> bool,
        group_alive: impl Fn(u32) -> bool,
        exists: impl Fn(&Path) -> bool,
    ) -> bool {
        self.children
            .iter()
            .any(|(child, _)| child_alive(child.pid) || (child.group && group_alive(child.pid)))
            || self.groups.iter().any(|child| group_alive(child.pid))
            || self.folders.iter().any(|path| exists(path))
    }

    pub(crate) fn leftovers(
        &mut self,
        child_alive: impl Fn(u32) -> bool,
        group_alive: impl Fn(u32) -> bool,
        exists: impl Fn(&Path) -> bool,
    ) -> Vec<Leftover> {
        let mut left = Vec::new();
        for (child, _) in std::mem::take(&mut self.children) {
            if child_alive(child.pid) {
                left.push(Leftover::Child {
                    tool: child.tool.clone(),
                    pid: child.pid,
                });
            } else if child.group && group_alive(child.pid) {
                left.push(Leftover::Group {
                    tool: child.tool,
                    pgid: child.pid,
                });
            }
        }
        for child in std::mem::take(&mut self.groups) {
            if group_alive(child.pid) {
                left.push(Leftover::Group {
                    tool: child.tool,
                    pgid: child.pid,
                });
            }
        }
        for path in std::mem::take(&mut self.folders) {
            if exists(&path) {
                left.push(Leftover::Folder { path });
            }
        }
        left
    }
}

fn account() -> std::sync::MutexGuard<'static, Account> {
    ACCOUNT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

pub fn child_started(tool: &str, pid: u32, group: bool) -> ChildToken {
    started(tool, pid, group)
}

pub fn child_started_at(
    tool: &str,
    pid: u32,
    group: bool,
    program: &std::ffi::OsStr,
) -> ChildToken {
    #[cfg(feature = "native")]
    crate::test_tools::ran_child(tool, std::path::Path::new(program));
    #[cfg(not(feature = "native"))]
    let _ = program;
    started(tool, pid, group)
}

fn started(tool: &str, pid: u32, group: bool) -> ChildToken {
    let id = account().start(tool, pid, group);
    engine_event(
        "child_start",
        || json!({ "tool": tool, "pid": pid, "group": group }),
    );
    ChildToken(id)
}

pub fn child_ended(token: ChildToken, how: &str, status: Option<&std::process::ExitStatus>) {
    let leader = account().leader(token.0);
    let group_left = leader.is_some_and(group_alive);
    let Some((child, elapsed)) = account().end(token.0, group_left) else {
        return;
    };
    engine_event("child_end", || {
        let (code, signal) = status.map_or((None, None), exit_parts);
        json!({
            "tool": child.tool,
            "pid": child.pid,
            "how": how,
            "code": code,
            "signal": signal,
            "ms": ms(elapsed),
            "group_left": group_left,
        })
    });
}

fn exit_parts(status: &std::process::ExitStatus) -> (Option<i32>, Option<i32>) {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        (status.code(), status.signal())
    }
    #[cfg(not(unix))]
    {
        (status.code(), None)
    }
}

pub fn folder_made(path: &Path) {
    account().made(path);
    engine_event(
        "temp_made",
        || json!({ "path": path.display().to_string() }),
    );
}

pub fn folder_kept(path: &Path) {
    account().removed(path, true);
    engine_event(
        "temp_kept",
        || json!({ "path": path.display().to_string() }),
    );
}

pub fn folder_removed(path: &Path, ok: bool) {
    let gone = ok || !path.exists();
    account().removed(path, gone);
    engine_event(
        "temp_removed",
        || json!({ "path": path.display().to_string(), "ok": gone }),
    );
}

pub fn output(
    command: &mut std::process::Command,
    tool: &str,
) -> std::io::Result<std::process::Output> {
    use std::process::Stdio;
    let child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let token = started(tool, child.id(), false);
    let output = child.wait_with_output();
    child_ended(
        token,
        "exit",
        output.as_ref().ok().map(|output| &output.status),
    );
    output
}

pub fn status(
    command: &mut std::process::Command,
    tool: &str,
) -> std::io::Result<std::process::ExitStatus> {
    let mut child = command.spawn()?;
    let token = started(tool, child.id(), false);
    let status = child.wait();
    child_ended(token, "exit", status.as_ref().ok());
    status
}

pub fn check_at_exit() -> Result<(), String> {
    let started = Instant::now();
    while started.elapsed() < Duration::from_secs(1)
        && account().any_left(child_alive, group_alive, Path::exists)
    {
        std::thread::sleep(Duration::from_millis(20));
    }
    let left = account().leftovers(child_alive, group_alive, Path::exists);
    for leftover in &left {
        eprintln!("leftover: {leftover}");
        engine_event("leftover", || leftover_fields(leftover));
    }
    engine_event("exit_check", || json!({ "leftovers": left.len() }));
    if !left.is_empty()
        && std::env::var_os(REQUIRE_CLEAN_EXIT).as_deref() == Some(std::ffi::OsStr::new("1"))
    {
        return Err(format!(
            "{} leftover(s) at exit and {REQUIRE_CLEAN_EXIT}=1",
            left.len()
        ));
    }
    Ok(())
}

fn leftover_fields(leftover: &Leftover) -> Value {
    match leftover {
        Leftover::Child { tool, pid } => json!({ "kind": "child", "tool": tool, "pid": pid }),
        Leftover::Group { tool, pgid } => json!({ "kind": "group", "tool": tool, "pgid": pgid }),
        Leftover::Folder { path } => {
            json!({ "kind": "folder", "path": path.display().to_string() })
        }
    }
}

fn child_alive(pid: u32) -> bool {
    #[cfg(all(unix, feature = "native"))]
    {
        let mut status = 0;
        // SAFETY: waitpid with WNOHANG on a pid of our own child has no other effect than
        // reaping it when it has exited.
        match unsafe { libc::waitpid(pid as libc::pid_t, &mut status, libc::WNOHANG) } {
            0 => running(pid),
            -1 => running(pid),
            _ => false,
        }
    }
    #[cfg(not(all(unix, feature = "native")))]
    {
        let _ = pid;
        false
    }
}

fn group_alive(pgid: u32) -> bool {
    #[cfg(all(unix, feature = "native"))]
    {
        // SAFETY: signal 0 to a negative pid only tests that a member of the group exists.
        let answered = unsafe { libc::kill(-(pgid as libc::pid_t), 0) } == 0
            || std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM);
        #[cfg(target_os = "linux")]
        {
            answered && linux_group_runs(pgid)
        }
        #[cfg(not(target_os = "linux"))]
        {
            answered
        }
    }
    #[cfg(not(all(unix, feature = "native")))]
    {
        let _ = pgid;
        false
    }
}

#[cfg(all(unix, feature = "native"))]
fn running(pid: u32) -> bool {
    #[cfg(target_os = "linux")]
    {
        linux_stat(pid).is_some_and(|(state, _)| state != 'Z')
    }
    #[cfg(not(target_os = "linux"))]
    {
        // SAFETY: signal 0 only tests that the process exists.
        unsafe { libc::kill(pid as libc::pid_t, 0) == 0 }
    }
}

#[cfg(all(target_os = "linux", feature = "native"))]
fn linux_stat(pid: u32) -> Option<(char, u32)> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let mut fields = stat.rsplit_once(')')?.1.split_whitespace();
    let state = fields.next()?.chars().next()?;
    let _parent = fields.next()?;
    let group = fields.next()?.parse().ok()?;
    Some((state, group))
}

#[cfg(all(target_os = "linux", feature = "native"))]
fn linux_group_runs(pgid: u32) -> bool {
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return true;
    };
    entries
        .filter_map(Result::ok)
        .filter_map(|entry| entry.file_name().to_str()?.parse::<u32>().ok())
        .filter_map(linux_stat)
        .any(|(state, group)| group == pgid && state != 'Z')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_account_names_each_leftover_once_and_forgets_what_ended() {
        let mut account = Account::new();
        let tlc = account.start("TLC", 10, true);
        account.start("Z3", 11, false);
        account.start("Lean", 12, false);
        let apalache = account.start("Apalache", 13, true);
        assert!(account.end(tlc, false).is_some());
        assert!(
            account.end(apalache, true).is_some(),
            "its group still runs"
        );
        assert!(
            account.end(apalache, false).is_none(),
            "an end is recorded once"
        );
        account.made(Path::new("/gone"));
        account.made(Path::new("/kept"));
        account.removed(Path::new("/gone"), true);
        account.removed(Path::new("/kept"), false);
        let alive = |pid: u32| pid == 11;
        let group = |pgid: u32| pgid == 13;
        let exists = |path: &Path| path == Path::new("/kept");
        assert!(account.any_left(alive, group, exists));
        assert_eq!(
            account.leftovers(alive, group, exists),
            [
                Leftover::Child {
                    tool: "Z3".into(),
                    pid: 11
                },
                Leftover::Group {
                    tool: "Apalache".into(),
                    pgid: 13
                },
                Leftover::Folder {
                    path: "/kept".into()
                },
            ]
        );
        assert!(!account.any_left(|_| true, |_| true, |_| true));
        assert!(account.leftovers(|_| true, |_| true, |_| true).is_empty());
    }

    #[test]
    fn a_child_that_ended_on_its_own_is_not_a_leftover() {
        let mut account = Account::new();
        account.start("Lean", 20, false);
        account.start("TLC", 21, true);
        assert!(!account.any_left(|_| false, |_| false, |_| false));
        assert!(
            account
                .leftovers(|_| false, |_| false, |_| false)
                .is_empty()
        );
    }
}
