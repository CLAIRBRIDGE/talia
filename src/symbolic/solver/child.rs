use super::{UnknownReason, interrupted_error, memory_message, resource_reason};
use std::{
    io::{BufRead, BufReader, Read, Write},
    path::Path,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering::Relaxed},
    },
};

pub(super) struct Pipe {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    alive: Arc<Mutex<bool>>,
    deadline_hit: Arc<AtomicBool>,
    job_deadline_hit: Arc<AtomicBool>,
    timeout_ms: u32,
    account: Option<crate::observe::account::ChildToken>,
    memory_limit_mb: usize,
}

impl Pipe {
    pub(super) fn start(
        path: &Path,
        timeout_ms: u32,
        memory_limit_mb: usize,
    ) -> Result<Self, String> {
        let mut child = crate::observe::account::end_with_parent(
            Command::new(path)
                .arg("-in")
                .arg("-smt2")
                .arg(format!("-t:{timeout_ms}"))
                .arg(format!("-memory:{memory_limit_mb}"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
        )
        .spawn()
        .map_err(|error| format!("cannot start Z3 at {}: {error}", path.display()))?;
        let account = Some(crate::observe::account::child_started_at(
            "Z3",
            child.id(),
            false,
            path.as_os_str(),
        ));
        let input = child.stdin.take().ok_or("cannot open Z3 standard input")?;
        let output = child
            .stdout
            .take()
            .ok_or("cannot open Z3 standard output")?;
        let alive = Arc::new(Mutex::new(true));
        let deadline_hit = Arc::new(AtomicBool::new(false));
        let job_deadline_hit = Arc::new(AtomicBool::new(false));
        watch_interrupt(
            &child,
            alive.clone(),
            deadline_hit.clone(),
            job_deadline_hit.clone(),
        );
        Ok(Self {
            child,
            input,
            output: BufReader::new(output),
            alive,
            deadline_hit,
            job_deadline_hit,
            timeout_ms,
            account,
            memory_limit_mb,
        })
    }

    pub(super) fn send(&mut self, command: &str) -> Result<(), String> {
        if let Err(error) = writeln!(self.input, "{command}") {
            return Err(self.closed_command_error("write to", error));
        }
        if let Err(error) = self.input.flush() {
            return Err(self.closed_command_error("flush", error));
        }
        Ok(())
    }

    fn closed_command_error(&mut self, operation: &str, error: std::io::Error) -> String {
        let detail = self.receive().err().unwrap_or_default();
        if detail.starts_with("Z3 exceeded its memory limit")
            || detail.starts_with("Z3 timeout")
            || detail.starts_with("Z3 check interrupted")
        {
            detail
        } else if matches!(resource_reason(&detail), Some(UnknownReason::Memory)) {
            memory_message(self.memory_limit_mb)
        } else if error.kind() == std::io::ErrorKind::BrokenPipe {
            format!("Z3 broken pipe while attempting to {operation}: {error}; {detail}")
        } else {
            format!("cannot {operation} Z3: {error}{detail}")
        }
    }

    pub(super) fn receive(&mut self) -> Result<String, String> {
        let mut response = String::new();
        let mut balance = 0isize;
        loop {
            let mut line = String::new();
            let read = self
                .output
                .read_line(&mut line)
                .map_err(|error| format!("cannot read Z3 output: {error}"))?;
            if read == 0 {
                return Err(self.exit_error());
            }
            response.push_str(&line);
            balance += line.chars().filter(|character| *character == '(').count() as isize;
            balance -= line.chars().filter(|character| *character == ')').count() as isize;
            if balance <= 0 && !response.trim().is_empty() {
                return super::answer(&response);
            }
        }
    }

    fn exit_error(&mut self) -> String {
        let stderr = self
            .child
            .stderr
            .take()
            .and_then(|mut stderr| {
                let mut text = String::new();
                stderr.read_to_string(&mut text).ok()?;
                Some(text)
            })
            .unwrap_or_default();
        if crate::trace::interrupted() {
            return interrupted_error();
        }
        if self.deadline_hit.load(Relaxed) {
            return super::super::stop::RUN_TIMEOUT.into();
        }
        if self.job_deadline_hit.load(Relaxed) {
            return super::query_timeout_message(self.timeout_ms);
        }
        *self.alive.lock().unwrap() = false;
        let status = self.child.wait().ok();
        if matches!(resource_reason(&stderr), Some(UnknownReason::Memory))
            || status.as_ref().and_then(std::process::ExitStatus::code) == Some(101)
        {
            return memory_message(self.memory_limit_mb);
        }
        if matches!(resource_reason(&stderr), Some(UnknownReason::Timeout)) {
            return stderr;
        }
        format!(
            "Z3 exited unexpectedly{}{}",
            status.map_or_else(String::new, |status| format!(" with status {status}")),
            if stderr.trim().is_empty() {
                String::new()
            } else {
                format!(": {}", stderr.trim())
            }
        )
    }
}

fn watch_interrupt(
    child: &Child,
    alive: Arc<Mutex<bool>>,
    deadline_hit: Arc<AtomicBool>,
    job_deadline_hit: Arc<AtomicBool>,
) {
    #[cfg(unix)]
    {
        let deadline = super::super::stop::run_deadline();
        let job_deadline = super::super::stop::job_deadline();
        let pid = child.id() as libc::pid_t;
        std::thread::spawn(move || {
            loop {
                {
                    let alive = alive.lock().unwrap();
                    if !*alive {
                        return;
                    }
                    let expired = super::super::stop::deadline_reached(deadline);
                    let job_expired = super::super::stop::deadline_reached(job_deadline);
                    if expired || job_expired || crate::trace::interrupted() {
                        deadline_hit.store(expired, Relaxed);
                        job_deadline_hit.store(job_expired && !expired, Relaxed);
                        // SAFETY: the child has not been waited for while `alive`
                        // is held true, so the pid still names our Z3 process.
                        unsafe { libc::kill(pid, libc::SIGKILL) };
                        return;
                    }
                }
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        });
    }
    #[cfg(not(unix))]
    {
        let _ = (child, alive, deadline_hit, job_deadline_hit);
    }
}

impl Drop for Pipe {
    fn drop(&mut self) {
        let _ = self.send("(exit)");
        *self.alive.lock().unwrap() = false;
        let status = self.child.wait();
        if let Some(token) = self.account.take() {
            let how = if crate::trace::interrupted() || self.deadline_hit.load(Relaxed) {
                "interrupt"
            } else {
                "exit"
            };
            crate::observe::account::child_ended(token, how, status.as_ref().ok());
        }
    }
}
