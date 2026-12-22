use crate::clock::Instant;
use std::{
    ffi::{CStr, CString},
    sync::{
        Arc, Once,
        atomic::{AtomicBool, Ordering::Relaxed},
    },
    thread::{self, JoinHandle},
    time::Duration,
};

use super::super::stop;
use z3_sys as z3;

#[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
mod probe;

pub(super) struct Linked {
    context: Arc<Context>,
    watcher: Option<JoinHandle<()>>,
    memory: crate::memory::SymbolicWatch,
    timeout_ms: u32,
    deadline: Option<Instant>,
    job_deadline: Option<Instant>,
    _memory_scope: stop::MemoryScope,
}

struct Context {
    raw: z3::Z3_context,
    done: AtomicBool,
    active: std::sync::Mutex<Option<ActiveCommand>>,
}

struct ActiveCommand {
    phase: &'static str,
    interrupted_by: Option<StopCause>,
}

#[derive(Clone, Copy)]
enum StopCause {
    Interrupt,
    RunDeadline,
    JobDeadline,
    Memory,
}

impl StopCause {
    fn current(
        deadline: Option<Instant>,
        job_deadline: Option<Instant>,
        memory_stop: bool,
    ) -> Option<Self> {
        if crate::trace::interrupted() {
            Some(Self::Interrupt)
        } else if stop::deadline_reached(deadline) {
            Some(Self::RunDeadline)
        } else if stop::deadline_reached(job_deadline) {
            Some(Self::JobDeadline)
        } else if memory_stop {
            Some(Self::Memory)
        } else {
            None
        }
    }

    fn message(self, memory_limit_mb: usize, timeout_ms: u32) -> String {
        match self {
            Self::Interrupt => super::interrupted_error(),
            Self::RunDeadline => stop::RUN_TIMEOUT.into(),
            Self::JobDeadline => super::query_timeout_message(timeout_ms),
            Self::Memory => super::memory_message(memory_limit_mb),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Interrupt => "interrupted",
            Self::RunDeadline => "run_deadline",
            Self::JobDeadline => "job_deadline",
            Self::Memory => "memory",
        }
    }
}

// SAFETY: the owner evaluates text and destroys the context only after joining
// the watcher. The watcher calls only Z3_interrupt, which Z3 permits concurrently.
unsafe impl Send for Context {}
// SAFETY: only the owner evaluates text; the other fields use synchronization.
unsafe impl Sync for Context {}

impl Linked {
    pub(super) fn new(memory_limit_mb: usize, timeout_ms: u32) -> Result<Self, String> {
        static SIGNAL_POLICY: Once = Once::new();
        SIGNAL_POLICY.call_once(|| {
            // SAFETY: Z3 copies these strings and synchronizes its global parameter table.
            unsafe { z3::Z3_global_param_set(c"ctrl_c".as_ptr(), c"false".as_ptr()) };
        });
        // SAFETY: the configuration belongs to this call. Z3 copies its settings
        // before it returns the new context.
        let raw = unsafe {
            let config = z3::Z3_mk_config().ok_or("cannot make a Z3 configuration")?;
            let context = z3::Z3_mk_context(config);
            z3::Z3_del_config(config);
            let context = context.ok_or("cannot make a Z3 context")?;
            z3::Z3_set_error_handler(context, None);
            context
        };
        let context = Arc::new(Context {
            raw,
            done: AtomicBool::new(false),
            active: std::sync::Mutex::new(None),
        });
        let memory = crate::memory::SymbolicWatch::new(memory_limit_mb, stop::hard_memory_stop());
        let deadline = stop::run_deadline();
        let job_deadline = stop::job_deadline();
        let mut solver = Self {
            context,
            watcher: None,
            _memory_scope: stop::watch_memory(memory.clone()),
            memory,
            timeout_ms,
            deadline,
            job_deadline,
        };
        let context = Arc::clone(&solver.context);
        let memory = solver.memory.clone();
        #[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
        probe::record("context_start");
        solver.watcher = Some(
            thread::Builder::new()
                .name("talia-z3-watch".into())
                .spawn(move || {
                    #[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
                    let mut recorded = false;
                    while !context.done.load(Relaxed) {
                        let phase = context.active.lock().unwrap().as_ref().map(|call| call.phase);
                        let memory_stop = memory.sample(phase);
                        if let Some(cause) = StopCause::current(deadline, job_deadline, memory_stop)
                            && let Some(call) = context.active.lock().unwrap().as_mut()
                        {
                            #[cfg(all(
                                feature = "counters",
                                target_os = "linux",
                                target_env = "gnu"
                            ))]
                            if memory_stop && !recorded {
                                probe::record("before_interrupt");
                            }
                            if call.interrupted_by.is_none() {
                                call.interrupted_by = Some(cause);
                                crate::observe::engine_event("z3_interrupt", || {
                                    serde_json::json!({"phase": call.phase, "cause": cause.name()})
                                });
                            }
                            // SAFETY: the active command cannot change while this lock is held.
                            // The owner joins this thread before deleting the context.
                            unsafe { z3::Z3_interrupt(context.raw) };
                            #[cfg(all(
                                feature = "counters",
                                target_os = "linux",
                                target_env = "gnu"
                            ))]
                            if memory_stop && !recorded {
                                probe::record("after_interrupt");
                                recorded = true;
                            }
                        }
                        thread::park_timeout(crate::memory::WATCH_PERIOD);
                    }
                })
                .map_err(|error| format!("cannot start Z3 watch: {error}"))?,
        );
        Ok(solver)
    }

    pub(super) fn eval(&mut self, command: &str) -> Result<String, String> {
        if let Some(cause) = self.stop_cause() {
            return Err(cause.message(self.memory.limit_mb(), self.timeout_ms));
        }
        let name = command
            .trim_start_matches('(')
            .split(|c: char| c.is_ascii_whitespace() || c == ')')
            .next()
            .unwrap_or_default();
        let phase = if name == "check-sat" {
            "search"
        } else {
            "text"
        };
        let command = CString::new(command).map_err(|_| "Z3 command contains a NUL byte")?;
        *self.context.active.lock().unwrap() = Some(ActiveCommand {
            phase,
            interrupted_by: None,
        });
        // SAFETY: this is the sole caller evaluating text in the live context.
        // The result belongs to Z3 and is copied before another evaluation.
        let (result, elapsed) = unsafe {
            let started = Instant::now();
            let text = z3::Z3_eval_smtlib2_string(self.context.raw, command.as_ptr());
            let elapsed = started.elapsed();
            let result = if text.is_null() {
                Err("Z3 returned no answer text".into())
            } else {
                super::answer(&CStr::from_ptr(text).to_string_lossy())
            };
            (result, elapsed)
        };
        let interrupted_by = self
            .context
            .active
            .lock()
            .unwrap()
            .take()
            .and_then(|call| call.interrupted_by);
        let cause = self.stop_cause().or(interrupted_by);
        finish_command(
            name,
            result,
            elapsed,
            self.timeout_ms,
            cause,
            self.memory.limit_mb(),
        )
    }

    fn stop_cause(&self) -> Option<StopCause> {
        StopCause::current(self.deadline, self.job_deadline, self.memory.exceeded())
    }
}

fn finish_command(
    name: &str,
    result: Result<String, String>,
    elapsed: Duration,
    timeout_ms: u32,
    cause: Option<StopCause>,
    memory_limit_mb: usize,
) -> Result<String, String> {
    let timed_out = name == "push"
        && result.as_ref().err().is_some_and(|error| {
            error
                .strip_prefix("Z3 error: (error \"")
                .and_then(|text| text.strip_suffix("\")"))
                .is_some_and(|text| {
                    text == "push canceled"
                        || (text.starts_with("line ") && text.ends_with(": push canceled"))
                })
        })
        && (1..u32::MAX).contains(&timeout_ms)
        && elapsed >= Duration::from_millis(timeout_ms.into());
    if cause.is_some() || timed_out || result.is_err() {
        crate::observe::engine_event("z3_command_stop", || {
            serde_json::json!({
                "command": name,
                "ms": crate::observe::ms(elapsed),
                "timeout_ms": timeout_ms,
                "cause": cause.map(StopCause::name).or(timed_out.then_some("query_deadline")),
                "error": result.as_ref().err(),
            })
        });
    }
    if let Some(cause) = cause {
        Err(cause.message(memory_limit_mb, timeout_ms))
    } else if timed_out {
        Err(super::query_timeout_message(timeout_ms))
    } else {
        result
    }
}

#[cfg(test)]
#[path = "linked/tests.rs"]
mod tests;

impl Drop for Linked {
    fn drop(&mut self) {
        self.context.done.store(true, Relaxed);
        if let Some(watcher) = self.watcher.take() {
            watcher.thread().unpark();
            let _ = watcher.join();
        }
        // SAFETY: the watcher has exited and the owner has finished all calls.
        unsafe { z3::Z3_del_context(self.context.raw) };
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        if self.memory.exceeded() {
            #[cfg(feature = "counters")]
            probe::record("after_context_delete");
            crate::memory::trim_watch::trim_now(
                "symbolic memory stop",
                crate::memory::trim_watch::free_resident_now(),
            );
            #[cfg(feature = "counters")]
            probe::record("after_malloc_trim");
        }
    }
}

pub(super) fn version() -> &'static str {
    // SAFETY: Z3 returns a pointer to its static, NUL-terminated version string.
    unsafe { CStr::from_ptr(z3::Z3_get_full_version()) }
        .to_str()
        .expect("Z3 version must be UTF-8")
}
