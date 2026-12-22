use crate::clock::Instant;
use std::{
    cell::{Cell, RefCell},
    marker::PhantomData,
    time::Duration,
};

mod run;
mod text;
pub use run::with_cli_limits;
pub(crate) use run::{RUN_TIMEOUT, check_run, deadline_reached, hard_memory_stop, run_deadline};
pub use text::{TextStop, apalache_text, text_stop};
pub(crate) use text::{check as text_check, text_alarm};

thread_local! {
    static WINDOW: Cell<Option<Duration>> = const { Cell::new(None) };
    static DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
    static TIMED_OUT: Cell<bool> = const { Cell::new(false) };
    static MEMORY: RefCell<Option<crate::memory::SymbolicWatch>> = const { RefCell::new(None) };
}

pub(super) struct MemoryScope(Option<crate::memory::SymbolicWatch>, PhantomData<*const ()>);

pub(super) fn watch_memory(watch: crate::memory::SymbolicWatch) -> MemoryScope {
    MemoryScope(MEMORY.replace(Some(watch)), PhantomData)
}

impl Drop for MemoryScope {
    fn drop(&mut self) {
        MEMORY.replace(self.0.take());
    }
}

const TIMEOUT_PREFIX: &str = "encoding timeout after";

const MIN_WINDOW: Duration = Duration::from_secs(1);

fn window(timeout: Duration) -> Duration {
    timeout.max(MIN_WINDOW)
}

pub(crate) struct JobWindow {
    _one_thread: PhantomData<*const ()>,
}

pub(crate) fn job_window(timeout: Duration) -> JobWindow {
    WINDOW.set(Some(window(timeout)));
    TIMED_OUT.set(false);
    restart();
    JobWindow {
        _one_thread: PhantomData,
    }
}

impl Drop for JobWindow {
    fn drop(&mut self) {
        WINDOW.set(None);
        DEADLINE.set(None);
    }
}

pub(crate) fn job_deadline() -> Option<Instant> {
    DEADLINE.get()
}

pub(crate) fn restart() {
    if let Some(window) = WINDOW.get() {
        DEADLINE.set(Some(Instant::now() + window));
    }
}

pub(crate) fn check() -> Result<(), String> {
    check_run()?;
    let exceeded = MEMORY.with_borrow(|watch| {
        watch
            .as_ref()
            .filter(|watch| watch.exceeded())
            .map(crate::memory::SymbolicWatch::limit_mb)
    });
    if let Some(limit_mb) = exceeded {
        return Err(super::solver::memory_message(limit_mb));
    }
    match (DEADLINE.get(), WINDOW.get()) {
        (Some(deadline), Some(window)) if Instant::now() >= deadline => {
            TIMED_OUT.set(true);
            Err(timeout_message(window))
        }
        _ => Ok(()),
    }
}

pub(crate) fn timed_out() -> bool {
    TIMED_OUT.get()
}

pub(crate) fn stopped() -> bool {
    timed_out() || crate::trace::interrupted()
}

pub(crate) fn timeout_message(timeout: Duration) -> String {
    let window = window(timeout);
    let time = if window.subsec_millis() == 0 {
        format!("{} seconds", window.as_secs())
    } else {
        format!("{} ms", window.as_millis())
    };
    format!("{TIMEOUT_PREFIX} {time}: talia stopped building the SMT query")
}

pub(crate) fn is_timeout(error: &str) -> bool {
    error.starts_with(TIMEOUT_PREFIX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_window_ends_the_encoding_and_marks_the_job() {
        assert!(check().is_ok(), "no window, no deadline");
        let window = job_window(Duration::from_secs(2));
        assert!(check().is_ok(), "the window is open");
        DEADLINE.set(Some(Instant::now()));
        let error = check().unwrap_err();
        assert!(is_timeout(&error), "{error}");
        assert_eq!(
            error,
            "encoding timeout after 2 seconds: talia stopped building the SMT query"
        );
        assert!(timed_out());
        drop(window);
        assert!(check().is_ok(), "the window ended with its guard");
        let _window = job_window(Duration::from_secs(3600));
        assert!(!timed_out(), "a new job starts unmarked");
        assert!(check().is_ok());
    }

    #[test]
    fn a_window_is_at_least_one_second() {
        let _window = job_window(Duration::from_millis(1));
        std::thread::sleep(Duration::from_millis(20));
        assert!(check().is_ok(), "1 ms for Z3 is not 1 ms for the encoder");
        assert_eq!(
            timeout_message(Duration::from_millis(1)),
            "encoding timeout after 1 seconds: talia stopped building the SMT query"
        );
    }
}
