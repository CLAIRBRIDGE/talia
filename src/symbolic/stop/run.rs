use std::{cell::Cell, time::Instant};

#[derive(Clone, Copy, Default)]
struct Limits {
    hard_memory_stop: bool,
    deadline: Option<Instant>,
}

thread_local! {
    static LIMITS: Cell<Limits> = const { Cell::new(Limits {
        hard_memory_stop: false,
        deadline: None,
    }) };
}

pub(crate) fn run_deadline() -> Option<Instant> {
    LIMITS.get().deadline
}

pub(crate) fn hard_memory_stop() -> bool {
    LIMITS.get().hard_memory_stop
}

pub(crate) fn deadline_reached(deadline: Option<Instant>) -> bool {
    deadline.is_some_and(|end| Instant::now() >= end)
}

pub(crate) const RUN_TIMEOUT: &str = "Z3 timeout: the check reached --max-millis";

pub(crate) fn check_run() -> Result<(), String> {
    if crate::trace::interrupted() {
        return Err(super::super::solver::interrupted_error());
    }
    if deadline_reached(run_deadline()) {
        return Err(RUN_TIMEOUT.into());
    }
    Ok(())
}

pub fn with_cli_limits<R>(deadline: Option<Instant>, check: impl FnOnce() -> R) -> R {
    struct Restore(Limits);
    impl Drop for Restore {
        fn drop(&mut self) {
            LIMITS.set(self.0);
        }
    }
    let _restore = Restore(LIMITS.replace(Limits {
        hard_memory_stop: true,
        deadline,
    }));
    check()
}
