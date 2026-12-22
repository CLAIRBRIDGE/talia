use crate::clock::Instant;
use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::Duration,
};

const TIMEOUT_PREFIX: &str = "Talia stopped writing the Apalache text at --timeout";
const DEADLINE_PREFIX: &str = "Talia stopped writing the Apalache text at --max-millis";
const INTERRUPT_PREFIX: &str = "Talia was interrupted while it wrote the Apalache text";
static ALARM: AtomicBool = AtomicBool::new(false);

pub(crate) fn text_alarm() -> bool {
    ALARM.load(Ordering::Relaxed) || crate::trace::interrupted()
}

const LIMIT_LINE: &str = "the text grows with nested mapped instances (docs/reference/known-limits.md, section Apalache)";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextStop {
    Timeout,
    Interrupted,
}

pub fn text_stop(message: &str) -> Option<TextStop> {
    if message.starts_with(TIMEOUT_PREFIX) || message.starts_with(DEADLINE_PREFIX) {
        Some(TextStop::Timeout)
    } else if message.starts_with(INTERRUPT_PREFIX) {
        Some(TextStop::Interrupted)
    } else {
        None
    }
}

pub fn apalache_text<R>(
    timeout: Duration,
    deadline: Option<Instant>,
    write: impl FnOnce() -> R,
) -> R {
    super::with_cli_limits(deadline, || {
        let _window = super::job_window(timeout);
        let _active = crate::backend::text_stop::active();
        let done = Arc::new(AtomicBool::new(false));
        ALARM.store(false, Ordering::Relaxed);
        let end = Instant::now() + timeout.max(Duration::from_secs(1));
        let end = deadline.map_or(end, |deadline| deadline.min(end));
        let sampler = {
            let done = Arc::clone(&done);
            std::thread::Builder::new()
                .name("talia-text-watch".into())
                .spawn(move || {
                    while !done.load(Ordering::Relaxed) {
                        if Instant::now() >= end {
                            ALARM.store(true, Ordering::Relaxed);
                            break;
                        }
                        std::thread::sleep(Duration::from_millis(20));
                    }
                })
                .ok()
        };
        let result = write();
        done.store(true, Ordering::Relaxed);
        ALARM.store(false, Ordering::Relaxed);
        if let Some(sampler) = sampler {
            let _ = sampler.join();
        }
        result
    })
}

pub(crate) fn check() -> Result<(), String> {
    super::check().map_err(|_| message())
}

fn message() -> String {
    if crate::trace::interrupted() {
        return format!("{INTERRUPT_PREFIX} by {}", crate::trace::interrupt_name());
    }
    if super::timed_out() {
        let seconds = super::WINDOW.get().map_or(0, |window| window.as_secs());
        return format!("{TIMEOUT_PREFIX} ({seconds} s): {LIMIT_LINE}");
    }
    format!("{DEADLINE_PREFIX}: {LIMIT_LINE}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_text_stop_reads_the_stop_state_only_inside_the_apalache_text() {
        let _window = super::super::job_window(Duration::from_secs(1));
        super::super::DEADLINE.set(Some(Instant::now()));
        assert!(crate::backend::text_stop::check_now().is_ok());
        assert!((0..10_000).all(|_| !crate::backend::text_stop::stopped()));
        let active = crate::backend::text_stop::active();
        let error = crate::backend::text_stop::check_now().unwrap_err();
        assert_eq!(text_stop(&error), Some(TextStop::Timeout), "{error}");
        drop(active);
        assert!(crate::backend::text_stop::check_now().is_ok());
    }
}
