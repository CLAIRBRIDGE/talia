use std::any::Any;
use std::cell::RefCell;
use std::panic::{self, AssertUnwindSafe, PanicHookInfo};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, Once, PoisonError};

pub const INTERNAL_ERROR_EXIT: i32 = 70;
pub const UNCAUGHT_PANIC_EXIT: i32 = 101;

static SEEN: AtomicBool = AtomicBool::new(false);

pub fn internal_error_seen() -> bool {
    SEEN.load(Ordering::SeqCst)
}

#[derive(Default)]
pub struct Slot {
    first: Mutex<Option<String>>,
}

impl Slot {
    pub fn first(&self) -> Option<String> {
        self.first
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    fn record(&self, message: impl FnOnce() -> String) -> bool {
        let mut first = self.first.lock().unwrap_or_else(PoisonError::into_inner);
        SEEN.store(true, Ordering::SeqCst);
        if first.is_some() {
            return false;
        }
        *first = Some(message());
        true
    }
}

thread_local! {
    static CURRENT: RefCell<Option<Arc<Slot>>> = const { RefCell::new(None) };
}

pub fn current() -> Option<Arc<Slot>> {
    CURRENT.with(|current| current.borrow().clone())
}

pub fn note_poison() {
    if let Some(slot) = current() {
        slot.record(|| "a lock was poisoned by an earlier panic".to_string());
    }
    SEEN.store(true, Ordering::SeqCst);
}

fn describe(info: &PanicHookInfo<'_>) -> String {
    let text = payload_text(info.payload());
    match info.location() {
        Some(at) => format!("{text} at {}:{}:{}", at.file(), at.line(), at.column()),
        None => text,
    }
}

fn payload_text(payload: &(dyn Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_string()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "a panic with no message".to_string()
    }
}

fn install_hook() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if let Some(slot) = current()
                && !slot.record(|| describe(info))
            {
                return;
            }
            previous(info);
        }));
    });
}

pub fn internal_error(what: &str, detail: &str) -> String {
    format!(
        "internal error: {what} panicked: {detail}. This is a bug in Talia, not in the model; please report it with the command and this message"
    )
}

pub fn guarded<R>(slot: &Arc<Slot>, what: &str, body: impl FnOnce() -> R) -> Result<R, String> {
    install_hook();
    let outer = CURRENT.with(|current| current.borrow_mut().replace(Arc::clone(slot)));
    let result = panic::catch_unwind(AssertUnwindSafe(body));
    CURRENT.with(|current| *current.borrow_mut() = outer);
    result.map_err(|payload| {
        SEEN.store(true, Ordering::SeqCst);
        let detail = slot.first().unwrap_or_else(|| payload_text(&*payload));
        internal_error(what, &detail)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_guarded_panic_gives_its_message_with_file_and_line() {
        let slot = Arc::new(Slot::default());
        let message = guarded(&slot, "a test body", || -> () { panic!("boom one") }).unwrap_err();
        assert!(
            message.contains("internal error: a test body panicked: boom one at "),
            "{message}"
        );
        assert!(message.contains("panic_net.rs:"), "{message}");
        assert!(slot.first().unwrap().contains("boom one"));
        assert!(internal_error_seen());
    }

    #[test]
    fn a_later_panic_of_the_run_keeps_the_first_message() {
        let slot = Arc::new(Slot::default());
        let _ = guarded(&slot, "first", || -> () { panic!("the cause") });
        let message = guarded(&slot, "second", || -> () { panic!("a PoisonError") }).unwrap_err();
        assert!(message.contains("the cause"), "{message}");
        assert!(!message.contains("PoisonError"), "{message}");
    }

    #[test]
    #[should_panic(expected = "a panic outside the net")]
    fn a_panic_outside_the_net_still_fails_its_test() {
        let slot = Arc::new(Slot::default());
        let _ = guarded(&slot, "install", || ());
        panic!("a panic outside the net");
    }
}
