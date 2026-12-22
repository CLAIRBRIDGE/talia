use super::*;

static INTERRUPTED: AtomicBool = AtomicBool::new(false);
static SIGNAL: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

#[cfg(unix)]
extern "C" fn handle_sigint(signal: libc::c_int) {
    SIGNAL.store(signal, Ordering::SeqCst);
    INTERRUPTED.store(true, Ordering::SeqCst);
}

pub(crate) fn interrupt_name() -> &'static str {
    #[cfg(unix)]
    if SIGNAL.load(Ordering::SeqCst) == libc::SIGTERM {
        return "SIGTERM";
    }
    "Ctrl-C"
}

#[cfg(windows)]
unsafe extern "system" fn handle_console_interrupt(event: u32) -> i32 {
    const CTRL_C_EVENT: u32 = 0;
    if event == CTRL_C_EVENT {
        SIGNAL.store(1, Ordering::SeqCst);
        INTERRUPTED.store(true, Ordering::SeqCst);
        1
    } else {
        0
    }
}

pub fn prepare_interrupt_handler() -> Result<(), String> {
    INTERRUPTED.store(false, Ordering::SeqCst);
    SIGNAL.store(0, Ordering::SeqCst);
    *MEMORY_STOP.lock().unwrap() = None;
    MEMORY_NOTE_DONE.store(false, Ordering::SeqCst);
    #[cfg(unix)]
    {
        // SAFETY: the handler only stores to a lock-free atomic, which is signal-safe.
        let previous = unsafe {
            libc::signal(
                libc::SIGINT,
                handle_sigint as *const () as libc::sighandler_t,
            )
        };
        if previous == libc::SIG_ERR {
            return Err(format!(
                "cannot install SIGINT handler: {}",
                std::io::Error::last_os_error()
            ));
        }
        // SIGTERM is the ordinary non-interactive shutdown request. Treat it
        // like Ctrl-C so the active checker's dedicated process group is
        // stopped and reaped instead of leaving a TLC JVM behind.
        let previous = unsafe {
            libc::signal(
                libc::SIGTERM,
                handle_sigint as *const () as libc::sighandler_t,
            )
        };
        if previous == libc::SIG_ERR {
            return Err(format!(
                "cannot install SIGTERM handler: {}",
                std::io::Error::last_os_error()
            ));
        }
    }
    #[cfg(windows)]
    {
        #[link(name = "Kernel32")]
        unsafe extern "system" {
            fn SetConsoleCtrlHandler(
                handler: Option<unsafe extern "system" fn(u32) -> i32>,
                add: i32,
            ) -> i32;
        }
        // SAFETY: Windows retains this process-global function pointer until process exit.
        if unsafe { SetConsoleCtrlHandler(Some(handle_console_interrupt), 1) } == 0 {
            return Err(format!(
                "cannot install Ctrl-C handler: {}",
                std::io::Error::last_os_error()
            ));
        }
    }
    Ok(())
}

pub(crate) fn interrupted() -> bool {
    INTERRUPTED.load(Ordering::SeqCst) || SIGNAL.load(Ordering::SeqCst) != 0
}

pub fn interrupted_by_signal() -> bool {
    SIGNAL.load(Ordering::SeqCst) != 0 && !stopped_by_memory()
}

thread_local! {
    static REPLAYING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static RECONSTRUCTING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(crate) struct ReplayScope(bool);

impl ReplayScope {
    pub(crate) fn enter() -> Self {
        Self(REPLAYING.with(|replaying| replaying.replace(true)))
    }
}

impl Drop for ReplayScope {
    fn drop(&mut self) {
        REPLAYING.with(|replaying| replaying.set(self.0));
    }
}

pub(crate) struct ReconstructionScope(bool);

impl ReconstructionScope {
    pub(crate) fn enter() -> Self {
        Self(RECONSTRUCTING.with(|active| active.replace(true)))
    }
}

impl Drop for ReconstructionScope {
    fn drop(&mut self) {
        RECONSTRUCTING.with(|active| active.set(self.0));
    }
}

pub(crate) fn spawn_native<'scope, 'env, T: Send + 'scope>(
    scope: &'scope std::thread::Scope<'scope, 'env>,
    name: &'static str,
    work: impl FnOnce() -> T + Send + 'scope,
) -> Option<std::thread::ScopedJoinHandle<'scope, T>> {
    static FAILS: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    let fails = FAILS.get_or_init(|| crate::test_hook!("FAIL_SPAWN").ok());
    let spawned = if fails.as_deref() == Some(name) {
        Err(std::io::Error::new(
            std::io::ErrorKind::WouldBlock,
            crate::test_hook!(name "FAIL_SPAWN"),
        ))
    } else {
        #[cfg(feature = "counters")]
        let ledger_tag = match name {
            "talia-native-worker" | "talia-native-init" => crate::explore::ledger::Tag::Worker,
            "talia-native-publication" => crate::explore::ledger::Tag::Graph,
            _ => crate::explore::ledger::Tag::Other,
        };
        std::thread::Builder::new()
            .name(name.into())
            .stack_size(crate::explore::NATIVE_EVALUATION_STACK_BYTES)
            .spawn_scoped(scope, move || {
                #[cfg(feature = "counters")]
                let _ledger_scope = crate::explore::ledger::Scope::role(ledger_tag);
                let result = work();
                crate::explore::row_slab::release_thread_slab();
                result
            })
    };
    match spawned {
        Ok(handle) => Some(handle),
        Err(error) => {
            let mut stop = MEMORY_STOP
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if stop.is_none() && !interrupted() {
                *stop = Some(format!(
                    "the run stopped: the thread {name} could not start ({error}); the address \
                     space or the thread limit of the process is full: use fewer --workers"
                ));
            }
            drop(stop);
            INTERRUPTED.store(true, Ordering::SeqCst);
            None
        }
    }
}

pub(crate) fn stop_reaches_evaluation() -> bool {
    if REPLAYING.with(std::cell::Cell::get) {
        return false;
    }
    if RECONSTRUCTING.with(std::cell::Cell::get) {
        static INJECT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        static POLLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        if *INJECT.get_or_init(|| crate::test_hook!(os "MEMORY_DURING_RECONSTRUCTION").is_some())
            && POLLS.fetch_add(1, Ordering::Relaxed) == 1
        {
            stop_for_memory("memory limit reached during trace reconstruction".into());
            crate::observe::engine_event(
                "reconstruction_memory_stop",
                || serde_json::json!({ "poll": 2 }),
            );
        }
        return stopped_by_memory();
    }
    interrupted()
}

static MEMORY_STOP: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

pub fn stop_for_memory(message: String) {
    *MEMORY_STOP.lock().unwrap() = Some(message);
    INTERRUPTED.store(true, Ordering::SeqCst);
}

pub(crate) fn native_stop_error() -> String {
    MEMORY_STOP
        .lock()
        .unwrap()
        .clone()
        .unwrap_or_else(|| format!("native exploration interrupted by {}", interrupt_name()))
}

pub(crate) const LIVENESS_CUT_TIMEOUT: &str = "native exploration timed out. The search was \
     complete. The deadline passed while its liveness facts were written. Run it again with a \
     longer timeout.";

pub(crate) const LIVENESS_CUT_STOP: &str =
    ". The search was complete. The stop came while its liveness facts were written.";

static MEMORY_NOTE_DONE: AtomicBool = AtomicBool::new(false);

pub(crate) fn close_memory_stop_note() {
    if MEMORY_STOP.lock().unwrap().is_some() {
        MEMORY_NOTE_DONE.store(true, Ordering::SeqCst);
    }
}

pub(crate) fn add_memory_stop_note(note: impl FnOnce() -> String) {
    if MEMORY_STOP.lock().unwrap().is_none() || MEMORY_NOTE_DONE.swap(true, Ordering::SeqCst) {
        return;
    }
    let note = note();
    if let Some(message) = MEMORY_STOP.lock().unwrap().as_mut() {
        message.push_str(&note);
    }
}

pub fn clear_memory_stop() {
    let mut stop = MEMORY_STOP
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if stop.take().is_some() {
        INTERRUPTED.store(false, Ordering::SeqCst);
        MEMORY_NOTE_DONE.store(false, Ordering::SeqCst);
    }
}

pub fn stopped_by_memory() -> bool {
    MEMORY_STOP
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .is_some()
}

pub(crate) fn native_stop_reason() -> &'static str {
    if MEMORY_STOP.lock().unwrap().is_some() {
        MEMORY_STOP_REASON
    } else {
        "interrupted"
    }
}

pub const MEMORY_STOP_REASON: &str = "memory limit";

type FallbackReport = Box<dyn FnOnce(&str) -> String + Send>;

static FALLBACK_REPORT: std::sync::Mutex<Option<FallbackReport>> = std::sync::Mutex::new(None);
static REPORT_TAKEN: AtomicBool = AtomicBool::new(false);

pub fn prepare_fallback_report(render: impl FnOnce(&str) -> String + Send + 'static) {
    REPORT_TAKEN.store(false, Ordering::SeqCst);
    *FALLBACK_REPORT
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(Box::new(render));
}

pub fn take_report_output() -> bool {
    !REPORT_TAKEN.swap(true, Ordering::SeqCst)
}

pub fn print_fallback_report(message: &str) {
    let render = FALLBACK_REPORT
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .take();
    if let Some(render) = render {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        let _ = out.write_all(render(message).as_bytes());
        let _ = out.flush();
    }
}
