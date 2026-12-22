#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_step {
    ($($tokens:tt)*) => {};
}
#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(feature = "spec-trace")]
macro_rules! spec_step {
    ($action:literal $(, $field:ident = $value:expr)* $(,)?) => {
        $crate::spec_trace::record(
            $action,
            &[$((stringify!($field), $crate::spec_trace::Field::from($value).0)),*],
        )
    };
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_expand_step {
    ($($tokens:tt)*) => {};
}
#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(feature = "spec-trace")]
macro_rules! spec_expand_step {
    ($action:literal, $stage:literal $(, $field:ident = $value:expr)* $(,)?) => {
        if $crate::spec_trace::take_expand_stage($stage) {
            $crate::spec_trace::spec_step!($action $(, $field = $value)*);
        }
    };
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_path {
    ($($tokens:tt)*) => {};
}
#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(feature = "spec-trace")]
macro_rules! spec_path {
    ($name:literal $(, $field:ident = $value:expr)* $(,)?) => {
        $crate::spec_trace::path_taken(
            $name,
            &[$((stringify!($field), $crate::spec_trace::Field::from($value).0)),*],
        )
    };
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_state {
    ($($tokens:tt)*) => {};
}
#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(feature = "spec-trace")]
macro_rules! spec_state {
    ($hash:expr, $bytes:expr) => {
        $crate::spec_trace::record_state($hash, $bytes)
    };
}

#[cfg(feature = "native")]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_edge_threshold {
    () => {
        8192
    };
}
#[cfg(feature = "native")]
#[cfg(feature = "spec-trace")]
macro_rules! spec_edge_threshold {
    () => {
        $crate::spec_trace::edge_threshold()
    };
}

#[cfg(feature = "native")]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_thread {
    ($($tokens:tt)*) => {};
}
#[cfg(feature = "native")]
#[cfg(feature = "spec-trace")]
macro_rules! spec_thread {
    ($index:expr) => {
        $crate::spec_trace::set_thread($index)
    };
}

#[cfg(feature = "native")]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_expand_begin {
    ($($tokens:tt)*) => {};
}
#[cfg(feature = "native")]
#[cfg(feature = "spec-trace")]
macro_rules! spec_expand_begin {
    () => {
        $crate::spec_trace::reset_expand_stage()
    };
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(not(feature = "spec-trace"))]
macro_rules! spec_run {
    ($($tokens:tt)*) => {};
}
#[cfg(any(feature = "native", target_arch = "wasm32"))]
#[cfg(feature = "spec-trace")]
macro_rules! spec_run {
    ($($field:ident = $value:expr),* $(,)?) => {
        let _spec_trace_run = $crate::spec_trace::begin(
            &[$((stringify!($field), $crate::spec_trace::Field::from($value).0)),*],
        );
    };
}

#[cfg(feature = "native")]
pub(crate) use {spec_edge_threshold, spec_expand_begin, spec_thread};
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) use {spec_expand_step, spec_path, spec_run, spec_state, spec_step};

#[cfg(feature = "spec-trace")]
pub(crate) use writer::*;

#[cfg(feature = "spec-trace")]
mod writer {
    use std::cell::{Cell, RefCell};
    use std::fmt::Write as _;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::{Arc, Mutex, PoisonError};

    pub(crate) struct Field(pub i64);
    impl From<bool> for Field {
        fn from(value: bool) -> Self {
            Self(i64::from(value))
        }
    }
    impl From<usize> for Field {
        fn from(value: usize) -> Self {
            Self(value as i64)
        }
    }
    impl From<u64> for Field {
        fn from(value: u64) -> Self {
            Self(value as i64)
        }
    }
    impl From<i64> for Field {
        fn from(value: i64) -> Self {
            Self(value)
        }
    }

    struct Entry {
        seq: u64,
        thread: i64,
        action: &'static str,
        fields: Vec<(&'static str, i64)>,
        bytes: Option<String>,
    }
    type Buffer = Arc<Mutex<Vec<Entry>>>;

    static SEQ: AtomicU64 = AtomicU64::new(0);
    static ACTIVE: AtomicBool = AtomicBool::new(false);
    static NEXT_RUN: AtomicU64 = AtomicU64::new(0);
    static BUFFERS: Mutex<Vec<Buffer>> = Mutex::new(Vec::new());

    thread_local! {
        static THREAD: Cell<i64> = const { Cell::new(-1) };
        static EXPAND_STAGE: Cell<u8> = const { Cell::new(0) };
        static BUFFER: RefCell<Option<Buffer>> = const { RefCell::new(None) };
    }

    static ATOMIC_SECTION: Mutex<()> = Mutex::new(());

    pub(crate) fn atomic_section() -> std::sync::MutexGuard<'static, ()> {
        ATOMIC_SECTION
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    pub(crate) fn path_taken(name: &str, fields: &[(&'static str, i64)]) {
        use std::io::Write as _;
        let Ok(path) = std::env::var("TALIA_SPEC_TRACE_LOG") else {
            return;
        };
        let mut line = format!("{{\"path\":\"{name}\"");
        for (field, value) in fields {
            let _ = write!(line, ",\"{field}\":{value}");
        }
        line.push_str("}\n");
        let file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(format!("{path}.paths"));
        if let Err(error) = file.and_then(|mut file| file.write_all(line.as_bytes())) {
            eprintln!("spec-trace: cannot write {path}.paths: {error}");
        }
    }

    pub(crate) fn set_thread(index: usize) {
        THREAD.set(index as i64);
    }

    pub(crate) fn reset_expand_stage() {
        EXPAND_STAGE.set(0);
    }

    pub(crate) fn take_expand_stage(stage: u8) -> bool {
        let take = THREAD.get() >= 0 && EXPAND_STAGE.get() == stage;
        if take {
            EXPAND_STAGE.set(stage + 1);
        }
        take
    }

    pub(crate) fn record(action: &'static str, fields: &[(&'static str, i64)]) {
        push(action, fields, None);
    }

    pub(crate) fn record_state(hash: u64, bytes: &[u8]) {
        if ACTIVE.load(Ordering::SeqCst) {
            let hex = bytes.iter().fold(String::new(), |mut hex, byte| {
                let _ = write!(hex, "{byte:02x}");
                hex
            });
            push("#state", &[("hash", hash as i64)], Some(hex));
        }
    }

    pub(crate) fn edge_threshold() -> usize {
        std::env::var("TALIA_SPEC_TRACE_EDGE_THRESHOLD")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .map_or(8192, |value| value.max(1))
    }

    fn push(action: &'static str, fields: &[(&'static str, i64)], bytes: Option<String>) {
        if !ACTIVE.load(Ordering::SeqCst) {
            return;
        }
        let seq = SEQ.fetch_add(1, Ordering::SeqCst);
        let entry = Entry {
            seq,
            thread: THREAD.get(),
            action,
            fields: fields.to_vec(),
            bytes,
        };
        BUFFER.with(|buffer| {
            buffer
                .borrow_mut()
                .get_or_insert_with(|| {
                    let new = Buffer::default();
                    BUFFERS
                        .lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .push(Arc::clone(&new));
                    new
                })
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(entry);
        });
    }

    pub(crate) struct Run(Option<String>);

    pub(crate) fn begin(fields: &[(&'static str, i64)]) -> Run {
        let Ok(path) = std::env::var("TALIA_SPEC_TRACE_LOG") else {
            return Run(None);
        };
        let run = NEXT_RUN.fetch_add(1, Ordering::SeqCst);
        SEQ.store(0, Ordering::SeqCst);
        ACTIVE.store(true, Ordering::SeqCst);
        record("#run", fields);
        Run(Some(format!("{path}.{run}.jsonl")))
    }

    impl Drop for Run {
        fn drop(&mut self) {
            let Some(path) = self.0.take() else {
                return;
            };
            ACTIVE.store(false, Ordering::SeqCst);
            let mut entries = Vec::new();
            for buffer in BUFFERS
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
            {
                entries.append(&mut buffer.lock().unwrap_or_else(PoisonError::into_inner));
            }
            entries.sort_by_key(|entry| entry.seq);
            let mut text = String::new();
            for entry in entries {
                let _ = write!(
                    text,
                    "{{\"seq\":{},\"thread\":{},\"action\":\"{}\"",
                    entry.seq, entry.thread, entry.action
                );
                for (name, value) in entry.fields {
                    let _ = write!(text, ",\"{name}\":{value}");
                }
                if let Some(bytes) = entry.bytes {
                    let _ = write!(text, ",\"bytes\":\"{bytes}\"");
                }
                text.push_str("}\n");
            }
            if let Err(error) = std::fs::write(&path, text) {
                eprintln!("spec-trace: cannot write {path}: {error}");
            }
        }
    }
}
