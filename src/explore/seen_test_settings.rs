use super::{Duration, Mutex, Path, fs};
use crate::explore::worker_panic::LockAny;
use std::sync::OnceLock;

fn read(name: &str) -> Option<String> {
    crate::test_hook::var(name)
        .ok()
        .filter(|value| !value.is_empty())
}

pub(in super::super) fn parent_append_fault(id: usize, pending_new: bool) -> Option<&'static str> {
    if pending_new {
        return fault_now("pending-parent-append")
            .then_some("injected failure appending pending parent row");
    }
    static ID: OnceLock<Option<usize>> = OnceLock::new();
    (*ID.get_or_init(|| {
        read(crate::test_hook!(name "FAIL_CONFIRM_PARENT_ID"))?
            .parse()
            .ok()
    }) == Some(id))
    .then_some("injected failure appending confirmation parent row")
}

pub(in super::super) fn move_at_states() -> Option<usize> {
    static VALUE: OnceLock<Option<usize>> = OnceLock::new();
    *VALUE
        .get_or_init(|| read(crate::test_hook!(name "SEEN_AT_STATES")).and_then(|v| v.parse().ok()))
}

pub(in super::super) fn ram_wide() -> Option<usize> {
    static VALUE: OnceLock<Option<usize>> = OnceLock::new();
    *VALUE.get_or_init(|| read(crate::test_hook!(name "RAM_WIDE")).and_then(|v| v.parse().ok()))
}

pub(in super::super) fn early_entry() -> Option<usize> {
    static VALUE: OnceLock<Option<usize>> = OnceLock::new();
    *VALUE.get_or_init(|| read(crate::test_hook!(name "SEEN_EARLY")).and_then(|v| v.parse().ok()))
}

pub(in super::super) fn ids_test() -> Option<bool> {
    static VALUE: OnceLock<Option<bool>> = OnceLock::new();
    *VALUE.get_or_init(
        || match read(crate::test_hook!(name "SEEN_IDS")).as_deref() {
            Some("check") => Some(true),
            Some("1") => Some(false),
            _ => None,
        },
    )
}

pub(in super::super) fn ids_check() -> bool {
    ids_test() == Some(true)
}

pub(in super::super) fn reads() -> Option<bool> {
    static VALUE: OnceLock<Option<bool>> = OnceLock::new();
    *VALUE.get_or_init(
        || match read(crate::test_hook!(name "SEEN_READS")).as_deref() {
            Some("pages") => Some(true),
            Some("sequence") => Some(false),
            _ => None,
        },
    )
}

pub(in super::super) fn fp_bits_refused(exact: bool) -> Option<String> {
    let value = read(crate::test_hook!(name "SEEN_FP_BITS"))?;
    (value != "16" || !exact).then(|| {
        format!(
            "the test setting {}={value} is refused: it takes 16, in exact mode only",
            crate::test_hook!(name "SEEN_FP_BITS")
        )
    })
}

pub(in super::super) fn fault(name: &str) -> Option<u64> {
    static VALUE: OnceLock<Option<(String, u64)>> = OnceLock::new();
    let value = VALUE.get_or_init(|| {
        let text = read(crate::test_hook!(name "SEEN_FAULT"))?;
        let (fault, at) = text.split_once(':').unwrap_or((&text, "1"));
        Some((fault.to_string(), at.parse().ok()?))
    });
    value
        .as_ref()
        .filter(|(fault, _)| fault == name)
        .map(|(_, at)| *at)
}

pub(in super::super) fn stop(phase: char) -> Option<String> {
    static VALUE: OnceLock<Option<String>> = OnceLock::new();
    static CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let value = VALUE.get_or_init(|| read(crate::test_hook!(name "SEEN_STOP")));
    let (at, what) = value.as_deref()?.split_once(':')?;
    let nth = at.strip_prefix(phase)?;
    if !nth.is_empty() {
        let calls = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
        (nth.parse::<u64>().ok()? == calls).then_some(())?;
    }
    Some(what.to_string())
}

pub(in super::super) fn suffix_probe() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED
        .get_or_init(|| read(crate::test_hook!(name "SEEN_STOP")).as_deref() == Some("S:memory"))
}

pub(in super::super) fn publication_probe() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED
        .get_or_init(|| read(crate::test_hook!(name "PUBLICATION_ORDER")).as_deref() == Some("1"))
}

pub(in super::super) fn observe_published_row(id: usize, fp: super::Fingerprint, path: &str) {
    observe_published_state(id, fp, path, false);
}

pub(in super::super) fn observe_published_state(
    id: usize,
    fp: super::Fingerprint,
    path: &str,
    stopped: bool,
) {
    if publication_probe() {
        crate::observe::engine_event("observed_publication", || {
            serde_json::json!({
                "id":id, "fp":[fp.0,fp.1], "path":path, "stopped":stopped
            })
        });
    }
}

pub(in super::super) fn fault_now(name: &str) -> bool {
    static CALLS: Mutex<Vec<(String, u64)>> = Mutex::new(Vec::new());
    let Some(at) = fault(name) else {
        return false;
    };
    let mut calls = CALLS.lock_any();
    let count = match calls.iter_mut().find(|(fault, _)| fault == name) {
        Some((_, count)) => count,
        None => {
            calls.push((name.to_string(), 0));
            &mut calls.last_mut().unwrap().1
        }
    };
    *count += 1;
    *count == at
}

pub(in super::super) fn damage_file(path: &Path, offset: u64) {
    use std::io::{Read, Seek, SeekFrom, Write};
    let _ = (|| -> std::io::Result<()> {
        let mut file = fs::OpenOptions::new().read(true).write(true).open(path)?;
        let mut byte = [0];
        file.seek(SeekFrom::Start(offset))?;
        file.read_exact(&mut byte)?;
        byte[0] ^= 0x5a;
        file.seek(SeekFrom::Start(offset))?;
        file.write_all(&byte)
    })();
}

pub(in super::super) fn stop_for_test(phase: char) {
    match stop(phase).as_deref() {
        None => {}
        Some("memory") => crate::trace::stop_for_memory(format!(
            "the memory limit was reached (test stop in phase {phase})"
        )),
        #[cfg(unix)]
        Some("interrupt") => {
            // SAFETY: raise only sends a signal to this process; its handler sets a flag.
            unsafe {
                libc::raise(libc::SIGINT);
            }
        }
        Some("panic") => panic!(
            "test panic in phase {phase} ({})",
            crate::test_hook!(name "SEEN_STOP")
        ),
        Some(delay) => {
            if let Ok(ms) = delay.parse() {
                std::thread::sleep(Duration::from_millis(ms));
            }
        }
    }
}
