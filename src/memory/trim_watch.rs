use crate::clock::Instant;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

pub const READ_EVERY: Duration = Duration::from_millis(50);
pub const READ_COST_FACTOR: u32 = 20;
pub const TRIM_EVERY: Duration = Duration::from_millis(200);

const MIB: u64 = 1 << 20;

static THRESHOLD: AtomicU64 = AtomicU64::new(0);

pub const GROWTH_DIVISOR: u64 = 2;

static SLAB_READER: std::sync::OnceLock<(fn() -> usize, usize)> = std::sync::OnceLock::new();

pub fn set_slab_reader(reader: fn() -> usize, slab_bytes: usize) {
    let _ = SLAB_READER.set((reader, slab_bytes));
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
pub fn resident_free_bytes(mapped_slabs: usize, slab_bytes: usize) -> Option<u64> {
    use std::io::Read;
    let mut buffer = [0u8; 8192];
    let length = std::fs::File::open("/proc/self/status")
        .ok()?
        .read(&mut buffer)
        .ok()?;
    let text = &buffer[..length];
    let number = |name: &[u8]| -> Option<u64> {
        let at = text.windows(name.len()).position(|window| window == name)?;
        Some(
            text[at + name.len()..]
                .iter()
                .skip_while(|byte| !byte.is_ascii_digit())
                .take_while(|byte| byte.is_ascii_digit())
                .fold(0u64, |number, byte| number * 10 + u64::from(byte - b'0')),
        )
    };
    let anonymous = number(b"RssAnon:")?.checked_mul(1024)?;
    let threads = number(b"Threads:").unwrap_or(u64::MAX / (slab_bytes as u64).max(1));
    let closed = (mapped_slabs as u64).saturating_sub(threads.saturating_mul(slab_bytes as u64));
    let info = super::mallinfo::read()?;
    let in_use = (info.uordblks as u64).saturating_add(info.hblkhd as u64);
    Some(anonymous.saturating_sub(in_use).saturating_sub(closed))
}

pub fn threshold_bytes(limit_mb: usize) -> u64 {
    ((limit_mb as u64).saturating_mul(MIB) / 10).min(256 * MIB) / 2
}

pub fn enable(limit_mb: usize) {
    THRESHOLD.store(threshold_bytes(limit_mb), Ordering::Relaxed);
}

pub fn due(free: u64, threshold: u64, residue: u64, since_last_trim: Option<Duration>) -> bool {
    threshold != 0
        && free > threshold
        && free.saturating_sub(residue) >= threshold / GROWTH_DIVISOR
        && since_last_trim.is_none_or(|elapsed| elapsed >= TRIM_EVERY)
}

#[derive(Default)]
pub struct Watch {
    last_read: Option<Instant>,
    last_cost: Duration,
    last_trim: Option<Instant>,
    residue: u64,
}

impl Watch {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn step(
        &mut self,
        now: Instant,
        threshold: u64,
        read_free: impl FnOnce() -> u64,
    ) -> Option<u64> {
        if threshold == 0 {
            return None;
        }
        if self
            .last_read
            .is_some_and(|at| now.duration_since(at) < self.read_interval())
        {
            return None;
        }
        self.last_read = Some(now);
        let started = Instant::now();
        let free = timed_read(read_free);
        self.last_cost = started.elapsed();
        let since = self.last_trim.map(|at| now.duration_since(at));
        due(free, threshold, self.residue, since).then_some(free)
    }

    pub fn read_interval(&self) -> Duration {
        READ_EVERY.max(self.last_cost * READ_COST_FACTOR)
    }

    pub fn trimmed(&mut self, now: Instant, residue: u64) {
        self.last_trim = Some(now);
        self.residue = residue;
    }

    pub fn tick(&mut self) {
        if !mallinfo_available() {
            return;
        }
        self.tick_with(|| free_bytes().unwrap_or(0), trim_now_watch);
    }

    pub fn tick_with(&mut self, read_free: impl FnOnce() -> u64 + Copy, trim: impl FnOnce(u64)) {
        let threshold = THRESHOLD.load(Ordering::Relaxed);
        if threshold == 0 || paused() {
            return;
        }
        let now = Instant::now();
        if let Some(free) = self.step(now, threshold, read_free) {
            trim(free);
            let started = Instant::now();
            let residue = timed_read(read_free);
            self.last_cost = started.elapsed();
            self.trimmed(Instant::now(), residue);
        }
    }
}

fn trim_now_watch(free: u64) {
    trim_now("watch", Some(free));
}

static SEARCH_RUNNING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

pub fn search_started() {
    SEARCH_RUNNING.store(true, Ordering::Relaxed);
}

pub fn search_ended() {
    SEARCH_RUNNING.store(false, Ordering::Relaxed);
}

pub fn paused() -> bool {
    !SEARCH_RUNNING.load(Ordering::Relaxed) || crate::trace::interrupted()
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
fn free_bytes() -> Option<u64> {
    let (slabs, slab_bytes) = SLAB_READER
        .get()
        .map_or((0, 2 << 20), |(reader, bytes)| (reader(), *bytes));
    if let Some(free) = resident_free_bytes(slabs, slab_bytes) {
        return Some(free);
    }
    super::mallinfo::read().map(|info| info.fordblks as u64)
}

#[cfg(not(all(feature = "native", target_os = "linux", target_env = "gnu")))]
fn free_bytes() -> Option<u64> {
    None
}

pub fn free_resident_now() -> Option<u64> {
    free_bytes()
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
pub fn trim_now(cause: &'static str, free_before: Option<u64>) -> Option<u64> {
    let started = Instant::now();
    let before = super::read_resident_bytes();
    // SAFETY: malloc_trim only returns free memory of the allocator to the system.
    unsafe {
        libc::malloc_trim(0);
    }
    let after = super::read_resident_bytes();
    let elapsed = started.elapsed();
    let released = before.unwrap_or(0).saturating_sub(after.unwrap_or(0));
    record(cause, elapsed, released);
    if cause == "watch" {
        WATCH_FALL.fetch_add(released, Ordering::AcqRel);
        WATCH_RAN.store(true, Ordering::Release);
    }
    crate::observe::engine_event("trim", || {
        let mut event = serde_json::json!({
            "cause": cause,
            "resident_before": before.unwrap_or(0),
            "resident_after": after.unwrap_or(0),
            "ms": crate::observe::ms(elapsed),
        });
        if let Some(free) = free_before {
            event["free_before"] = free.into();
        }
        event["reads"] = read_fields();
        event
    });
    after
}

#[cfg(not(all(feature = "native", target_os = "linux", target_env = "gnu")))]
pub fn trim_now(_cause: &'static str, _free_before: Option<u64>) -> Option<u64> {
    None
}

static WATCH_FALL: AtomicU64 = AtomicU64::new(0);
static WATCH_RAN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn take_trimmed() -> Option<u64> {
    WATCH_RAN
        .swap(false, Ordering::AcqRel)
        .then(|| WATCH_FALL.swap(0, Ordering::AcqRel))
}

static READS: AtomicU64 = AtomicU64::new(0);
static READ_NS: AtomicU64 = AtomicU64::new(0);
static READ_MAX_NS: AtomicU64 = AtomicU64::new(0);

fn timed_read(read: impl FnOnce() -> u64) -> u64 {
    let at = Instant::now();
    let free = read();
    let ns = at.elapsed().as_nanos() as u64;
    READS.fetch_add(1, Ordering::Relaxed);
    READ_NS.fetch_add(ns, Ordering::Relaxed);
    READ_MAX_NS.fetch_max(ns, Ordering::Relaxed);
    free
}

pub fn read_fields() -> serde_json::Value {
    serde_json::json!({
        "free_reads": READS.load(Ordering::Relaxed),
        "free_read_ms": READ_NS.load(Ordering::Relaxed) as f64 / 1e6,
        "free_read_max_ms": READ_MAX_NS.load(Ordering::Relaxed) as f64 / 1e6,
    })
}

static TOTALS: Mutex<BTreeMap<&'static str, (u64, u64, u64)>> = Mutex::new(BTreeMap::new());

pub fn record(cause: &'static str, elapsed: Duration, released: u64) {
    let mut totals = TOTALS.lock().unwrap_or_else(|e| e.into_inner());
    let entry = totals.entry(cause).or_insert((0, 0, 0));
    entry.0 += 1;
    entry.1 += elapsed.as_nanos() as u64;
    entry.2 += released;
}

pub fn summary() -> serde_json::Value {
    let totals = TOTALS.lock().unwrap_or_else(|e| e.into_inner());
    let rows: Vec<serde_json::Value> = totals
        .iter()
        .map(|(cause, (count, ns, bytes))| {
            serde_json::json!({ "cause": cause, "count": count, "ms": *ns as f64 / 1e6, "bytes_returned": bytes })
        })
        .collect();
    serde_json::Value::Array(rows)
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
fn mallinfo_available() -> bool {
    super::mallinfo::available()
}

#[cfg(not(all(feature = "native", target_os = "linux", target_env = "gnu")))]
fn mallinfo_available() -> bool {
    false
}

#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
fn mallinfo_state() -> &'static str {
    super::mallinfo::state()
}

#[cfg(not(all(feature = "native", target_os = "linux", target_env = "gnu")))]
fn mallinfo_state() -> &'static str {
    "not available"
}

pub fn state() -> serde_json::Value {
    state_for(THRESHOLD.load(Ordering::Relaxed))
}

fn state_for(threshold: u64) -> serde_json::Value {
    let (state, reason) = if threshold == 0 {
        ("off", Some("not enabled"))
    } else if !mallinfo_available() {
        ("off", Some("mallinfo2 not available"))
    } else {
        ("on", None)
    };
    serde_json::json!({
        "state": state,
        "reason": reason,
        "mallinfo2": mallinfo_state(),
    })
}

pub fn log_state() {
    crate::observe::engine_event("trim_watch", || {
        let mut event = state();
        event["watch_threshold"] = THRESHOLD.load(Ordering::Relaxed).into();
        event
    });
}

pub fn log_summary() {
    crate::observe::engine_event(
        "trim_summary",
        || serde_json::json!({ "watch_threshold": THRESHOLD.load(Ordering::Relaxed), "watch": state(), "by_cause": summary(), "reads": read_fields() }),
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn without_mallinfo2_the_watch_is_off_and_says_why() {
        #[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
        super::super::mallinfo::force_missing(true);
        let off = state_for(30 * MIB);
        let free = free_resident_now();
        let mut watch = Watch::new();
        watch.tick();
        #[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
        super::super::mallinfo::force_missing(false);
        assert_eq!(off["state"], "off");
        assert_eq!(off["reason"], "mallinfo2 not available");
        assert_eq!(off["mallinfo2"], "not available");
        assert_eq!(free, None);
        assert_eq!(watch.last_read, None);
        assert_eq!(state_for(0)["reason"], "not enabled");
        #[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
        {
            let restored = state_for(30 * MIB);
            let has_symbol =
                unsafe { !libc::dlsym(libc::RTLD_DEFAULT, c"mallinfo2".as_ptr()).is_null() };
            assert_eq!(super::super::mallinfo::available(), has_symbol);
            if has_symbol {
                assert_eq!(restored["state"], "on");
                assert!(restored["reason"].is_null());
                assert_eq!(restored["mallinfo2"], "available");
            } else {
                assert_eq!(restored["state"], "off");
                assert_eq!(restored["reason"], "mallinfo2 not available");
                assert_eq!(restored["mallinfo2"], "not available");
            }
        }
    }

    #[test]
    fn the_threshold_is_half_of_the_ceiling_of_rule_18() {
        assert_eq!(threshold_bytes(600), 30 * MIB);
        assert_eq!(threshold_bytes(256), 256 * MIB / 10 / 2);
        assert_eq!(threshold_bytes(10_000), 128 * MIB);
    }

    #[test]
    fn the_watch_trims_over_the_threshold_and_not_below_it() {
        let threshold = 30 * MIB;
        assert!(!due(threshold, threshold, 0, None));
        assert!(!due(threshold - 1, threshold, 0, None));
        assert!(due(threshold + 1, threshold, 0, None));
        assert!(!due(100 * MIB, 0, 0, None));
        assert!(!due(54 * MIB, threshold, 40 * MIB, None));
        assert!(due(55 * MIB, threshold, 40 * MIB, None));
        let start = Instant::now();
        let mut watch = Watch::new();
        assert_eq!(watch.step(start, threshold, || 10 * MIB), None);
        assert_eq!(
            watch.step(start + READ_EVERY, threshold, || 31 * MIB),
            Some(31 * MIB)
        );
    }

    #[test]
    fn the_next_read_waits_for_twenty_times_the_last_one() {
        let threshold = 30 * MIB;
        let start = Instant::now();
        let mut watch = Watch::new();
        let slow = || {
            std::thread::sleep(Duration::from_millis(10));
            MIB
        };
        assert_eq!(watch.step(start, threshold, slow), None);
        let interval = watch.last_cost * 20;
        assert!(interval >= Duration::from_millis(200));
        assert_eq!(watch.read_interval(), interval);
        let deadline = start + interval;
        let early = || panic!("a read came within 20 times the last one");
        let before = deadline - Duration::from_nanos(1);
        assert_eq!(watch.step(before, threshold, early), None);
        let mut reads = 0;
        assert_eq!(
            watch.step(deadline, threshold, || {
                reads += 1;
                MIB
            }),
            None
        );
        assert_eq!(reads, 1);
        assert_eq!(
            watch.read_interval(),
            READ_EVERY.max(watch.last_cost * READ_COST_FACTOR)
        );
    }

    #[test]
    fn the_watch_reads_nothing_while_it_is_paused() {
        use std::cell::Cell;
        if crate::trace::interrupted() {
            return;
        }
        let reads = Cell::new(0u32);
        let read = || {
            reads.set(reads.get() + 1);
            0
        };
        THRESHOLD.store(30 * MIB, Ordering::Relaxed);
        search_started();
        let mut watch = Watch::new();
        watch.tick_with(read, |_| {});
        assert_eq!(reads.get(), 1, "a running search is read");
        search_ended();
        let mut watch = Watch::new();
        watch.tick_with(read, |_| {});
        watch.tick_with(read, |_| {});
        assert_eq!(reads.get(), 1, "a read came after the end of the search");
        search_started();
        THRESHOLD.store(0, Ordering::Relaxed);
    }

    #[test]
    fn no_two_trims_come_within_200_ms() {
        let threshold = 30 * MIB;
        let start = Instant::now();
        let mut watch = Watch::new();
        let mut trims = 0;
        for k in 0..=20u32 {
            let now = start + READ_EVERY * k;
            if watch.step(now, threshold, || 40 * MIB).is_some() {
                watch.trimmed(now, 0);
                trims += 1;
                assert!(trims == 1 || k % 4 == 0, "trim at k={k}");
            }
        }
        assert_eq!(trims, 6, "a trim at 0, 200, 400, 600, 800 and 1000 ms");
        let mut again = Watch::new();
        assert_eq!(again.step(start, threshold, || 40 * MIB), Some(40 * MIB));
        assert_eq!(
            again.step(start + Duration::from_millis(10), threshold, || panic!(
                "read"
            )),
            None
        );
    }

    #[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
    #[test]
    fn the_resident_free_memory_is_read_and_is_less_than_the_anonymous_memory() {
        if !super::super::mallinfo::available() {
            assert_eq!(resident_free_bytes(0, 2 << 20), None);
            return;
        }
        let free = resident_free_bytes(0, 2 << 20).expect("glibc with mallinfo2 and /proc");
        let resident = super::super::read_resident_bytes().unwrap();
        assert!(free < resident, "{free} {resident}");
        assert!(resident_free_bytes(usize::MAX / 2, 2 << 20).unwrap() <= free);
    }

    #[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
    #[test]
    fn a_join_takes_the_watch_trims_once() {
        let _ = take_trimmed();
        assert_eq!(take_trimmed(), None);
        trim_now("watch", None);
        assert!(take_trimmed().is_some());
        assert_eq!(take_trimmed(), None);
        trim_now("join", None);
        assert_eq!(take_trimmed(), None);
    }

    #[test]
    fn the_totals_count_by_cause() {
        record("test-cause", Duration::from_millis(2), 5 << 20);
        record("test-cause", Duration::from_millis(3), 1 << 20);
        let rows = summary();
        let row = rows
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["cause"] == "test-cause")
            .unwrap();
        assert_eq!(row["count"], 2);
        assert_eq!(row["bytes_returned"], 6u64 << 20);
    }
}
