#[cfg(feature = "native")]
use crate::clock::Instant;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "native")]
use std::sync::{Arc, atomic::AtomicBool};
#[cfg(feature = "native")]
use std::time::Duration;

#[cfg(target_os = "linux")]
use std::fs;

#[cfg(feature = "native")]
pub mod arena;
pub mod files;
#[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
pub mod mallinfo;
#[cfg(feature = "native")]
mod symbolic_watch;
#[cfg(feature = "native")]
mod test_watch;
#[cfg(feature = "native")]
pub(crate) use symbolic_watch::SymbolicWatch;
pub mod trim_watch;

pub const MIB: u64 = 1024 * 1024;
pub const GIB: u64 = 1024 * MIB;

pub const MIN_NATIVE_MB: usize = 16;
pub const MIN_TLC_MB: usize = 256;
pub const MIN_APALACHE_MB: usize = 2 * 1024;
pub const MIN_Z3_MB: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JvmBudget {
    pub total_mb: usize,
    pub heap_mb: usize,
    pub direct_mb: usize,
}

impl JvmBudget {
    fn tlc(total_mb: usize) -> Self {
        let heap_mb = total_mb.saturating_mul(3) / 4;
        Self {
            total_mb,
            heap_mb,
            direct_mb: total_mb - heap_mb,
        }
    }

    fn apalache(total_mb: usize) -> Self {
        let heap_mb = total_mb / 2;
        Self {
            total_mb,
            heap_mb,
            direct_mb: total_mb - heap_mb,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunBudget {
    pub total_mb: usize,
    pub native_mb: Option<usize>,
    pub tlc: Option<JvmBudget>,
    pub apalache: Option<JvmBudget>,
    pub z3_mb: Option<usize>,
}

impl RunBudget {
    pub fn for_engine(total_mb: usize, engine: &str) -> Result<Self, String> {
        let (native, tlc, apalache, z3) = match engine {
            "native" => (Some(total_mb), None, None, None),
            "tlc" => (None, Some(total_mb), None, None),
            "apalache" => (None, None, Some(total_mb), None),
            "symbolic" => (None, None, None, Some(total_mb)),
            "parity" => {
                let tlc = total_mb / 2;
                (Some(total_mb - tlc), Some(tlc), None, None)
            }
            "parity-symbolic" => {
                let z3 = total_mb / 2;
                (None, None, Some(total_mb - z3), Some(z3))
            }
            _ => return Err(format!("unknown checking engine {engine}")),
        };
        let minimum = match engine {
            "native" => MIN_NATIVE_MB,
            "tlc" => MIN_TLC_MB,
            "apalache" => MIN_APALACHE_MB,
            "symbolic" => MIN_Z3_MB,
            "parity" => 2 * MIN_NATIVE_MB.max(MIN_TLC_MB),
            "parity-symbolic" => 2 * MIN_APALACHE_MB.max(MIN_Z3_MB),
            _ => unreachable!(),
        };
        if total_mb < minimum
            || native.is_some_and(|value| value < MIN_NATIVE_MB)
            || tlc.is_some_and(|value| value < MIN_TLC_MB)
            || apalache.is_some_and(|value| value < MIN_APALACHE_MB)
            || z3.is_some_and(|value| value < MIN_Z3_MB)
        {
            return Err(format!(
                "memory budget of {total_mb} MB is too small for --engine {engine}; minimum is {minimum} MB"
            ));
        }
        Ok(Self {
            total_mb,
            native_mb: native,
            tlc: tlc.map(JvmBudget::tlc),
            apalache: apalache.map(JvmBudget::apalache),
            z3_mb: z3,
        })
    }
}

mod test_resident;
pub(crate) use test_resident::record_ram_expansion as record_test_ram_expansion;
pub use test_resident::test_spill_states;

static RESIDENT: AtomicU64 = AtomicU64::new(0);
static HIGH: AtomicU64 = AtomicU64::new(0);
static HIGH_EMITTED: AtomicU64 = AtomicU64::new(0);
const HIGH_STEP: u64 = 32 * MIB;
static START_RESIDENT: AtomicU64 = AtomicU64::new(0);
static EVICTION_PERMILLE: AtomicU64 = AtomicU64::new(750);

pub const EVICTION_DEFAULT: f64 = 0.75;
pub const EVICTION_RANGE: (f64, f64) = (0.10, 0.95);

pub fn set_eviction_ratio(ratio: f64) {
    EVICTION_PERMILLE.store((ratio * 1000.0).round() as u64, Ordering::Relaxed);
}

pub fn eviction_ratio() -> f64 {
    EVICTION_PERMILLE.load(Ordering::Relaxed) as f64 / 1000.0
}

pub fn eviction_share(limit: u64) -> u64 {
    limit / 1000 * EVICTION_PERMILLE.load(Ordering::Relaxed)
        + limit % 1000 * EVICTION_PERMILLE.load(Ordering::Relaxed) / 1000
}

static SPILL_AT: AtomicU64 = AtomicU64::new(0);
static STOPPED_AT: AtomicU64 = AtomicU64::new(0);

pub fn stopped_resident_bytes() -> Option<u64> {
    let resident = STOPPED_AT.load(Ordering::Relaxed);
    (resident != 0).then_some(resident)
}

mod resident;
pub use resident::read_resident_bytes;

#[cfg(target_os = "linux")]
pub fn read_file_resident_bytes() -> Option<u64> {
    let text = fs::read_to_string("/proc/self/statm").ok()?;
    let pages = text.split_whitespace().nth(2)?.parse::<u64>().ok()?;
    // SAFETY: sysconf reads a constant of the system.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    Some(pages.saturating_mul(u64::try_from(page).ok()?))
}

#[cfg(not(target_os = "linux"))]
pub fn read_file_resident_bytes() -> Option<u64> {
    None
}

pub fn near_limit() -> bool {
    let spill_at = SPILL_AT.load(Ordering::Relaxed);
    spill_due(test_resident::sample(spill_at), spill_at)
}

fn spill_due(resident: u64, spill_at: u64) -> bool {
    spill_at != 0 && resident > spill_at
}

#[cfg(feature = "native")]
fn note_high(resident: u64) {
    HIGH.fetch_max(resident, Ordering::Relaxed);
}

pub fn take_new_high() -> Option<u64> {
    let high = HIGH.load(Ordering::Relaxed);
    let emitted = HIGH_EMITTED.load(Ordering::Relaxed);
    (high >= emitted.saturating_add(HIGH_STEP)).then(|| {
        HIGH_EMITTED.store(high, Ordering::Relaxed);
        high
    })
}

pub fn start_resident() -> u64 {
    START_RESIDENT.load(Ordering::Relaxed)
}

pub fn near_limit_with(extra: u64) -> bool {
    let spill_at = SPILL_AT.load(Ordering::Relaxed);
    let resident = test_resident::sample(spill_at);
    spill_at != 0 && resident.saturating_add(extra) > spill_at
}

pub fn over_limit_with(extra: u64, limit: u64) -> bool {
    let spill_at = SPILL_AT.load(Ordering::Relaxed);
    let resident = test_resident::sample(spill_at);
    spill_at != 0 && resident.saturating_add(extra) > limit
}

#[cfg(test)]
pub(crate) static WATCH_FOR_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
pub(crate) fn set_watch_for_test(resident: u64, spill_at: u64) {
    RESIDENT.store(resident, Ordering::Relaxed);
    SPILL_AT.store(spill_at, Ordering::Relaxed);
}

pub fn spill_point() -> u64 {
    SPILL_AT.load(Ordering::Relaxed)
}

pub fn default_stop_mb() -> Result<usize, String> {
    let physical = physical_memory_bytes()?;
    let budget = physical / 10 * 9 / MIB;
    usize::try_from(budget).map_err(|_| "physical memory size does not fit this platform".into())
}

#[cfg(feature = "native")]
pub(crate) const WATCH_PERIOD: Duration = Duration::from_millis(10);
#[cfg(feature = "native")]
const STOP_GRACE: Duration = Duration::from_secs(60);

#[cfg(feature = "native")]
mod check_watch;
#[cfg(feature = "native")]
pub use check_watch::{CheckWatch, watch_check};

pub fn over_limit_hint(raise_limit: bool, exact: bool) -> &'static str {
    match (raise_limit, exact) {
        (true, true) => "raise --memory-limit, or run without --exact for less memory per state",
        (true, false) => "raise --memory-limit",
        (false, true) => "run without --exact for less memory per state",
        (false, false) => "",
    }
}

#[cfg(feature = "native")]
fn over_limit_message(resident: u64, limit_mb: usize, hint: &str) -> String {
    let message = format!(
        "the run stopped at its memory limit: resident memory {} MB is over the limit of {limit_mb} MB",
        resident / MIB
    );
    if hint.is_empty() {
        message
    } else {
        format!("{message}; {hint}")
    }
}

#[cfg(feature = "native")]
fn last_resort_message(resident: u64, limit_mb: usize, hard: u64, hint: &str) -> String {
    over_limit_message(
        resident,
        limit_mb,
        &format!(
            "the work in progress did not stop before the hard limit of {} MB (or within {} s), \
             so Talia ended the run at once and no job has a result{}{hint}",
            hard / MIB,
            STOP_GRACE.as_secs(),
            if hint.is_empty() { "" } else { "; " },
        ),
    )
}

#[cfg(feature = "native")]
static STOP_LEDGER: std::sync::OnceLock<fn(u64) -> serde_json::Value> = std::sync::OnceLock::new();

#[cfg(feature = "native")]
pub(crate) fn set_stop_ledger(ledger: fn(u64) -> serde_json::Value) {
    let _ = STOP_LEDGER.set(ledger);
}

pub fn hard_limit_bytes(limit: u64) -> u64 {
    limit.saturating_add((limit / 4).max(64 * MIB))
}

#[cfg(feature = "native")]
fn hard_stop(resident: u64, limit_mb: usize, hard: u64, hint: &str) {
    if !crate::trace::take_report_output() {
        return;
    }
    let message = last_resort_message(resident, limit_mb, hard, hint);
    eprintln!("error: {message}");
    let mut events = vec![(
        "memory_hard_stop",
        serde_json::json!({"resident_bytes": resident, "hard_bytes": hard, "limit_mb": limit_mb}),
    )];
    if let Some(ledger) = STOP_LEDGER.get() {
        events.push(("memory", ledger(resident)));
    }
    crate::observe::account::stop_at_last_resort(events);
    crate::observe::write_profile_at_last_resort("last-resort memory exit");
    crate::trace::print_fallback_report(&message);
    std::process::exit(1);
}

#[cfg(feature = "native")]
pub(crate) use test_watch::{stop_before_report_for_test, symbolic_growth_for_test};

#[cfg(feature = "native")]
pub fn watch_resident(limit_mb: usize, spill_mb: usize, hint: &'static str) -> Result<(), String> {
    start_resident_watch(limit_mb, spill_mb, hint, None, true).map(drop)
}

#[cfg(feature = "native")]
pub struct FallbackResidentWatch {
    done: Arc<AtomicBool>,
    thread: Option<std::thread::JoinHandle<()>>,
}

#[cfg(feature = "native")]
impl Drop for FallbackResidentWatch {
    fn drop(&mut self) {
        self.done.store(true, Ordering::Relaxed);
        if let Some(thread) = self.thread.take() {
            thread.thread().unpark();
            let _ = thread.join();
        }
    }
}

#[cfg(feature = "native")]
pub fn watch_z3_resident(limit_mb: usize) -> Result<FallbackResidentWatch, String> {
    let external = matches!(crate::symbolic::solver::configured_program(), Ok(Some(_)));
    let limit_mb = test_watch::limit(limit_mb);
    let done = Arc::new(AtomicBool::new(false));
    let thread = start_resident_watch(
        limit_mb,
        limit_mb,
        over_limit_hint(true, false),
        Some(Arc::clone(&done)),
        external,
    )?;
    Ok(FallbackResidentWatch {
        done,
        thread: Some(thread),
    })
}

#[cfg(feature = "native")]
fn start_resident_watch(
    limit_mb: usize,
    spill_mb: usize,
    hint: &'static str,
    done: Option<Arc<AtomicBool>>,
    first_stop: bool,
) -> Result<std::thread::JoinHandle<()>, String> {
    let limit_mb = test_watch::limit(limit_mb);
    let limit = (limit_mb as u64).saturating_mul(MIB);
    START_RESIDENT.store(read_resident_bytes().unwrap_or(0), Ordering::Relaxed);
    SPILL_AT.store((spill_mb as u64).saturating_mul(MIB), Ordering::Relaxed);
    let last_resort = hard_limit_bytes(limit);
    STOPPED_AT.store(0, Ordering::Relaxed);
    let spawned = std::thread::Builder::new()
        .name("talia-memory-watch".into())
        .spawn(move || {
            let mut stopped: Option<Instant> = None;
            let mut trim_watch = trim_watch::Watch::new();
            trim_watch::log_state();
            loop {
                if done
                    .as_ref()
                    .is_some_and(|done| done.load(Ordering::Relaxed))
                {
                    return;
                }
                let Some(resident) = read_resident_bytes() else {
                    return;
                };
                RESIDENT.store(resident, Ordering::Relaxed);
                note_high(resident);
                trim_watch.tick();
                #[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
                crate::explore::ledger::watch_sample(resident);
                if first_stop && resident > limit && stopped.is_none() {
                    #[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
                    crate::explore::ledger::stop_sample();
                    STOPPED_AT.store(resident, Ordering::Relaxed);
                    crate::trace::stop_for_memory(over_limit_message(resident, limit_mb, hint));
                }
                let now = Instant::now();
                stopped = over_limit_since(stopped, resident, limit, first_stop, now);
                if last_resort_due(resident, limit, last_resort, stopped, now) {
                    hard_stop(resident, limit_mb, last_resort, hint);
                    return;
                }
                std::thread::park_timeout(WATCH_PERIOD);
            }
        });
    watch_started(spawned)
}

#[cfg(feature = "native")]
fn watch_started(
    spawned: std::io::Result<std::thread::JoinHandle<()>>,
) -> Result<std::thread::JoinHandle<()>, String> {
    spawned.map_err(|error| {
        format!("cannot start the memory watch ({error}), so the memory limit cannot be applied")
    })
}

#[cfg(feature = "native")]
fn over_limit_since(
    since: Option<Instant>,
    resident: u64,
    limit: u64,
    keep: bool,
    now: Instant,
) -> Option<Instant> {
    match (resident > limit, since) {
        (true, None) => Some(now),
        (false, Some(_)) if !keep => None,
        (_, since) => since,
    }
}

#[cfg(feature = "native")]
fn last_resort_due(
    resident: u64,
    limit: u64,
    last_resort: u64,
    since: Option<Instant>,
    now: Instant,
) -> bool {
    resident > last_resort
        || since.is_some_and(|at| now.duration_since(at) > STOP_GRACE && resident > limit)
}

pub fn default_budget_mb() -> Result<usize, String> {
    let physical = physical_memory_bytes()?;
    let budget = physical / 4 * 3 / MIB;
    usize::try_from(budget).map_err(|_| "physical memory size does not fit this platform".into())
}

pub fn ram_bytes() -> Result<u64, String> {
    physical_memory_bytes()
}

mod platform;
use platform::free_disk_bytes;

fn physical_memory_bytes() -> Result<u64, String> {
    if let Some(mb) = crate::test_hook!("RAM_MB")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .filter(|&mb| mb > 0)
    {
        return Ok(mb.saturating_mul(MIB));
    }
    platform::physical_memory_bytes()
}

#[cfg(target_os = "linux")]
mod cgroup;

pub fn default_disk_budget_bytes(path: &Path) -> Result<u64, String> {
    let free = free_disk_bytes(path)?;
    let margin = GIB.max(free / 10);
    Ok(free.saturating_sub(margin))
}

#[cfg(test)]
#[path = "memory/tests.rs"]
mod tests;
