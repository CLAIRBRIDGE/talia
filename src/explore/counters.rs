macro_rules! counters {
    ($($name:ident),* $(,)?) => {
        #[cfg(feature = "counters")]
        #[allow(non_upper_case_globals)]
        pub mod slots {
            use std::sync::atomic::AtomicU64;
            $(pub static $name: AtomicU64 = AtomicU64::new(0);)*
            pub static ALL: &[(&str, &AtomicU64)] = &[$((stringify!($name), &$name)),*];
        }
    };
}

counters!(
    intern_values_hit,
    intern_values_miss,
    intern_string_hit,
    intern_string_miss,
    intern_symbols_hit,
    intern_symbols_miss,
    set_from_sorted,
    map_from_sorted,
    alloc_calls,
    alloc_bytes,
    eval_node_calls,
    user_function_calls,
    user_function_memo_hits,
    state_decodes,
    state_encodes,
    state_encode_bytes,
    successor_classifications,
    classification_cache_hits,
    action_guard_evals,
    action_body_evals,
    invariant_evals,
    invariant_memo_hits,
    property_checks,
    property_checks_successor,
    derived_lookups,
    derived_recomputes,
    environment_creations,
    leads_to_clauses,
    leads_to_components,
    leads_to_canonical_failures,
    leads_to_clear_rejects,
    leads_to_joined_prefixes,
    leads_to_fallbacks,
    leads_to_fallback_tableau_states,
    spill_pool_hits,
    spill_pool_misses,
    spill_depth_1,
    spill_depth_2,
    spill_depth_3,
    spill_depth_4,
    spill_depth_5,
    spill_depth_6_or_more,
    state_pool_hits,
    state_pool_misses,
    state_pool_peak,
    state_pool_full,
);

#[macro_export]
macro_rules! count {
    ($name:ident) => {
        $crate::count!($name, 1)
    };
    ($name:ident, $n:expr) => {{
        #[cfg(feature = "counters")]
        $crate::explore::counters::slots::$name
            .fetch_add(($n) as u64, std::sync::atomic::Ordering::Relaxed);
    }};
}

#[cfg(feature = "counters")]
pub fn print(transitions: u64, states: u64) {
    use std::sync::atomic::Ordering;
    let per = |total: u64, by: u64| {
        if by == 0 {
            0.0
        } else {
            total as f64 / by as f64
        }
    };
    eprintln!("COUNT transitions {transitions} states {states}");
    for (name, slot) in slots::ALL {
        let total = slot.load(Ordering::Relaxed);
        eprintln!(
            "COUNT {name} {total} {:.3} {:.3}",
            per(total, transitions),
            per(total, states)
        );
    }
    sites::print();
    intern_sites::print(states);
    exprs::print(transitions, states);
}

#[cfg(feature = "counters")]
pub(super) mod exprs;

#[cfg(feature = "counters")]
mod sites {
    use std::cell::Cell;
    use std::collections::HashMap;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU8, Ordering};

    const EVERY: u64 = 1000;
    const FRAMES: usize = 6;
    const TOP: usize = 15;

    static STATE: AtomicU8 = AtomicU8::new(0);
    static SAMPLES: Mutex<Option<HashMap<String, u64>>> = Mutex::new(None);

    thread_local! {
        static BUSY: Cell<bool> = const { Cell::new(false) };
    }

    #[inline]
    pub fn note(n: u64) {
        if n % EVERY != 0 || STATE.load(Ordering::Relaxed) == 1 {
            return;
        }
        let Ok(busy) = BUSY.try_with(|b| b.replace(true)) else {
            return;
        };
        if busy {
            return;
        }
        if STATE.load(Ordering::Relaxed) == 0 {
            let on = std::env::var_os("TALIA_COUNT_ALLOC_SITES").is_some();
            STATE.store(if on { 2 } else { 1 }, Ordering::Relaxed);
        }
        if STATE.load(Ordering::Relaxed) == 2 {
            let key = stack_key(&std::backtrace::Backtrace::force_capture().to_string());
            if let Ok(mut map) = SAMPLES.lock() {
                *map.get_or_insert_with(HashMap::new).entry(key).or_insert(0) += 1;
            }
        }
        let _ = BUSY.try_with(|b| b.set(false));
    }

    pub(super) fn stack_key(text: &str) -> String {
        stack_key_n(text, FRAMES)
    }

    pub(super) fn stack_key_n(text: &str, limit: usize) -> String {
        let mut frames: Vec<String> = Vec::new();
        let mut lines = text.lines().peekable();
        while let Some(line) = lines.next() {
            let Some((index, symbol)) = line.trim_start().split_once(": ") else {
                continue;
            };
            if index.parse::<usize>().is_err() {
                continue;
            }
            let at = match lines.peek() {
                Some(next) if next.trim_start().starts_with("at ") => {
                    let at = next.trim_start()[3..].to_string();
                    lines.next();
                    Some(at)
                }
                _ => None,
            };
            if !symbol.contains("talia::") || symbol.contains("talia::explore::counters") {
                continue;
            }
            let symbol = match symbol.rfind("::h") {
                Some(cut) if symbol.len() - cut == 19 => &symbol[..cut],
                _ => symbol,
            };
            frames.push(match at {
                Some(at) => format!("{symbol} ({})", short_path(&at)),
                None => symbol.to_string(),
            });
            if frames.len() == limit {
                break;
            }
        }
        if frames.is_empty() {
            "(no talia frame)".to_string()
        } else {
            frames.join(" <- ")
        }
    }

    fn short_path(at: &str) -> &str {
        at.find("src/").map_or(at, |i| &at[i..])
    }

    pub fn print() {
        if STATE.load(Ordering::Relaxed) != 2 {
            return;
        }
        let _ = BUSY.try_with(|b| b.set(true));
        let map = SAMPLES
            .lock()
            .ok()
            .and_then(|mut m| m.take())
            .unwrap_or_default();
        let total: u64 = map.values().sum();
        let mut rows: Vec<(String, u64)> = map.into_iter().collect();
        rows.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        eprintln!("COUNT_SITE samples {total} every {EVERY}");
        for (rank, (key, n)) in rows.iter().take(TOP).enumerate() {
            eprintln!("COUNT_SITE {} {n} {key}", rank + 1);
        }
        let _ = BUSY.try_with(|b| b.set(false));
    }
}

#[cfg(feature = "counters")]
pub mod intern_sites {
    use std::collections::HashMap;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};

    const EVERY: u64 = 1000;
    const FRAMES: usize = 8;
    const TOP: usize = 15;
    const BUCKETS: [&str; 9] = ["0", "1", "2", "3", "4", "5-8", "9-16", "17-64", "65+"];

    static STATE: AtomicU8 = AtomicU8::new(0);
    static CALLS: AtomicU64 = AtomicU64::new(0);
    static HIT: [AtomicU64; 9] = [const { AtomicU64::new(0) }; 9];
    static MISS: [AtomicU64; 9] = [const { AtomicU64::new(0) }; 9];

    #[derive(Default)]
    struct Row {
        hits: u64,
        misses: u64,
        length: u64,
    }
    static SAMPLES: Mutex<Option<HashMap<String, Row>>> = Mutex::new(None);

    fn bucket(length: usize) -> usize {
        match length {
            0..=4 => length,
            5..=8 => 5,
            9..=16 => 6,
            17..=64 => 7,
            _ => 8,
        }
    }

    #[inline]
    pub fn note(length: usize, hit: bool) {
        let state = STATE.load(Ordering::Relaxed);
        if state == 1 {
            return;
        }
        if state == 0 {
            let on = std::env::var_os("TALIA_COUNT_INTERN_SITES").is_some();
            STATE.store(if on { 2 } else { 1 }, Ordering::Relaxed);
            if !on {
                return;
            }
        }
        let b = bucket(length);
        if hit {
            HIT[b].fetch_add(1, Ordering::Relaxed);
        } else {
            MISS[b].fetch_add(1, Ordering::Relaxed);
        }
        if CALLS.fetch_add(1, Ordering::Relaxed) % EVERY != 0 {
            return;
        }
        let text = std::backtrace::Backtrace::force_capture().to_string();
        let key = super::sites::stack_key_n(&text, FRAMES);
        if let Ok(mut map) = SAMPLES.lock() {
            let row = map.get_or_insert_with(HashMap::new).entry(key).or_default();
            if hit {
                row.hits += 1;
            } else {
                row.misses += 1;
            }
            row.length += length as u64;
        }
    }

    pub fn print(states: u64) {
        if STATE.load(Ordering::Relaxed) != 2 {
            return;
        }
        let per = |n: u64| {
            if states == 0 {
                0.0
            } else {
                n as f64 / states as f64
            }
        };
        let calls = CALLS.load(Ordering::Relaxed);
        eprintln!("COUNT_INTERN_LEN calls {calls} (bucket hits misses per_state)");
        for (i, name) in BUCKETS.iter().enumerate() {
            let (h, m) = (
                HIT[i].load(Ordering::Relaxed),
                MISS[i].load(Ordering::Relaxed),
            );
            eprintln!("COUNT_INTERN_LEN {name} {h} {m} {:.3}", per(h + m));
        }
        let map = SAMPLES
            .lock()
            .ok()
            .and_then(|mut m| m.take())
            .unwrap_or_default();
        let total: u64 = map.values().map(|r| r.hits + r.misses).sum();
        let mut rows: Vec<(String, Row)> = map.into_iter().collect();
        rows.sort_by(|a, b| {
            (b.1.hits + b.1.misses)
                .cmp(&(a.1.hits + a.1.misses))
                .then_with(|| a.0.cmp(&b.0))
        });
        eprintln!(
            "COUNT_INTERN_SITE samples {total} every {EVERY} (rank samples per_state hits misses mean_len site)"
        );
        for (rank, (key, row)) in rows.iter().take(TOP).enumerate() {
            let n = row.hits + row.misses;
            eprintln!(
                "COUNT_INTERN_SITE {} {n} {:.2} {} {} {:.1} {key}",
                rank + 1,
                per(n * EVERY),
                row.hits,
                row.misses,
                row.length as f64 / n as f64
            );
        }
    }
}

#[cfg(feature = "counters")]
static LEDGER: super::ledger::LedgerAllocator = super::ledger::LedgerAllocator;

#[cfg(feature = "counters")]
pub struct CountingAllocator;

#[cfg(feature = "counters")]
// SAFETY: every call forwards to System unchanged; only counters are added.
unsafe impl std::alloc::GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        sites::note(slots::alloc_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
        crate::count!(alloc_bytes, layout.size());
        // SAFETY: forwarded from the caller's contract.
        unsafe { LEDGER.alloc(layout, false) }
    }
    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        sites::note(slots::alloc_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
        crate::count!(alloc_bytes, layout.size());
        // SAFETY: forwarded from the caller's contract; calloc keeps untouched pages out of memory.
        unsafe { LEDGER.alloc(layout, true) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
        // SAFETY: forwarded from the caller's contract.
        unsafe { LEDGER.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: std::alloc::Layout, new: usize) -> *mut u8 {
        sites::note(slots::alloc_calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
        crate::count!(alloc_bytes, new);
        // SAFETY: forwarded from the caller's contract.
        unsafe { LEDGER.realloc(ptr, layout, new) }
    }
}

#[cfg(feature = "counters")]
#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;
