use std::cell::RefCell;
use std::collections::HashMap;
use std::panic::Location;
use std::sync::Mutex;

pub(in crate::explore) const BOUNDS: [usize; 8] = [63, 255, 1023, 2048, 4096, 8192, 16384, 32768];
pub(in crate::explore) const CLASSES: usize = BOUNDS.len() + 1;
pub(in crate::explore) const POSITIONS: usize = 64;

pub(in crate::explore) fn class_of(len: usize) -> usize {
    BOUNDS
        .iter()
        .position(|&bound| len <= bound)
        .unwrap_or(BOUNDS.len())
}

#[derive(Default)]
struct Sizes {
    hist: Vec<[u64; CLASSES]>,
    max: Vec<u64>,
}

static SIZES: Mutex<Sizes> = Mutex::new(Sizes {
    hist: Vec::new(),
    max: Vec::new(),
});

pub(in crate::explore) fn flush_field_sizes(hist: &mut [[u64; CLASSES]], max: &mut [u64]) {
    let mut sizes = SIZES.lock().unwrap_or_else(|e| e.into_inner());
    if sizes.hist.len() < hist.len() {
        sizes.hist.resize(hist.len(), [0; CLASSES]);
        sizes.max.resize(hist.len(), 0);
    }
    for (at, row) in hist.iter_mut().enumerate() {
        for (class, count) in row.iter_mut().enumerate() {
            sizes.hist[at][class] += std::mem::take(count);
        }
        sizes.max[at] = sizes.max[at].max(std::mem::take(&mut max[at]));
    }
}

pub(in crate::explore) fn log_field_names(explorer: &super::Explorer<'_>, scenario: &str) {
    if !crate::observe::engine_counters_on() {
        return;
    }
    crate::observe::engine_event("field_names", || {
        let names: Vec<String> = explorer
            .model
            .states
            .iter()
            .map(|symbol| {
                let name = &explorer.model.symbol(*symbol).source_name;
                explorer.checked.names.display(name).to_owned()
            })
            .collect();
        serde_json::json!({"scenario": scenario, "names": names, "bounds": BOUNDS})
    });
}

pub(in crate::explore) fn log_field_sizes(states: usize) {
    if !crate::observe::engine_counters_on() {
        return;
    }
    crate::observe::engine_event("field_sizes", || {
        let sizes = SIZES.lock().unwrap_or_else(|e| e.into_inner());
        let positions: Vec<_> = sizes
            .hist
            .iter()
            .zip(&sizes.max)
            .map(|(row, max)| serde_json::json!({"hist": row, "max": max}))
            .collect();
        serde_json::json!({"states": states, "positions": positions})
    });
}

#[derive(Clone, Copy, Default)]
struct Site {
    calls: u64,
    bytes: u64,
    ns: u64,
}

static SITES: Mutex<Option<HashMap<(&'static str, u32), Site>>> = Mutex::new(None);

#[derive(Default)]
struct Local(HashMap<(&'static str, u32), Site>, u32);

impl Local {
    fn flush(&mut self) {
        let mut table = SITES.lock().unwrap_or_else(|e| e.into_inner());
        let table = table.get_or_insert_with(HashMap::new);
        for (key, site) in self.0.drain() {
            let total = table.entry(key).or_default();
            total.calls += site.calls;
            total.bytes += site.bytes;
            total.ns += site.ns;
        }
        self.1 = 0;
    }
}

impl Drop for Local {
    fn drop(&mut self) {
        self.flush();
    }
}

thread_local! {
    static LOCAL: RefCell<Local> = RefCell::new(Local::default());
}

pub(in crate::explore) fn count_decode(at: &'static Location<'static>, bytes: usize, ns: u64) {
    let _ = LOCAL.try_with(|local| {
        let mut local = local.borrow_mut();
        let site = local.0.entry((at.file(), at.line())).or_default();
        site.calls += 1;
        site.bytes += bytes as u64;
        site.ns += ns;
        local.1 += 1;
        if local.1 >= 4096 {
            local.flush();
        }
    });
}

pub(in crate::explore) fn log_decode_sites() {
    if !crate::observe::engine_counters_on() {
        return;
    }
    let _ = LOCAL.try_with(|local| local.borrow_mut().flush());
    crate::observe::engine_event("decode_sites", || {
        let table = SITES.lock().unwrap_or_else(|e| e.into_inner());
        let mut rows: Vec<_> = table
            .iter()
            .flat_map(|map| map.iter())
            .map(|((file, line), site)| (format!("{file}:{line}"), *site))
            .collect();
        rows.sort_by_key(|row| std::cmp::Reverse(row.1.ns));
        let total = rows.iter().fold(Site::default(), |sum, (_, site)| Site {
            calls: sum.calls + site.calls,
            bytes: sum.bytes + site.bytes,
            ns: sum.ns + site.ns,
        });
        serde_json::json!({
            "total": {"calls": total.calls, "bytes": total.bytes, "ms": total.ns as f64 / 1e6},
            "sites": rows.iter().map(|(name, site)| serde_json::json!({
                "site": name, "calls": site.calls, "bytes": site.bytes, "ms": site.ns as f64 / 1e6,
            })).collect::<Vec<_>>(),
        })
    });
}
