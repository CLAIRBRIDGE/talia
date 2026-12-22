use std::{fs, sync::OnceLock};

pub(super) fn record(stage: &str) {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    if !*ENABLED.get_or_init(|| std::env::var_os("TALIA_Z3_MEMORY_PROBE").is_some()) {
        return;
    }
    let Ok(smaps) = fs::read_to_string("/proc/self/smaps_rollup") else {
        return;
    };
    let fields: serde_json::Map<String, serde_json::Value> = smaps
        .lines()
        .filter_map(|line| {
            let (name, value) = line.split_once(':')?;
            if !matches!(
                name,
                "Rss" | "Anonymous" | "Pss_File" | "Pss_Shmem" | "Private_Dirty"
            ) {
                return None;
            }
            let kib = value.split_whitespace().next()?.parse::<u64>().ok()?;
            Some((name.to_string(), (kib * 1024).into()))
        })
        .collect();
    let info = crate::memory::mallinfo::read();
    // SAFETY: Z3 locks its allocation counter while reading it.
    let z3_estimated = unsafe { z3_sys::Z3_get_estimated_alloc_size() };
    crate::observe::engine_event("z3_memory_probe", || {
        serde_json::json!({
            "stage": stage, "smaps_bytes": fields, "z3_estimated_bytes": z3_estimated,
            "glibc": info.map(|i| serde_json::json!({
                "arena": i.arena, "in_use": i.uordblks, "free": i.fordblks, "mapped": i.hblkhd,
            })),
        })
    });
}
