fn value() -> Option<&'static str> {
    static VALUE: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    VALUE
        .get_or_init(|| {
            std::env::var("TALIA_LIVENESS_STACKS")
                .ok()
                .filter(|value| !value.is_empty())
        })
        .as_deref()
}

pub(super) fn on() -> bool {
    value().is_some()
}

pub(super) fn peak_resident() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|text| {
            text.lines()
                .find_map(|line| line.strip_prefix("VmHWM:"))
                .and_then(|rest| {
                    rest.trim()
                        .trim_end_matches("kB")
                        .trim()
                        .parse::<u64>()
                        .ok()
                })
        })
        .map_or(0, |kb| kb * 1024)
}

fn resident() -> u64 {
    crate::memory::read_resident_bytes().unwrap_or(0)
}

pub(super) fn trim_before_job(property: &str) {
    if value() != Some("trim") {
        return;
    }
    let before = resident();
    #[cfg(all(feature = "native", target_os = "linux", target_env = "gnu"))]
    // SAFETY: malloc_trim only returns free memory of the allocator to the system.
    unsafe {
        libc::malloc_trim(0);
    }
    let after = resident();
    let _ = std::fs::write("/proc/self/clear_refs", "5");
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event("liveness_trim", || {
        serde_json::json!({
            "property": property,
            "resident_before": before,
            "resident_after": after,
            "peak_resident": peak_resident(),
        })
    });
    let _ = (property, before, after);
}

pub(super) fn log_peak(before: u64, frames: usize, stack_bytes: usize) {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event("liveness_peak", || {
        serde_json::json!({
            "peak_resident_before": before,
            "peak_resident_after": peak_resident(),
            "resident": resident(),
            "frames": frames,
            "stack_bytes": stack_bytes,
        })
    });
    let _ = (before, frames, stack_bytes);
}

pub(super) fn after_job(property: &str) {
    if value() != Some("trim") {
        return;
    }
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    crate::observe::engine_event("liveness_job_memory", || {
        serde_json::json!({
            "property": property,
            "resident_end": resident(),
            "peak_resident": peak_resident(),
        })
    });
    let _ = property;
}
