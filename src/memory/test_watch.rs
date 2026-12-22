pub(super) fn limit(default: usize) -> usize {
    static LIMIT: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    LIMIT
        .get_or_init(|| {
            crate::test_hook!("MEMORY_WATCH_LIMIT_MB")
                .ok()?
                .parse()
                .ok()
        })
        .unwrap_or(default)
}

#[cfg(feature = "test-hooks")]
pub(super) fn symbolic_resident_bytes() -> Option<u64> {
    static BYTES: std::sync::OnceLock<Option<u64>> = std::sync::OnceLock::new();
    *BYTES.get_or_init(|| {
        let mb = crate::test_hook!("SYMBOLIC_RESIDENT_MB")
            .ok()?
            .parse::<u64>()
            .ok()?;
        Some(mb.saturating_mul(super::MIB))
    })
}

#[cfg(not(feature = "test-hooks"))]
pub(super) fn symbolic_resident_bytes() -> Option<u64> {
    None
}

pub(crate) fn stop_before_report_for_test() {
    static MODE: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    let kind = MODE
        .get_or_init(|| crate::test_hook!("MEMORY_BEFORE_REPORT").ok())
        .as_deref();
    let Some(kind @ ("soft" | "hard")) = kind else {
        return;
    };
    if crate::trace::interrupted() {
        return;
    }
    crate::observe::engine_event(
        "completed_search_memory_stop",
        || serde_json::json!({"kind": kind}),
    );
    if kind == "hard" {
        super::hard_stop(129 * super::MIB, 64, 128 * super::MIB, "");
    } else {
        crate::trace::stop_for_memory("memory limit reached before reporting".into());
    }
}

pub(crate) fn symbolic_growth_for_test(point: &str) {
    static PLAN: std::sync::OnceLock<Option<(String, usize)>> = std::sync::OnceLock::new();
    let plan = PLAN.get_or_init(|| {
        let text = crate::test_hook!("SYMBOLIC_GROWTH").ok()?;
        let (at, ceiling) = text.split_once(':')?;
        Some((at.to_string(), ceiling.parse().ok()?))
    });
    let Some((at, ceiling_mb)) = plan else {
        return;
    };
    if at != point {
        return;
    }
    crate::observe::engine_event(
        "test_symbolic_growth",
        || serde_json::json!({"point": point, "ceiling_mb": ceiling_mb}),
    );
    let chunk = 4 * super::MIB as usize;
    let mut held = Vec::new();
    while held.len() * chunk < ceiling_mb * super::MIB as usize {
        held.push(std::hint::black_box(vec![1u8; chunk]));
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    crate::observe::engine_event(
        "test_symbolic_growth_end",
        || serde_json::json!({"point": point, "held_mb": held.len() * 4}),
    );
}
