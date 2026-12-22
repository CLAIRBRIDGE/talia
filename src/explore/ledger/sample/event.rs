use super::super::alloc::{self, NAMES, TAGS};
use super::malloc::{arenas, malloc_info_xml, mib};
use super::read_statm;
use super::smaps::{Kind, arena_tops, classify, read_smaps, resident_of, safe_read, sample_valid};
use super::watch::{MAX_SAMPLED, WATCH_COUNT, WATCH_SKIPPED};
use crate::clock::Instant;
use serde_json::{Value, json};
use std::sync::atomic::Ordering;

pub(in crate::explore::ledger) fn build(
    point: &'static str,
    states: u64,
    started: Instant,
    probe: bool,
) -> Value {
    let statm_before = read_statm();
    let blocks = alloc::block_snapshot_with_frames();
    let slabs = alloc::slab_bases();
    let exe = std::env::current_exe()
        .ok()
        .map(|path| path.to_string_lossy().into_owned())
        .unwrap_or_default();
    let (vmas, smaps_retries, smaps_dropped) = read_smaps();
    let kinds = classify(&vmas, &exe);

    let mut by_kind = std::collections::BTreeMap::<&'static str, (u64, u64, usize)>::new();
    let mut rss_total = 0u64;
    let mut arena_vmas = Vec::new();
    for (vma, kind) in vmas.iter().zip(&kinds) {
        let name = match kind {
            Kind::ProgramFile => "program_files",
            Kind::DataFile => "data_files",
            Kind::Stack => "stacks",
            Kind::Arena => "arena_heaps",
            Kind::Brk => "brk_heap",
            Kind::ProgramBss => "program_bss",
            Kind::OtherAnon => "other_anon",
            Kind::Special => "special",
        };
        let entry = by_kind.entry(name).or_default();
        entry.0 += vma.rss;
        entry.1 += (vma.end - vma.start) as u64;
        entry.2 += 1;
        rss_total += vma.rss;
        if *kind == Kind::Arena {
            arena_vmas.push(json!({"start": format!("{:x}", vma.start), "size": vma.end - vma.start, "rss": vma.rss}));
        }
    }
    let kind_rss = |name: &str| by_kind.get(name).map(|k| k.0).unwrap_or(0) as i64;

    let mut big_live = [0i64; TAGS];
    let mut big_res = [0i64; TAGS];
    let mut big_count = [0i64; TAGS];
    let mut mincore_lost = 0u64;
    let mut sites =
        std::collections::HashMap::<(u8, [usize; alloc::FRAMES]), (u64, u64, u64)>::new();
    for (ptr, size, tag, frames) in &blocks {
        let t = (*tag as usize).min(TAGS - 1);
        big_live[t] += *size as i64;
        big_count[t] += 1;
        let resident = resident_of(*ptr, *size);
        match resident {
            Some(bytes) => big_res[t] += bytes as i64,
            None => mincore_lost += 1,
        }
        let site = sites.entry((*tag, *frames)).or_default();
        site.0 += 1;
        site.1 += *size as u64;
        site.2 += resident.unwrap_or(0);
    }
    let mut slab_res = 0i64;
    let (mut slab_taken, mut slab_resident_beyond) = (0i64, 0i64);
    let (mut slab_rows, mut slab_handles) = (0i64, 0i64);
    let (mut dead_lower, mut dead_upper) = (0f64, 0i64);
    for base in &slabs {
        let taken = safe_read(*base + 8)
            .unwrap_or(0)
            .clamp(64, super::super::super::row_slab::SLAB_BYTES) as i64;
        slab_taken += taken;
        {
            let handles = safe_read(*base).unwrap_or(0) as i64;
            let rows = safe_read(*base + 16).unwrap_or(0) as i64;
            slab_rows += rows;
            slab_handles += handles;
            if rows > 0 && handles > 0 {
                let mean = (taken - 64).max(0) as f64 / rows as f64;
                dead_lower += (rows - handles).max(0) as f64 * mean;
                dead_upper += (taken - 64 - 16).max(0);
            }
        }
        match resident_of(*base, super::super::super::row_slab::SLAB_BYTES) {
            Some(bytes) => slab_res += bytes as i64,
            None => mincore_lost += 1,
        }
    }

    let snap = alloc::snapshot();
    let mallinfo_started = Instant::now();
    let mi = crate::memory::mallinfo::read();
    let mallinfo_ms = mallinfo_started.elapsed().as_secs_f64() * 1000.0;
    let want_info = match point {
        "watch" => statm_before > MAX_SAMPLED.load(Ordering::Relaxed),
        "level" => false,
        _ => true,
    };
    let info_started = Instant::now();
    let (arena_list, arena_global) = if want_info {
        arenas(&malloc_info_xml())
    } else {
        (Vec::new(), Value::Null)
    };
    let malloc_info_ms = info_started.elapsed().as_secs_f64() * 1000.0;
    let glibc_inuse = mi.map(|mi| (mi.uordblks + mi.hblkhd) as i64);
    let free_upper = mi.map(|mi| mi.fordblks as i64);

    let ledger_live: i64 = snap.live.iter().sum();
    let small = |t: usize| snap.live[t] - big_live[t];
    let unledgered = glibc_inuse.map(|inuse| inuse - ledger_live - snap.header_bytes);
    let heap_region = kind_rss("brk_heap") + kind_rss("arena_heaps") + kind_rss("other_anon");
    let free_small = arena_global["free_under_page"].as_u64().unwrap_or(0) as i64;
    let mut rows: Vec<(String, i64)> = Vec::new();
    let mut named_in_heap = 0i64;
    for t in 0..TAGS {
        let resident = small(t) + big_res[t];
        named_in_heap += resident;
        rows.push((format!("heap live, {}", NAMES[t]), resident));
    }
    named_in_heap += snap.header_bytes;
    rows.push(("ledger block headers".into(), snap.header_bytes));
    if let Some(unledgered) = unledgered {
        let unledgered_charged = unledgered.max(0);
        named_in_heap += unledgered_charged;
        rows.push((
            "glibc in use, not in the ledger (chunk headers, rounding, tcache, C libraries)".into(),
            unledgered_charged,
        ));
    }
    named_in_heap += slab_res;
    rows.push(("row slabs (mapped, mincore)".into(), slab_res));
    let probe_json = if probe {
        let before = read_statm();
        // SAFETY: malloc_trim only returns free memory of the allocator to the system.
        unsafe {
            libc::malloc_trim(0);
        }
        let after = read_statm();
        let (after_vmas, _, _) = read_smaps();
        let after_kinds = classify(&after_vmas, &exe);
        let arena_after: Vec<u64> = after_vmas
            .iter()
            .zip(&after_kinds)
            .filter(|(_, k)| **k == Kind::Arena)
            .map(|(v, _)| v.rss)
            .collect();
        let heap_after: i64 = after_vmas
            .iter()
            .zip(&after_kinds)
            .filter(|(_, k)| matches!(k, Kind::Arena | Kind::Brk | Kind::OtherAnon))
            .map(|(v, _)| v.rss as i64)
            .sum();
        let released = before.saturating_sub(after) as i64;
        let tops_after = arena_tops(&after_vmas, &after_kinds);
        let top_kept: i64 = tops_after
            .iter()
            .map(|(p, n)| resident_of(*p, *n).unwrap_or(0) as i64)
            .sum();
        let top_virtual: i64 = tops_after.iter().map(|(_, n)| *n as i64).sum();
        rows.push((
            "glibc free, released by the malloc_trim probe (measured)".into(),
            released,
        ));
        rows.push((
            "glibc free, top chunks of the arenas, kept by trim (heap headers + mincore)".into(),
            top_kept,
        ));
        named_in_heap += top_kept;
        rows.push((
            "glibc free, chunks under one page, kept by trim (malloc_info)".into(),
            free_small,
        ));
        named_in_heap += released + free_small;
        Some(json!({
            "rss_before": before, "rss_after": after, "released": released,
            "heap_region_after": heap_after, "arena_vma_rss_after": arena_after,
            "tops_found": tops_after.len(), "tops_virtual": top_virtual, "tops_resident": top_kept,
        }))
    } else {
        if let Some(free_upper) = free_upper {
            rows.push((
                "glibc free, upper bound: mallinfo2 fordblks (counts free bytes whose pages are no longer resident; no trim)".into(),
                free_upper,
            ));
            named_in_heap += free_upper;
            let unnamed = heap_region - named_in_heap;
            rows.push((
                "heap region not named after glibc free (remainder; negative when fordblks counts pages that are no longer resident)".into(),
                unnamed,
            ));
            named_in_heap += unnamed;
        }
        None
    };
    let _ = named_in_heap;
    rows.push((
        "program files (binary, libraries)".into(),
        kind_rss("program_files"),
    ));
    rows.push((
        "data files (mapped spill and level files)".into(),
        kind_rss("data_files"),
    ));
    rows.push(("stacks".into(), kind_rss("stacks")));
    rows.push(("program bss".into(), kind_rss("program_bss")));
    let named_total: i64 = rows.iter().map(|(_, bytes)| *bytes).sum();
    let rest = rss_total as i64 - named_total;
    rows.push((
        "rest (not named; may be negative when a row over-claims)".into(),
        rest,
    ));
    let total: i64 = rows.iter().map(|(_, bytes)| *bytes).sum();
    let table: Vec<Value> = rows
        .iter()
        .map(|(name, bytes)| json!([name, bytes, mib(*bytes)]))
        .collect();

    let exe_base = vmas
        .iter()
        .find(|v| v.path == exe)
        .map(|v| v.start)
        .unwrap_or(0);
    let mut site_rows: Vec<_> = sites.into_iter().collect();
    site_rows.sort_by_key(|(_, (_, live, _))| std::cmp::Reverse(*live));
    let site_json: Vec<Value> = site_rows
        .iter()
        .take(60)
        .map(|((tag, frames), (count, live, resident))| {
            json!({
                "tag": NAMES[(*tag as usize).min(TAGS - 1)],
                "blocks": count, "live": live, "resident": resident,
                "frames": frames.iter().filter(|f| **f != 0).map(|f| format!("{f:x}")).collect::<Vec<_>>(),
            })
        })
        .collect();

    let tag_rows: Vec<Value> = (0..TAGS)
        .map(|t| {
            json!({
                "tag": NAMES[t],
                "live": snap.live[t],
                "peak": snap.peak[t],
                "blocks": snap.blocks[t],
                "registered_blocks": big_count[t],
                "registered_live": big_live[t],
                "registered_resident": big_res[t],
                "small_live": small(t),
                "freed_bytes": snap.freed_bytes[t],
                "freed_blocks": snap.freed_blocks[t],
                "freed_large_bytes": snap.freed_large[t],
            })
        })
        .collect();
    let (churn_sites, churn_lost) = super::super::alloc::freed_sites();
    let churn_json: Vec<Value> = churn_sites
        .iter()
        .take(40)
        .map(|(tag, bytes, blocks, frames)| {
            json!({
                "tag": NAMES[(*tag as usize).min(TAGS - 1)],
                "freed_bytes": bytes, "freed_blocks": blocks,
                "frames": frames.iter().filter(|f| **f != 0).map(|f| format!("{f:x}")).collect::<Vec<_>>(),
            })
        })
        .collect();
    let small_json: Vec<Value> = super::super::alloc::small_sites()
        .iter()
        .take(60)
        .map(|(tag, bytes, blocks, frames)| {
            json!({
                "tag": NAMES[(*tag as usize).min(TAGS - 1)], "small": true,
                "freed_bytes": bytes * super::super::alloc::SMALL_EVERY, "freed_blocks": blocks * super::super::alloc::SMALL_EVERY,
                "frames": frames.iter().filter(|f| **f != 0).map(|f| format!("{f:x}")).collect::<Vec<_>>(),
            })
        })
        .collect();
    let churn_json: Vec<Value> = churn_json.into_iter().chain(small_json).collect();
    let kinds_json: Vec<Value> = by_kind
        .iter()
        .map(|(name, (rss, size, count))| json!({"kind": name, "rss": rss, "virtual": size, "vmas": count}))
        .collect();
    let statm_after = read_statm();
    let valid = sample_valid(rss_total, statm_before, statm_after);
    if !valid {
        crate::observe::engine_event("ledger_sample_invalid", || {
            json!({
                "point": point,
                "rows_sum": rss_total,
                "statm_before": statm_before,
                "statm_after": statm_after,
                "smaps_retries": smaps_retries,
                "smaps_dropped": smaps_dropped,
                "note": "the rows add up to more than the kernel's resident memory: not used",
            })
        });
    }
    let mut event = json!({
        "point": point,
        "states": states,
        "rss_smaps": rss_total,
        "rss_statm_before": statm_before,
        "rss_statm_after": statm_after,
        "valid": valid,
        "table_total": total,
        "slab_mapped": slabs.len() as u64 * super::super::super::row_slab::SLAB_BYTES as u64,
        "slab_taken": slab_taken,
        "slab_tail_virtual": slabs.len() as i64 * super::super::super::row_slab::SLAB_BYTES as i64 - slab_taken,
        "slab_rows_handed_out": slab_rows,
        "slab_handles": slab_handles,
        "slab_dead_lower": dead_lower as i64,
        "slab_dead_upper": dead_upper,
        "slab_resident": slab_res,
        "slab_resident_beyond_taken": slab_resident_beyond,
        "watch_samples": WATCH_COUNT.load(Ordering::Relaxed),
        "watch_skipped": WATCH_SKIPPED.load(Ordering::Relaxed),
        "glibc_free_upper_bound": free_upper,
        "glibc_top_keepcost": mi.map(|mi| mi.keepcost as u64),
        "malloc_info_ms": malloc_info_ms,
        "malloc_info_skipped": !want_info,
        "smaps_retries": smaps_retries,
        "smaps_dropped": smaps_dropped,
        "mallinfo2_ms": mallinfo_ms,
        "probe": probe,
        "trim_probe": probe_json,
        "exe_base": format!("{exe_base:x}"),
        "big_block_sites": site_json,
        "rest_bytes": rest,
        "rest_percent": if rss_total > 0 { rest as f64 * 100.0 / rss_total as f64 } else { 0.0 },
        "table": table,
        "tags": tag_rows,
        "churn_sites": churn_json,
        "churn_sites_lost": churn_lost,
    });
    let rest_of_event = json!({
        "ledger": {
            "live_total": ledger_live,
            "peak_total": snap.total_peak,
            "header_bytes": snap.header_bytes,
            "header_blocks": snap.header_blocks,
            "allocs": snap.allocs,
            "frees": snap.frees,
            "reallocs": snap.reallocs,
            "registry_overflow": snap.registry_overflow,
            "registry_miss": snap.registry_miss,
            "retagged": snap.retagged,
            "registered_blocks": blocks.len(),
            "slabs": slabs.len(),
            "mincore_lost": mincore_lost,
        },
        "mallinfo2_state": crate::memory::mallinfo::state(),
        "mallinfo2": mi.map(|mi| json!({
            "arena": mi.arena, "ordblks": mi.ordblks, "smblks": mi.smblks, "hblks": mi.hblks,
            "hblkhd": mi.hblkhd, "usmblks": mi.usmblks, "fsmblks": mi.fsmblks,
            "uordblks": mi.uordblks, "fordblks": mi.fordblks, "keepcost": mi.keepcost,
        })),
        "malloc_info": {"arenas": arena_list, "global": arena_global},
        "smaps_kinds": kinds_json,
        "arena_vmas": arena_vmas,
        "heap_region_rss": heap_region,
        "ms": started.elapsed().as_secs_f64() * 1000.0,
    });
    if let (Some(into), Value::Object(more)) = (event.as_object_mut(), rest_of_event) {
        into.extend(more);
    }
    event
}
