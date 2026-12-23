use super::*;

fn options(folder: &std::path::Path) -> Options {
    Options {
        spill_directory: Some(folder.to_path_buf()),
        ..Options::default()
    }
}

fn check_memory_charge(log: &EdgeLog) {
    let levels: usize = log
        .levels
        .iter()
        .map(|level| {
            std::mem::size_of::<Level>()
                + level.fences.capacity() * std::mem::size_of::<(u64, u64)>()
        })
        .sum();
    let pending = log.pending.capacity() * std::mem::size_of::<Pending>();
    let segments = log.segments.capacity() * std::mem::size_of::<Segment>();
    let stopped = log
        .stutters
        .as_ref()
        .map_or(0, |s| s.stopped.capacity() * 4);
    assert_eq!(log.memory_bytes(), levels + pending + segments + stopped);
}

#[test]
fn the_log_gives_each_source_its_edges_in_publication_order() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let mut log = EdgeLog::with_buffer(&options(&folder), 64 * 20).unwrap();
    check_memory_charge(&log);
    log.fan_in = 4;
    let mut expected: Vec<Vec<(u32, u32, u64)>> = vec![Vec::new(); 2003];
    let mut edge = 0usize;
    let mut publish = |log: &mut EdgeLog, source: usize, target: usize| {
        let flags = u64::from(edge.is_multiple_of(2)) | (u64::from(edge.is_multiple_of(3)) << 40);
        log.push(source, edge, target, flags);
        expected[source].push((edge as u32, target as u32, flags));
        edge += 1;
    };
    for (source, target) in [(2, 3), (0, 4), (2, 5), (0, 0), (1, 2), (2, 2), (0, 6)] {
        publish(&mut log, source, target);
    }
    assert!(!log.end_level(3, &|| false));
    check_memory_charge(&log);
    for round in 0..3 {
        for source in (3..2003).rev().step_by(1 + round) {
            publish(&mut log, source, (source * 7 + round) % 2003);
        }
    }
    let authored = edge;
    let stopped: HashSet<usize> = [5usize, 1000].into_iter().collect();
    assert!(!log.finish(2003, authored, &stopped, &|| false));
    assert!(log.error.is_none(), "{:?}", log.error);
    assert_eq!(log.levels.len(), 2);
    check_memory_charge(&log);
    assert!(
        log.levels[1].fences.len() > 1,
        "level 1 spans several blocks"
    );
    let mut cache = BlockCache::new(1 << 20);
    let mut out = Vec::new();
    let mut rank = 0;
    for source in 0..2003u32 {
        for bit in [0, 40] {
            let any = expected[source as usize]
                .iter()
                .any(|(_, _, flags)| flags & (1 << bit) != 0);
            assert_eq!(log.any_flag(source, bit, &mut cache).unwrap(), any);
        }
        log.successors(source, &mut cache, &mut out).unwrap();
        if stopped.contains(&(source as usize)) {
            assert!(out.is_empty());
            rank += 1;
            continue;
        }
        let mut want: Vec<(u32, u32, u64)> = expected[source as usize]
            .iter()
            .copied()
            .filter(|(_, target, _)| !stopped.contains(&(*target as usize)))
            .collect();
        want.push(((authored + source as usize - rank) as u32, source, 0));
        assert_eq!(out, want, "source {source}");
    }
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_block_cache_of_any_size_gives_the_same_edges() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-cache-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let mut log = EdgeLog::with_buffer(&options(&folder), BUFFER_BYTES).unwrap();
    let sources = 6000usize;
    for source in 0..sources {
        for step in 1..4 {
            log.push(
                source,
                source * 3 + step,
                (source * 7 + step) % sources,
                step as u64,
            );
        }
    }
    assert!(!log.finish(sources, sources * 3, &HashSet::default(), &|| false));
    let blocks: usize = log.levels.iter().map(|level| level.fences.len()).sum();
    assert!(blocks > 8, "{blocks} blocks");
    let order: Vec<u32> = (0..20_000u64)
        .map(|n| (n.wrapping_mul(2_654_435_761) % sources as u64) as u32)
        .collect();
    let mut want = Vec::new();
    let mut out = Vec::new();
    let mut huge = BlockCache::new(1 << 30);
    for source in &order {
        log.successors(*source, &mut huge, &mut out).unwrap();
        want.push(out.clone());
    }
    for budget in [0, 1, 3 * BLOCK_BYTES, 1 << 30] {
        let mut cache = BlockCache::new(budget);
        let mut most = 0;
        for (source, want) in order.iter().zip(&want) {
            log.successors(*source, &mut cache, &mut out).unwrap();
            assert_eq!(&out, want, "budget {budget}, source {source}");
            most = most.max(cache.held().0);
        }
        let block = BLOCK_BYTES + 4 * 1024;
        assert!(most <= budget.max(block) + block, "budget {budget}: {most}");
        if budget == 0 {
            assert!(cache.held().1 <= 1);
        }
    }
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[cfg(unix)]
#[test]
fn a_damaged_block_is_an_error() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-damage-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let mut log = EdgeLog::with_buffer(&options(&folder), BUFFER_BYTES).unwrap();
    log.push(0, 0, 1, 1);
    log.push(1, 1, 0, 1);
    assert!(!log.finish(2, 2, &HashSet::default(), &|| false));
    let path = &log.segments[log.levels[0].segment].path;
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .unwrap();
    let mut byte = [0u8];
    read_at(&file, &mut byte, 24).unwrap();
    {
        use std::os::unix::fs::FileExt;
        file.write_all_at(&[byte[0] ^ 1], 24).unwrap();
    }
    drop(file);
    let mut out = Vec::new();
    let error = log
        .successors(0, &mut BlockCache::new(0), &mut out)
        .unwrap_err();
    assert!(error.contains("wrong checksum"), "{error}");
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

fn stop_at(at: usize) -> (std::cell::Cell<usize>, usize) {
    (std::cell::Cell::new(0), at)
}

fn small_log(folder: &std::path::Path, buffer: usize, fan_in: usize) -> EdgeLog {
    std::fs::create_dir_all(folder).unwrap();
    let mut log = EdgeLog::with_buffer(&options(folder), buffer * 20).unwrap();
    log.fan_in = fan_in;
    log.poll_records = 1;
    log
}

fn level_files(log: &EdgeLog) -> usize {
    std::fs::read_dir(log.folder())
        .unwrap()
        .flatten()
        .filter(|entry| {
            let name = entry.file_name().to_string_lossy().to_string();
            name.starts_with("edges-") && name.ends_with(".log")
        })
        .count()
}

#[test]
fn a_level_end_stops_inside_the_merge_of_its_runs() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-cut1-{}", std::process::id()));
    let mut log = small_log(&folder, 16, 64);
    for edge in 0..1000 {
        log.push(edge, edge, (edge + 1) % 1000, 0);
    }
    let (reads, at) = stop_at(3);
    let stop = || {
        reads.set(reads.get() + 1);
        reads.get() >= at
    };
    assert!(log.end_level(1000, &stop));
    assert_eq!(reads.get(), 3);
    assert!(log.levels.is_empty());
    assert_eq!(log.error.as_deref(), Some(CUT));
    assert!(log.ready(1000, 2000).is_err());
    assert!(!log.end_level(1001, &|| false));
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_level_end_stops_inside_the_reduction_of_runs() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-cut2-{}", std::process::id()));
    let mut log = small_log(&folder, 4, 2);
    for edge in 0..40 {
        log.push(edge, edge, 0, 0);
    }
    assert!(log.runs.len() > 2, "{} runs", log.runs.len());
    let (reads, at) = stop_at(3);
    let stop = || {
        reads.set(reads.get() + 1);
        reads.get() >= at
    };
    assert!(log.end_level(40, &stop));
    assert_eq!(reads.get(), 3);
    assert_eq!(level_files(&log), 0);
    assert_eq!(log.error.as_deref(), Some(CUT));
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_level_end_stops_inside_the_empty_groups() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-cut3-{}", std::process::id()));
    let mut log = small_log(&folder, 16, 64);
    log.push(0, 0, 1, 0);
    let (reads, at) = stop_at(5);
    let stop = || {
        reads.set(reads.get() + 1);
        reads.get() >= at
    };
    assert!(log.end_level(10_000, &stop));
    check_memory_charge(&log);
    assert_eq!(reads.get(), 5);
    assert!(log.levels.is_empty());
    assert_eq!(log.error.as_deref(), Some(CUT));
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn many_levels_share_segments_and_bound_open_descriptors() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-fd-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let mut log = EdgeLog::with_buffer(&options(&folder), BUFFER_BYTES).unwrap();
    let levels = 1_000usize;
    for state in 0..levels {
        log.push(state, state, (state + 1) % levels, 1);
        assert!(!log.end_level(state + 1, &|| false));
    }
    assert!(!log.finish(levels, levels, &HashSet::default(), &|| false));
    assert!(log.active.is_none());
    assert_eq!(log.levels.len(), levels);
    assert_eq!(level_files(&log), 1);
    let mut cache = BlockCache::with_open_limit(1 << 20, 2);
    let mut out = Vec::new();
    for state in (0..levels as u32).rev() {
        log.successors(state, &mut cache, &mut out).unwrap();
        assert_eq!(out[0], (state, (state + 1) % levels as u32, 1));
    }
    let (open_now, peak, opens) = cache.open_stats();
    assert_eq!((open_now, peak, opens), (1, 1, 1));
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn multi_segment_reads_evict_open_files_at_the_cap() {
    let folder = std::env::temp_dir().join(format!("talia-edge-log-seg-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let mut log = EdgeLog::with_buffer(&options(&folder), BUFFER_BYTES).unwrap();
    log.segment_bytes = 256;
    let levels = 60usize;
    for state in 0..levels {
        log.push(
            state,
            state,
            (state + 1) % levels,
            u64::from(state % 2 == 0),
        );
        assert!(!log.end_level(state + 1, &|| false));
    }
    assert!(!log.finish(levels, levels, &HashSet::default(), &|| false));
    assert!(log.active.is_none());
    assert!(log.segments.len() >= 10, "{} segments", log.segments.len());
    assert_eq!(level_files(&log), log.segments.len());
    for cap in [1usize, 2, 4] {
        let mut cache = BlockCache::with_open_limit(0, cap);
        let mut out = Vec::new();
        for round in 0..3usize {
            for i in 0..levels {
                let state = ((i * 17 + round * 7) % levels) as u32;
                log.successors(state, &mut cache, &mut out).unwrap();
                let flag = u64::from((state as usize).is_multiple_of(2));
                assert_eq!(out[0], (state, (state + 1) % levels as u32, flag));
                assert_eq!(log.any_flag(state, 0, &mut cache).unwrap(), flag != 0);
            }
        }
        let (open_now, peak, opens) = cache.open_stats();
        assert!(open_now <= cap, "cap {cap}: open_now {open_now}");
        assert!(peak <= cap, "cap {cap}: peak {peak}");
        assert!(opens > cap, "cap {cap}: expected evictions, opens {opens}");
    }
    drop(log);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn descriptor_caps_scale_down_under_tight_limits() {
    assert_eq!(fan_in_for_limit(64, None), 64);
    assert_eq!(fan_in_for_limit(64, Some(256)), 64);
    assert_eq!(fan_in_for_limit(64, Some(64)), 16);
    assert_eq!(fan_in_for_limit(64, Some(48)), 2);
    assert_eq!(fan_in_for_limit(4, Some(256)), 4);
    assert_eq!(read::open_file_limit(None), 32);
    assert_eq!(read::open_file_limit(Some(256)), 32);
    assert_eq!(read::open_file_limit(Some(64)), 16);
    assert_eq!(read::open_file_limit(Some(48)), 1);
}
