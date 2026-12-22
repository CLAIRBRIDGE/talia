use super::*;
use std::sync::Mutex;

static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

fn live() -> i64 {
    snapshot().live[Tag::Decode as usize]
}

fn blocks() -> i64 {
    snapshot().blocks[Tag::Decode as usize]
}

#[test]
fn live_bytes_return_to_the_start_after_alloc_free_and_realloc() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let start = (live(), blocks());
    let _scope = Scope::new(Tag::Decode);
    {
        let mut small: Vec<u8> = Vec::with_capacity(100);
        small.extend(0..100);
        assert_eq!(live() - start.0, 100);
        small.reserve_exact(10_000);
        assert!(live() - start.0 >= 10_000);
        let mut big: Vec<u64> = vec![7; 1 << 20];
        assert!(live() - start.0 >= 8 << 20);
        big.truncate(10);
        big.shrink_to_fit();
        assert!(live() - start.0 < 1 << 20, "a shrink by realloc is charged");
        assert!(big.iter().all(|&n| n == 7));
        assert_eq!(
            small.iter().map(|&n| n as u64).sum::<u64>(),
            (0..100u64).sum::<u64>()
        );
    }
    assert_eq!((live(), blocks()), start);
}

#[test]
fn zeroed_and_aligned_blocks_keep_their_layout_and_return() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let start = live();
    let _scope = Scope::new(Tag::Decode);
    for align in [8usize, 16, 64, 4096] {
        let layout = std::alloc::Layout::from_size_align(200_000, align).unwrap();
        // SAFETY: a nonzero layout; the block is freed with the same layout below.
        let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
        assert!(!ptr.is_null());
        assert_eq!(ptr as usize % align, 0);
        // SAFETY: the block holds 200,000 bytes.
        let bytes = unsafe { std::slice::from_raw_parts_mut(ptr, 200_000) };
        assert!(bytes.iter().all(|&b| b == 0));
        bytes[199_999] = 9;
        assert_eq!(live() - start, 200_000);
        assert!(block_snapshot().iter().any(|&(p, size, tag)| {
            p == ptr as usize && size == 200_000 && tag == Tag::Decode as u8
        }));
        // SAFETY: the same layout as the allocation.
        unsafe { std::alloc::dealloc(ptr, layout) };
        assert_eq!(live(), start);
        assert!(!block_snapshot().iter().any(|&(p, _, _)| p == ptr as usize));
    }
}

#[test]
fn a_free_on_another_thread_is_charged_to_the_tag_of_the_block() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let start = live();
    let made = std::thread::spawn(|| {
        let _scope = Scope::new(Tag::Decode);
        vec![1u8; 3 << 20]
    })
    .join()
    .unwrap();
    assert_eq!(live() - start, 3 << 20);
    let other = snapshot().live[Tag::Other as usize];
    drop(made);
    assert_eq!(live(), start);
    assert!(snapshot().live[Tag::Other as usize] >= other - (1 << 20) - 4096);
}

#[test]
fn a_scope_restores_the_tag_that_it_replaced() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let outer = Scope::new(Tag::Decode);
    {
        let _inner = Scope::new(Tag::Sampler);
        let before = snapshot().live[Tag::Sampler as usize];
        let held = vec![0u8; 5000];
        assert_eq!(snapshot().live[Tag::Sampler as usize] - before, 5000);
        drop(held);
    }
    let start = live();
    let held = vec![0u8; 5000];
    assert_eq!(live() - start, 5000);
    drop(held);
    drop(outer);
}

#[test]
fn slabs_are_listed_until_they_are_unmapped() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let base = 0x7f00_0000_0000usize;
    slab_mapped(base);
    assert!(slab_bases().contains(&base));
    slab_unmapped(base);
    assert!(!slab_bases().contains(&base));
}

#[test]
fn a_growth_inside_a_scope_claims_a_block_made_under_another_tag() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let start = live();
    let mut made = {
        let _scope = Scope::new(Tag::Sampler);
        Vec::<u8>::with_capacity(1000)
    };
    let sampler = snapshot().live[Tag::Sampler as usize];
    {
        let _scope = Scope::new(Tag::Decode);
        made.reserve_exact(100_000);
        assert!(live() - start >= 100_000);
        assert!(snapshot().live[Tag::Sampler as usize] <= sampler - 1000 + 4096);
    }
    drop(made);
    assert_eq!(live(), start);
}

#[test]
fn a_free_is_counted_by_owner_and_by_site() {
    let _lock = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let before = snapshot();
    let d = Tag::Decode as usize;
    {
        let _scope = Scope::new(Tag::Decode);
        let held = vec![1u8; 200_000];
        std::hint::black_box(&held);
    }
    let after = snapshot();
    assert!(after.freed_bytes[d] - before.freed_bytes[d] >= 200_000);
    assert!(after.freed_blocks[d] > before.freed_blocks[d]);
    assert!(after.freed_large[d] - before.freed_large[d] >= 200_000);
    let (sites, _lost) = freed_sites();
    assert!(
        sites
            .iter()
            .any(|(tag, bytes, blocks, _)| *tag == Tag::Decode as u8
                && *bytes >= 200_000
                && *blocks >= 1)
    );
}

#[test]
fn a_rise_after_a_fall_is_sampled() {
    use super::sample::{Watch, watch_decision};
    const MIB: u64 = 1 << 20;
    let step = 8 * MIB;
    let mut low = u64::MAX;
    let mut sampled = Vec::new();
    for resident in [100, 120, 140, 400, 350, 300, 302, 310, 340, 330, 335, 345] {
        let (next, action) = watch_decision(low, resident * MIB, step, false, true, 0);
        low = if action == Watch::Sample {
            resident * MIB
        } else {
            next
        };
        if action == Watch::Sample {
            sampled.push(resident);
        }
    }
    assert_eq!(sampled, vec![120, 140, 400, 310, 340, 345]);
    assert_eq!(
        watch_decision(300 * MIB, 305 * MIB, step, false, true, 0),
        (300 * MIB, Watch::Quiet)
    );
    assert_eq!(
        watch_decision(300 * MIB, 250 * MIB, step, false, true, 0),
        (250 * MIB, Watch::Quiet)
    );
    assert_eq!(
        watch_decision(300 * MIB, 320 * MIB, step, false, false, 0),
        (300 * MIB, Watch::Quiet)
    );
}

#[test]
fn after_the_cap_only_a_new_maximum_of_the_run_is_sampled() {
    use super::sample::{Watch, watch_decision};
    const MIB: u64 = 1 << 20;
    let step = 8 * MIB;
    let (low, action) = watch_decision(300 * MIB, 340 * MIB, step, true, false, 400 * MIB);
    assert_eq!((low, action), (340 * MIB, Watch::Skipped));
    assert_eq!(
        watch_decision(390 * MIB, 405 * MIB, step, true, false, 400 * MIB),
        (405 * MIB, Watch::Skipped)
    );
    assert_eq!(
        watch_decision(395 * MIB, 408 * MIB, step, true, false, 400 * MIB),
        (408 * MIB, Watch::Sample)
    );
    let mut low = u64::MAX;
    let mut max_sampled = 400 * MIB;
    let mut samples = 0;
    for resident in (380..=620).step_by(2) {
        let (next, action) = watch_decision(low, resident * MIB, step, true, false, max_sampled);
        low = next;
        if action == Watch::Sample {
            samples += 1;
            max_sampled = resident * MIB;
            low = resident * MIB;
        }
    }
    assert!(
        max_sampled >= 612 * MIB,
        "the peak is sampled: {max_sampled}"
    );
    assert!(samples <= 620 / 8, "bounded by limit / step: {samples}");
}

#[test]
fn a_sample_without_mallinfo2_says_so_and_prints_no_zero() {
    crate::memory::mallinfo::force_missing(true);
    let event = super::sample::build("watch", 0, crate::clock::Instant::now(), false);
    crate::memory::mallinfo::force_missing(false);
    assert_eq!(event["mallinfo2_state"], "not available");
    assert!(event["mallinfo2"].is_null());
    assert!(event["glibc_free_upper_bound"].is_null());
    assert!(event["glibc_top_keepcost"].is_null());
    let names: Vec<&str> = event["table"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row[0].as_str().unwrap())
        .collect();
    assert!(
        !names
            .iter()
            .any(|name| name.starts_with("glibc free, upper bound"))
    );
    assert!(
        !names
            .iter()
            .any(|name| name.starts_with("glibc in use, not in the ledger"))
    );
    assert!(
        !names
            .iter()
            .any(|name| name.starts_with("heap region not named after glibc free"))
    );
    let table = event["table"].as_array().unwrap();
    let rows_sum: i64 = table.iter().map(|row| row[1].as_i64().unwrap()).sum();
    assert_eq!(rows_sum, event["rss_smaps"].as_i64().unwrap());
    let with = super::sample::build("watch", 0, crate::clock::Instant::now(), false);
    assert_eq!(with["mallinfo2_state"], "available");
    assert!(with["mallinfo2"].is_object());
}

#[test]
fn a_watch_sample_names_glibc_free_memory_without_a_trim() {
    let event = super::sample::build("watch", 0, crate::clock::Instant::now(), false);
    assert_eq!(event["probe"], false);
    let table = event["table"].as_array().unwrap();
    let row = |start: &str| {
        table
            .iter()
            .find(|r| r[0].as_str().unwrap().starts_with(start))
            .unwrap_or_else(|| panic!("no row {start}"))
    };
    let free = row("glibc free, upper bound: mallinfo2 fordblks")[1]
        .as_i64()
        .unwrap();
    assert_eq!(free, event["glibc_free_upper_bound"].as_i64().unwrap());
    assert_eq!(free, event["mallinfo2"]["fordblks"].as_i64().unwrap());
    let unnamed = row("heap region not named after glibc free")[1]
        .as_i64()
        .unwrap();
    let rows_sum: i64 = table.iter().map(|r| r[1].as_i64().unwrap()).sum();
    assert_eq!(rows_sum, event["rss_smaps"].as_i64().unwrap());
    assert!(
        unnamed > -(1 << 40),
        "the remainder may be negative but is a number: {unnamed}"
    );
    assert!(event["glibc_top_keepcost"].is_number());
    assert!(event["malloc_info_ms"].as_f64().unwrap() >= 0.0);
    assert!(event["mallinfo2_ms"].as_f64().unwrap() >= 0.0);
    super::sample::raise_max_sampled_for_test(u64::MAX / 2);
    let lower = super::sample::build("watch", 0, crate::clock::Instant::now(), false);
    assert_eq!(lower["malloc_info_skipped"], true);
    assert!(
        lower["malloc_info"]["arenas"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(lower["valid"], true);
    let probed = super::sample::build("high_watch", 0, crate::clock::Instant::now(), true);
    assert!(probed["glibc_free_upper_bound"].is_number());
    assert!(probed["table"].as_array().unwrap().iter().any(|r| {
        r[0].as_str()
            .unwrap()
            .starts_with("glibc free, released by the malloc_trim probe")
    }));
}

#[test]
fn a_repeated_mapping_is_dropped_and_an_impossible_sample_is_invalid() {
    use super::sample::{Vma, dedupe_vmas, sample_valid};
    const MIB: u64 = 1 << 20;
    let vma = |start: usize, rss: u64| Vma {
        start,
        end: start + 0x4000000,
        perms: "rw-p".into(),
        path: String::new(),
        rss,
    };
    let listed = vec![
        vma(0x1000, 5 * MIB),
        vma(0x4_000_000, 8000 * MIB),
        vma(0x4_000_000, 8000 * MIB),
        vma(0x4_000_000, 8000 * MIB),
        vma(0x8_000_000, MIB),
    ];
    let (kept, dropped) = dedupe_vmas(listed);
    assert_eq!(dropped, 2);
    assert_eq!(
        kept.iter().map(|v| v.start).collect::<Vec<_>>(),
        vec![0x1000, 0x4_000_000, 0x8_000_000]
    );
    assert!(!sample_valid(9485 * MIB, 189 * MIB, 166 * MIB));
    assert!(sample_valid(307 * MIB, 300 * MIB, 302 * MIB));
    assert!(sample_valid(330 * MIB, 300 * MIB, 290 * MIB));
    assert!(!sample_valid(700 * MIB, 300 * MIB, 290 * MIB));
}
#[test]
fn the_free_chunks_of_an_arena_are_split_in_three_size_classes() {
    use super::sample::free_classes3_for_test;
    let xml = "<size from=\"32\" to=\"32\" total=\"320\" count=\"10\"/>\n\
               <size from=\"4096\" to=\"4096\" total=\"8192\" count=\"2\"/>\n\
               <size from=\"65536\" to=\"65536\" total=\"131072\" count=\"2\"/>\n\
               <unsorted from=\"100\" to=\"5000\" total=\"1000\" count=\"1\"/>\n";
    assert_eq!(free_classes3_for_test(xml), [1320, 8192, 131072]);
}
