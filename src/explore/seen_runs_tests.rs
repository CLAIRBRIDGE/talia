use super::super::confirm::merge::write_merged;
use super::*;

fn folder(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "talia-seen-runs-{name}-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).unwrap();
    path
}

fn write(path: PathBuf, kind: u8, entries: &[RunEntry]) -> RunMeta {
    let mut writer = RunWriter::create(path, kind, 7, entries.len() as u64, false).unwrap();
    for entry in entries {
        writer.push(entry.clone()).unwrap();
    }
    writer.finish(0).unwrap()
}

fn read_all(meta: &RunMeta) -> Result<Vec<RunEntry>, String> {
    let mut reader = RunReader::open(meta)?;
    let mut all = Vec::new();
    while let Some(entry) = reader.next()? {
        all.push(entry);
    }
    Ok(all)
}

fn fp_entries(count: u128) -> Vec<RunEntry> {
    (0..count)
        .map(|n| RunEntry {
            fp: (n * 0x1_0000_0001) << 40 | n,
            key: None,
            id: NO_ID,
        })
        .collect()
}

#[test]
fn a_kind_1_run_reads_back_in_sequence_and_by_pages() {
    let dir = folder("kind1");
    let entries = fp_entries(1000);
    let meta = write(dir.join("run"), KIND_FP, &entries);
    assert_eq!(meta.prefixes.len(), 1000usize.div_ceil(255));
    assert_eq!(read_all(&meta).unwrap(), entries);
    let file = meta.open().unwrap();
    for entry in &entries {
        let found = meta
            .pages_of(entry.fp)
            .any(|page| meta.read_page(&file, page).unwrap().contains(entry));
        assert!(found, "{:x}", entry.fp);
    }
    drop(file);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_run_refuses_an_entry_twice_and_a_wrong_count() {
    let dir = folder("twice");
    let entries = fp_entries(3);
    let mut writer = RunWriter::create(dir.join("a"), KIND_FP, 0, 3, false).unwrap();
    writer.push(entries[1].clone()).unwrap();
    assert!(writer.push(entries[1].clone()).is_err());
    assert!(writer.push(entries[0].clone()).is_err());
    drop(writer);
    let mut writer = RunWriter::create(dir.join("b"), KIND_FP, 0, 3, false).unwrap();
    writer.push(entries[0].clone()).unwrap();
    assert!(writer.finish(0).is_err());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_damaged_page_and_a_run_cut_at_a_page_boundary_are_errors() {
    let dir = folder("damage");
    let entries = fp_entries(600);
    let meta = write(dir.join("run"), KIND_FP, &entries);
    let mut bytes = fs::read(&meta.path).unwrap();
    bytes[PAGE * 2 + 40] ^= 1;
    fs::write(&meta.path, &bytes).unwrap();
    let file = meta.open().unwrap();
    let error = meta.read_page(&file, 1).unwrap_err();
    assert!(error.contains("wrong checksum"), "{error}");
    assert!(read_all(&meta).unwrap_err().contains("wrong checksum"));
    bytes[PAGE * 2 + 40] ^= 1;
    bytes.truncate(bytes.len() - 2 * PAGE);
    fs::write(&meta.path, &bytes).unwrap();
    assert!(read_all(&meta).is_err());
    let cut = RunMeta {
        bytes: bytes.len() as u64,
        ..meta
    };
    let error = read_all(&cut).unwrap_err();
    assert!(error.contains("trailer"), "{error}");
    drop(file);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn equal_prefixes_across_pages_and_a_long_page_keep_every_entry_reachable() {
    let dir = folder("kind3");
    let mut entries: Vec<RunEntry> = (0..600u32)
        .map(|n| RunEntry {
            fp: (5u128 << 64) | u128::from(n / 300),
            key: Some(n.to_be_bytes().repeat(5)),
            id: NO_ID,
        })
        .collect();
    entries.push(RunEntry {
        fp: 6u128 << 64,
        key: Some(vec![9; 9000]),
        id: NO_ID,
    });
    entries.push(RunEntry {
        fp: 7u128 << 64,
        key: Some(vec![1; 3]),
        id: NO_ID,
    });
    entries.sort();
    let meta = write(dir.join("run"), KIND_FP_KEY, &entries);
    assert!(meta.prefixes.iter().filter(|p| **p == 5).count() > 1);
    assert_eq!(read_all(&meta).unwrap(), entries);
    let file = meta.open().unwrap();
    for entry in &entries {
        let found = meta
            .pages_of(entry.fp)
            .any(|page| meta.read_page(&file, page).unwrap().contains(entry));
        assert!(found, "{:x}", entry.fp);
    }
    for absent in [vec![0u8; 3], vec![0, 0, 0, 150, 1], vec![0xff; 30]] {
        let target = RunEntry {
            fp: 5u128 << 64,
            key: Some(absent),
            id: NO_ID,
        };
        assert!(!entries.contains(&target));
        let pages: Vec<usize> = meta.pages_of(target.fp).collect();
        assert!(pages.len() > 1, "{pages:?}");
        let found = pages.iter().any(|page| {
            meta.read_page(&file, *page)
                .unwrap()
                .binary_search(&target)
                .is_ok()
        });
        assert!(!found);
        let mut reader = RunReader::open(&meta).unwrap();
        let mut current = reader.next().unwrap();
        while current.as_ref().is_some_and(|entry| *entry < target) {
            current = reader.next().unwrap();
        }
        assert_ne!(current.as_ref(), Some(&target));
    }
    let long = meta.prefixes.iter().position(|p| *p == 6).unwrap();
    assert!(meta.offsets[long + 1] - meta.offsets[long] > PAGE as u64);
    drop(file);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn the_bound_of_a_kind_3_run_holds_for_each_size_of_key() {
    let dir = folder("bound");
    let mut seed = 7u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed >> 33
    };
    for round in 0..40 {
        let largest = [8, 64, 2100, 4100, 9000][round % 5];
        let count = 1 + next() as usize % 300;
        let mut entries: Vec<RunEntry> = (0..count)
            .map(|n| RunEntry {
                fp: u128::from(next()) << 64 | n as u128,
                key: Some(vec![n as u8; next() as usize % (largest + 1)]),
                id: NO_ID,
            })
            .collect();
        entries.sort();
        let bytes: u64 = entries
            .iter()
            .map(|entry| 20 + entry.key.as_ref().unwrap().len() as u64)
            .sum();
        let (left, right): (Vec<_>, Vec<_>) = entries
            .iter()
            .cloned()
            .enumerate()
            .partition(|(n, _)| n % 2 == 0);
        let left: Vec<RunEntry> = left.into_iter().map(|(_, entry)| entry).collect();
        let right: Vec<RunEntry> = right.into_iter().map(|(_, entry)| entry).collect();
        let whole = write(dir.join(format!("whole-{round}")), KIND_FP_KEY, &entries);
        assert!(whole.bytes <= super::super::exact::kind3_bound(bytes, count as u64));
        let parts = [&left, &right]
            .iter()
            .enumerate()
            .filter(|(_, part)| !part.is_empty())
            .map(|(n, part)| write(dir.join(format!("part-{round}-{n}")), KIND_FP_KEY, part))
            .map(|meta| meta.bytes)
            .sum::<u64>();
        assert!(
            whole.bytes <= super::super::exact::kind3_bound(parts, count as u64),
            "round {round}: {} > bound of {parts}",
            whole.bytes
        );
        assert_eq!(read_all(&whole).unwrap(), entries);
    }
    let _ = fs::remove_dir_all(&dir);
}

fn ids_of(entries: &[RunEntry]) -> Vec<u32> {
    entries.iter().map(|entry| entry.id).collect()
}

fn with_ids(mut entries: Vec<RunEntry>) -> Vec<RunEntry> {
    for (at, entry) in entries.iter_mut().enumerate() {
        entry.id = (at as u32).wrapping_mul(2_654_435_761) % 1_000_003;
    }
    entries
}

#[test]
fn a_kind_2_run_keeps_the_id_of_each_entry() {
    let dir = folder("kind2");
    for count in [1u128, 203, 204, 205, 408, 409, 1000] {
        let entries = with_ids(fp_entries(count));
        let meta = write(dir.join(format!("run-{count}")), KIND_FP_ID, &entries);
        let pages = (count as usize).div_ceil(204);
        assert_eq!(meta.page_count(), pages, "{count}");
        assert_eq!(meta.bytes, (pages as u64 + 2) * PAGE as u64, "{count}");
        assert_eq!(Some(meta.bytes), fixed_bytes(KIND_FP_ID, count as u64));
        let read = read_all(&meta).unwrap();
        assert_eq!(read, entries);
        assert_eq!(ids_of(&read), ids_of(&entries), "{count}");
        let file = meta.open().unwrap();
        for entry in &entries {
            let found = meta
                .pages_of(entry.fp)
                .find_map(|page| {
                    meta.read_page(&file, page)
                        .unwrap()
                        .into_iter()
                        .find(|found| found == entry)
                })
                .unwrap_or_else(|| panic!("{:x}", entry.fp));
            assert_eq!(found.id, entry.id, "{count}: {:x}", entry.fp);
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_kind_4_run_keeps_the_id_of_each_entry() {
    let dir = folder("kind4");
    let mut entries: Vec<RunEntry> = (0..700u32)
        .map(|n| RunEntry {
            fp: (5u128 << 64) | u128::from(n / 300),
            key: Some(n.to_be_bytes().repeat(1 + (n % 7) as usize)),
            id: NO_ID,
        })
        .collect();
    entries.push(RunEntry {
        fp: 6u128 << 64,
        key: Some(vec![9; 9000]),
        id: NO_ID,
    });
    entries.push(RunEntry {
        fp: 7u128 << 64,
        key: Some(Vec::new()),
        id: NO_ID,
    });
    entries.sort();
    let entries = with_ids(entries);
    let meta = write(dir.join("run"), KIND_FP_KEY_ID, &entries);
    let read = read_all(&meta).unwrap();
    assert_eq!(read, entries);
    assert_eq!(ids_of(&read), ids_of(&entries));
    let file = meta.open().unwrap();
    for entry in &entries {
        let found = meta
            .pages_of(entry.fp)
            .find_map(|page| {
                meta.read_page(&file, page)
                    .unwrap()
                    .into_iter()
                    .find(|found| found == entry)
            })
            .unwrap_or_else(|| panic!("{:x}", entry.fp));
        assert_eq!(found.id, entry.id);
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_run_of_ids_refuses_an_entry_with_no_id() {
    let dir = folder("noid");
    let mut entries = fp_entries(3);
    let mut writer = RunWriter::create(dir.join("a"), KIND_FP_ID, 0, 3, false).unwrap();
    let error = writer.push(entries[0].clone()).unwrap_err();
    assert!(error.contains("no state ID"), "{error}");
    let mut keyed = entries[0].clone();
    keyed.key = Some(vec![1]);
    keyed.id = 4;
    assert!(writer.push(keyed).is_err(), "a key in a run of kind 2");
    drop(writer);
    let mut writer = RunWriter::create(dir.join("b"), KIND_FP_KEY_ID, 0, 1, false).unwrap();
    entries[0].id = 9;
    assert!(writer.push(entries[0].clone()).is_err(), "no key in kind 4");
    drop(writer);
    for entry in &mut entries {
        entry.id = 77;
    }
    let meta = write(dir.join("c"), KIND_FP, &entries);
    assert!(
        ids_of(&read_all(&meta).unwrap())
            .iter()
            .all(|&id| id == NO_ID)
    );
    assert!(RunWriter::create(dir.join("d"), 9, 0, 1, false).is_err());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_damaged_page_of_a_run_of_ids_is_an_error() {
    let dir = folder("damage-ids");
    for (kind, entries) in [
        (KIND_FP_ID, with_ids(fp_entries(500))),
        (
            KIND_FP_KEY_ID,
            with_ids(
                (0..500u128)
                    .map(|n| RunEntry {
                        fp: n << 70,
                        key: Some(vec![n as u8; 40]),
                        id: NO_ID,
                    })
                    .collect(),
            ),
        ),
    ] {
        let meta = write(dir.join(format!("run-{kind}")), kind, &entries);
        let mut bytes = fs::read(&meta.path).unwrap();
        bytes[PAGE
            + if kind == KIND_FP_ID {
                20 + 16
            } else {
                2 + 24 + 40 + 24 - 2
            }] ^= 1;
        fs::write(&meta.path, &bytes).unwrap();
        let file = meta.open().unwrap();
        let error = meta.read_page(&file, 0).unwrap_err();
        assert!(error.contains("wrong checksum"), "{kind}: {error}");
        assert!(read_all(&meta).unwrap_err().contains("wrong checksum"));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_merge_of_runs_of_ids_keeps_each_id() {
    let dir = folder("merge-ids");
    for kind in [KIND_FP_ID, KIND_FP_KEY_ID] {
        let all: Vec<RunEntry> = (0..900u128)
            .map(|n| RunEntry {
                fp: n << 66,
                key: (kind == KIND_FP_KEY_ID).then(|| vec![n as u8; 3 + (n % 5) as usize]),
                id: NO_ID,
            })
            .collect();
        let all = with_ids(all);
        let (even, odd): (Vec<_>, Vec<_>) = all
            .iter()
            .cloned()
            .enumerate()
            .partition(|(at, _)| at % 3 == 0);
        let even: Vec<RunEntry> = even.into_iter().map(|(_, entry)| entry).collect();
        let odd: Vec<RunEntry> = odd.into_iter().map(|(_, entry)| entry).collect();
        let one = write(dir.join(format!("one-{kind}")), kind, &even);
        let two = write(dir.join(format!("two-{kind}")), kind, &odd);
        let (merged, equal) = write_merged(
            &[&one, &two],
            dir.join(format!("merged-{kind}")),
            7,
            all.len() as u64,
            false,
            1,
            |_, _| {},
            || false,
        )
        .unwrap();
        assert_eq!(equal, 0);
        assert_eq!(merged.kind, kind);
        let read = read_all(&merged).unwrap();
        assert_eq!(read, all);
        assert_eq!(ids_of(&read), ids_of(&all), "kind {kind}");
    }
    fs::remove_dir_all(dir).unwrap();
}
