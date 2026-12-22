use super::*;

fn seen_block_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "talia-seen-blocks-{tag}-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ))
}

#[test]
fn a_failed_buffer_allocation_does_not_create_a_seen_file() {
    let path = seen_block_path("allocation-failure");
    let error = BufferedOut::create(&path, usize::MAX).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
    assert!(!path.exists());
}

#[test]
fn buffered_seen_writes_keep_order_across_the_buffer_boundary() {
    let path = seen_block_path("buffer-boundary");
    let mut out = Out::create(path.clone(), false).unwrap();
    let first = vec![1; CAND_BLOCK - 1];
    let large = vec![3; CAND_BLOCK + 1];
    for bytes in [&first[..], &[2], &large[..], &[4]] {
        out.write(bytes).unwrap();
    }
    let expected = [first.as_slice(), &[2], large.as_slice(), &[4]].concat();
    assert_eq!(out.len(), expected.len() as u64);
    out.finish().unwrap();
    assert_eq!(fs::read(&path).unwrap(), expected);
    fs::remove_file(path).unwrap();
}

fn cand(n: u32, key: Option<usize>) -> Cand {
    Cand {
        fp: (u128::from(n) << 70) | u128::from(n),
        position: n,
        t: n % 3,
        token: u64::from(n),
        key: key.map(|length| EncodedState::from_bytes(vec![n as u8; length])),
    }
}

fn read(path: &Path, exact: bool, segment: Segment) -> Result<Vec<Cand>, String> {
    let file = File::open(path).unwrap();
    let mut reader = SegmentReader::new(&file, path, exact, segment);
    let mut all = Vec::new();
    while let Some(entry) = reader.next()? {
        all.push(entry);
    }
    Ok(all)
}

#[test]
fn segments_of_blocks_read_back_and_a_damaged_block_is_an_error() {
    let path = std::env::temp_dir().join(format!(
        "talia-seen-blocks-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    for exact in [false, true] {
        let _ = fs::remove_file(&path);
        let entries: Vec<Cand> = (0..9000)
            .map(|n| cand(n, exact.then_some(if n == 77 { 100_000 } else { 7 })))
            .collect();
        let mut bytes = Vec::new();
        let first = encode_blocks(&entries[..5000], 0, &mut bytes);
        let one = Segment {
            offset: 0,
            bytes: bytes.len() as u64,
            first_block: 0,
            entries: 5000,
        };
        let start = bytes.len() as u64;
        let second = encode_blocks(&entries[5000..], first, &mut bytes);
        let two = Segment {
            offset: start,
            bytes: bytes.len() as u64 - start,
            first_block: first,
            entries: 4000,
        };
        assert!(second > 0 && bytes.len() % BLOCK_UNIT == 0);
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read(&path, exact, one).unwrap(), entries[..5000]);
        assert_eq!(read(&path, exact, two).unwrap(), entries[5000..]);
        let more = Segment {
            entries: 4001,
            ..two
        };
        assert!(read(&path, exact, more).unwrap_err().contains("entries"));
        let damaged = start as usize + 30;
        let original = bytes[damaged];
        bytes[damaged] ^= 1;
        fs::write(&path, &bytes).unwrap();
        assert!(
            read(&path, exact, two)
                .unwrap_err()
                .contains("wrong checksum")
        );
        bytes[damaged] = original;
        let cut = bytes.len() - CAND_BLOCK;
        bytes.truncate(cut);
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read(&path, exact, one).unwrap(), entries[..5000]);
        let error = read(&path, exact, two).unwrap_err();
        assert!(
            error.contains("is damaged: a read of ") && error.contains(&format!(" at {cut}"))
                || error.contains("is damaged: a read of "),
            "exact={exact}: {error}"
        );
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn decision_records_preserve_tokens_for_duplicate_keys() {
    let path = std::env::temp_dir().join(format!(
        "talia-decisions-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    for exact in [false, true] {
        let mut first = cand(0, exact.then_some(100_000));
        first.token = 42;
        first.position = 1;
        first.t = 0;
        let mut duplicate = first.clone();
        duplicate.token = 43;
        let mut new = cand(1, exact.then_some(7));
        new.token = 44;
        new.position = 0;
        new.t = 0;
        let entries = vec![first, duplicate, new];
        let mut bytes = Vec::new();
        encode_blocks(&entries, 0, &mut bytes);
        let segment = Segment {
            offset: 0,
            bytes: bytes.len() as u64,
            first_block: 0,
            entries: entries.len() as u64,
        };
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read(&path, exact, segment).unwrap(), entries);
        bytes.truncate(bytes.len() - BLOCK_UNIT);
        fs::write(&path, &bytes).unwrap();
        assert!(read(&path, exact, segment).is_err());
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn a_short_block_is_checked_over_its_entries_and_its_zero_fill() {
    let path = seen_block_path("short-block");
    for exact in [false, true] {
        let entries = vec![cand(5, exact.then_some(3))];
        let mut bytes = Vec::new();
        assert_eq!(encode_blocks(&entries, 0, &mut bytes), 1);
        assert_eq!(bytes.len(), BLOCK_UNIT);
        let segment = Segment {
            offset: 0,
            bytes: bytes.len() as u64,
            first_block: 0,
            entries: 1,
        };
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read(&path, exact, segment).unwrap(), entries);
        for at in [10, BLOCK_UNIT / 2, BLOCK_UNIT - SUM_BYTES - 1] {
            let mut damaged = bytes.clone();
            damaged[at] ^= 1;
            fs::write(&path, &damaged).unwrap();
            assert!(
                read(&path, exact, segment)
                    .unwrap_err()
                    .contains("wrong checksum"),
                "exact={exact} byte {at}"
            );
        }
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn a_join_of_few_candidates_writes_bytes_in_proportion_to_them() {
    for exact in [false, true] {
        let mut bytes = Vec::new();
        let mut blocks = 0;
        let mut candidates = 0usize;
        for partition in 0..256u32 {
            let entries: Vec<Cand> = (0..3)
                .map(|n| cand(partition * 3 + n, exact.then_some(3)))
                .collect();
            candidates += entries.len();
            blocks += encode_blocks(&entries, blocks, &mut bytes);
        }
        let payload: usize = bytes.len() - 256 * BLOCK_UNIT;
        assert_eq!(bytes.len(), 256 * BLOCK_UNIT, "exact={exact}");
        assert_eq!(blocks, 256);
        assert!(candidates * 1024 < bytes.len(), "{payload}");
    }
}

#[test]
fn a_long_segment_has_full_blocks_and_one_short_block() {
    let path = seen_block_path("long-segment");
    let entries: Vec<Cand> = (0..5000).map(|n| cand(n, None)).collect();
    let mut bytes = Vec::new();
    let blocks = encode_blocks(&entries, 7, &mut bytes);
    assert!(blocks >= 3);
    assert!(bytes.len() % BLOCK_UNIT == 0 && bytes.len() < blocks as usize * CAND_BLOCK);
    let segment = Segment {
        offset: 0,
        bytes: bytes.len() as u64,
        first_block: 7,
        entries: 5000,
    };
    fs::write(&path, &bytes).unwrap();
    assert_eq!(read(&path, false, segment).unwrap(), entries);
    fs::remove_file(path).unwrap();
}
