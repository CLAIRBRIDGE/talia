use super::*;

fn write_rows(
    folder: &Folder,
    name: &str,
    enabled: bool,
    direct: bool,
    rows: &[Vec<u8>],
) -> LevelFile {
    let mut writer = LevelWriter::create(folder.0.join(name), 37, direct).unwrap();
    writer.set_compression(enabled);
    let mut reserved = 0;
    let mut reserve = |n| {
        reserved += n;
        Ok(())
    };
    for (i, row) in rows.iter().enumerate() {
        writer
            .push(
                37 + i,
                if row.is_empty() {
                    CONSTRAINT_STOPPED
                } else {
                    QUEUED
                },
                row,
                &mut reserve,
            )
            .unwrap();
    }
    let level = writer.finish(&mut reserve).unwrap();
    assert_eq!(level.bytes(), reserved);
    assert_eq!(level.bytes(), fs::metadata(&level.path).unwrap().len());
    level
}

#[test]
fn level_codec_roundtrip() {
    let folder = Folder::new("codec-roundtrip");
    let mut writer = LevelWriter::create(folder.0.join("level"), 0, false).unwrap();
    writer.set_compression(true);
    writer.encoder.cpu.total = Some(0);
    let row = vec![19; BLOCK_BYTES + 11];
    writer.push(0, QUEUED, &row, &mut no_budget).unwrap();
    writer.flush(&mut no_budget).unwrap();
    let encode = writer.encoder.cpu.total.unwrap();
    assert!(writer.encoder.owned_bytes() > row.len());
    let level = writer.finish(&mut no_budget).unwrap();
    let mut reader = LevelReader::open(&level).unwrap();
    reader.decoder.cpu.total = Some(0);
    let LevelRead::Block(rows) = reader.next_block(&|| false).unwrap() else {
        panic!()
    };
    assert_eq!(rows[0].1.as_bytes(), row);
    let decode = reader.decoder.cpu.total.unwrap();
    #[cfg(target_os = "linux")]
    assert!(encode > 0 && decode > 0);
    assert!(reader.decoder.owned_bytes() > row.len());
    eprintln!(
        "level_codec_roundtrip logical={} physical={} compress_cpu_ns={encode} decompress_cpu_ns={decode}",
        HEADER_BYTES + row.len() + RECORD_HEAD_BYTES + CHECKSUM_BYTES,
        level.bytes()
    );
}

#[test]
fn level_codec_index() {
    let folder = Folder::new("codec-index");
    let rows = [
        vec![1; BLOCK_BYTES / 2],
        vec![],
        vec![2; BLOCK_BYTES / 2],
        vec![3; BLOCK_BYTES / 2],
    ];
    let level = write_rows(&folder, "level", true, false, &rows);
    corrupt(&level, |bytes| bytes[HEADER_BYTES] ^= 8);
    let found = level.read_positions(&[1, 2]).unwrap();
    assert_eq!(found.len(), 2);
    for ((p, id, state), i) in found.iter().zip([2, 3]) {
        assert_eq!((*p, *id), (i as u64 - 1, i + 37));
        assert_eq!(state.as_bytes(), rows[i]);
    }
    assert!(level.read_positions(&[0]).is_err());
}

#[test]
fn level_codec_incompressible() {
    let folder = Folder::new("codec-incompressible");
    let mut seed = 3511u64;
    let row: Vec<u8> = (0..BLOCK_BYTES - 128)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as u8
        })
        .collect();
    let rows = [row];
    let raw = write_rows(&folder, "raw", false, false, &rows);
    let fallback = write_rows(&folder, "fallback", true, false, &rows);
    assert!(fs::read(&raw.path).unwrap() == fs::read(&fallback.path).unwrap());
    assert_eq!(read_all(&fallback).unwrap()[0].1, rows[0]);
}

#[test]
fn level_codec_parity() {
    let folder = Folder::new("codec-parity");
    let rows = [
        vec![2; 800_000],
        vec![],
        vec![3; BLOCK_BYTES + 1],
        vec![4; 7],
    ];
    let raw = write_rows(&folder, "raw", false, false, &rows);
    let expected = read_all(&raw).unwrap();
    for direct in [false, true] {
        let level = write_rows(&folder, &format!("codec-{direct}"), true, direct, &rows);
        assert_eq!(raw.logical_bytes, level.logical_bytes);
        assert!(level.bytes() < raw.bytes());
        assert_eq!(expected, read_all(&level).unwrap());
        for (pos, id, state) in level.read_positions(&[0, 1, 2]).unwrap() {
            assert_eq!(expected[pos as usize], (id, state.as_bytes().to_vec()));
        }
    }
    let source = include_str!("../../tests/fixtures/level_disk/grid.tal")
        .replace("const side = 40", "const side = 7");
    let checked = crate::check::check(crate::parser::parse("codec.tal", &source).unwrap()).unwrap();
    let compilation = crate::backend::compile(&checked, "Codec").unwrap();
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|j| j.spec == "main")
        .cloned()
        .collect();
    let run = |disable| {
        check_with_options(
            &compilation.source,
            &checked,
            &jobs,
            &Options {
                workers: 1,
                fingerprint: true,
                memory_limit_mb: Some(0),
                spill_directory: Some(folder.0.clone()),
                disabled_optimizations: DisabledOptimizations {
                    level_block_compression: disable,
                    ..Default::default()
                },
                ..Options::default()
            },
            true,
        )
    };
    let control = run(true);
    assert!(
        control
            .jobs
            .iter()
            .any(|j| j.property == "corner" && j.trace.is_some())
    );
    assert_eq!(run(false).json(), control.json());
}

#[test]
fn level_codec_corrupt() {
    let folder = Folder::new("codec-corrupt");
    let level = write_rows(&folder, "level", true, false, &[vec![12; 9000]]);
    let good = fs::read(&level.path).unwrap();
    assert_eq!(&good[..4], ZSTD_MAGIC);
    let body = good.len() - CHECKSUM_BYTES;
    for field in [0, 4, 12, 16, HEADER_BYTES, body] {
        let mut bad = good.clone();
        bad[field..field + 4].fill(255);
        if field == HEADER_BYTES {
            let sum = checksum(&bad[..body]);
            bad[body..].copy_from_slice(&sum);
        }
        fs::write(&level.path, bad).unwrap();
        assert!(read_all(&level).is_err(), "sequential field {field}");
        assert!(level.read_positions(&[0]).is_err(), "indexed field {field}");
    }
    let mut decoder = codec::Decoder::default();
    assert!(
        decoder
            .decode(&good[HEADER_BYTES..body], usize::MAX)
            .is_err()
    );
    assert_eq!(decoder.owned_bytes(), 0);
}

#[test]
fn level_codec_checks_checksum_before_decoding() {
    let folder = Folder::new("codec-checksum-first");
    let level = write_rows(&folder, "level", true, false, &[vec![12; 9000]]);
    let mut bytes = fs::read(&level.path).unwrap();
    assert_eq!(&bytes[..4], ZSTD_MAGIC);
    bytes[HEADER_BYTES] ^= 0xff;
    fs::write(&level.path, &bytes).unwrap();
    for error in [
        read_all(&level).unwrap_err(),
        level.read_positions(&[0]).unwrap_err(),
    ] {
        assert!(error.contains("wrong checksum"), "{error}");
    }

    let body = bytes.len() - CHECKSUM_BYTES;
    let sum = checksum(&bytes[..body]);
    bytes[body..].copy_from_slice(&sum);
    fs::write(&level.path, &bytes).unwrap();
    for error in [
        read_all(&level).unwrap_err(),
        level.read_positions(&[0]).unwrap_err(),
    ] {
        assert!(error.contains("zstd"), "{error}");
    }
}
