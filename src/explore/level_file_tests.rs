use super::*;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("talia-level-file-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn no_budget(_: u64) -> Result<(), String> {
    Ok(())
}

fn state(id: usize, length: usize) -> Vec<u8> {
    (0..length).map(|index| (id * 31 + index) as u8).collect()
}

#[test]
fn level_file_writer_and_reader_charge_owned_capacities() {
    let folder = Folder::new("owned-capacities");
    let mut writer = LevelWriter::create(folder.0.join("level.log"), 0, false).unwrap();
    writer
        .push(0, QUEUED, &state(0, 10_000), &mut no_budget)
        .unwrap();
    let expected_writer = std::mem::size_of::<LevelWriter>()
        + writer.path.capacity()
        + writer.block.capacity()
        + writer.blocks.capacity() * std::mem::size_of::<BlockAt>();
    assert_eq!(writer.owned_bytes(), expected_writer);
    let file = writer.finish(&mut no_budget).unwrap();
    assert_eq!(
        file.owned_bytes(),
        std::mem::size_of::<LevelFile>()
            + file.path.capacity()
            + file.blocks.capacity() * std::mem::size_of::<BlockAt>()
    );
    let mut reader = LevelReader::open(&file).unwrap();
    let _ = reader.next_block(&|| false).unwrap();
    assert_eq!(
        reader.owned_bytes(),
        std::mem::size_of::<LevelReader>() + reader.path.capacity() + reader.buffer.capacity()
    );
}

fn write(folder: &Folder, first: usize, lengths: &[usize]) -> LevelFile {
    write_with(folder, "level.log", first, lengths, false)
}

fn write_with(
    folder: &Folder,
    name: &str,
    first: usize,
    lengths: &[usize],
    direct: bool,
) -> LevelFile {
    let mut writer = LevelWriter::create(folder.0.join(name), first, direct).unwrap();
    for (index, length) in lengths.iter().enumerate() {
        let id = first + index;
        let (flags, bytes) = if index % 2 == 0 {
            (QUEUED, state(id, *length))
        } else {
            (CONSTRAINT_STOPPED, Vec::new())
        };
        writer.push(id, flags, &bytes, &mut no_budget).unwrap();
    }
    writer.finish(&mut no_budget).unwrap()
}

fn read_all(level: &LevelFile) -> Result<Vec<(usize, Vec<u8>)>, String> {
    let mut reader = LevelReader::open(level)?;
    let mut states = Vec::new();
    loop {
        match reader.next_block(&|| false)? {
            LevelRead::Block(block) => states.extend(
                block
                    .into_iter()
                    .map(|(id, encoded)| (id, encoded.as_bytes().to_vec())),
            ),
            LevelRead::End => return Ok(states),
            LevelRead::Stopped => unreachable!("no stop was asked"),
        }
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
#[path = "level_file_compression_tests.rs"]
mod compression;

fn corrupt(level: &LevelFile, edit: impl FnOnce(&mut Vec<u8>)) {
    let mut bytes = fs::read(&level.path).unwrap();
    edit(&mut bytes);
    fs::write(&level.path, bytes).unwrap();
}

#[test]
fn a_level_file_gives_its_waiting_states_in_id_order_across_blocks() {
    let folder = Folder::new("order");
    let mut lengths = vec![100_000; 40];
    lengths[20] = BLOCK_BYTES + 7;
    lengths.extend([3, 0, 20]);
    let level = write(&folder, 1_000, &lengths);
    assert_eq!(level.waiting(), lengths.len().div_ceil(2));
    let states = read_all(&level).unwrap();
    let expected: Vec<_> = lengths
        .iter()
        .enumerate()
        .filter(|(index, _)| index % 2 == 0)
        .map(|(index, length)| (1_000 + index, state(1_000 + index, *length)))
        .collect();
    assert_eq!(states, expected);
    assert_eq!(fs::metadata(&level.path).unwrap().len(), level.bytes());
}

#[test]
fn an_empty_level_file_ends_at_once() {
    let folder = Folder::new("empty");
    let level = write(&folder, 5, &[]);
    assert_eq!((level.waiting(), level.bytes()), (0, 0));
    assert_eq!(read_all(&level).unwrap(), []);
}

#[test]
fn a_record_out_of_id_order_is_refused() {
    let folder = Folder::new("refused");
    let mut writer = LevelWriter::create(folder.0.join("level.log"), 7, false).unwrap();
    writer.push(7, QUEUED, b"a", &mut no_budget).unwrap();
    let error = writer.push(9, QUEUED, b"b", &mut no_budget).unwrap_err();
    assert!(
        error.contains("record 9 comes where record 8 belongs"),
        "{error}"
    );
}

#[test]
fn a_damaged_level_file_is_an_error_and_never_a_shorter_level() {
    let folder = Folder::new("damaged");
    let lengths = [40, 0, 50, 0, 60];
    let cases: [(&str, Box<dyn Fn(&mut Vec<u8>)>); 7] = [
        (
            "wrong checksum",
            Box::new(|bytes| bytes[HEADER_BYTES + 7] ^= 1),
        ),
        (
            "block of state 3 is longer than the rest of the file",
            Box::new(|bytes| bytes.truncate(bytes.len() - 1)),
        ),
        (
            "bytes after its last record",
            Box::new(|bytes| bytes.push(0)),
        ),
        ("no block mark", Box::new(|bytes| bytes[0] = b'X')),
        ("where state 3 belongs", Box::new(|bytes| bytes[4] = 4)),
        (
            "longer than the rest of the file",
            Box::new(|bytes| bytes[19] = 0xff),
        ),
        (
            "ends inside a record",
            Box::new(|bytes| {
                bytes[130] = 70;
                let body = bytes.len() - CHECKSUM_BYTES;
                let sum = checksum(&bytes[..body]);
                bytes[body..].copy_from_slice(&sum);
            }),
        ),
    ];
    for (expected, edit) in cases {
        let _ = fs::remove_file(folder.0.join("level.log"));
        let level = write(&folder, 3, &lengths);
        corrupt(&level, edit);
        let error = read_all(&level).unwrap_err();
        assert!(
            error.contains("is damaged") && error.contains(expected),
            "{expected}: {error}"
        );
    }
}

#[test]
fn a_stop_comes_before_a_block_and_the_read_goes_on_after_it() {
    let folder = Folder::new("stop");
    let level = write(&folder, 0, &[10, 0, 10]);
    let mut reader = LevelReader::open(&level).unwrap();
    assert!(matches!(
        reader.next_block(&|| true).unwrap(),
        LevelRead::Stopped
    ));
    let LevelRead::Block(block) = reader.next_block(&|| false).unwrap() else {
        panic!("the block follows the stop");
    };
    assert_eq!(block.iter().map(|(id, _)| *id).collect::<Vec<_>>(), [0, 2]);
    assert!(matches!(
        reader.next_block(&|| true).unwrap(),
        LevelRead::End
    ));
}

#[test]
fn the_disk_budget_is_asked_before_each_block_is_written() {
    let folder = Folder::new("budget");
    let mut writer = LevelWriter::create(folder.0.join("level.log"), 0, false).unwrap();
    let mut asked = Vec::new();
    let mut reserve = |bytes: u64| {
        asked.push(bytes);
        if asked.len() == 2 {
            Err("spill disk limit reached".to_string())
        } else {
            Ok(())
        }
    };
    let big = vec![1u8; BLOCK_BYTES / 2];
    writer.push(0, QUEUED, &big, &mut reserve).unwrap();
    writer.push(1, QUEUED, &big, &mut reserve).unwrap();
    let error = writer.push(2, QUEUED, &big, &mut reserve).unwrap_err();
    assert_eq!(error, "spill disk limit reached");
    assert_eq!(
        fs::metadata(folder.0.join("level.log")).unwrap().len(),
        asked[0]
    );
}

#[test]
fn deleted_and_abandoned_level_files_return_their_disk_reservations() {
    let folder = Folder::new("release");
    for direct in [false, true] {
        let mut spill = NativeSpill::new(&Options {
            spill_directory: Some(folder.0.clone()),
            disk_limit_bytes: Some(4 * BLOCK_BYTES as u64),
            ..Options::default()
        })
        .unwrap();
        let path = spill.path.join("level.log");
        for abandon in [false, true, false] {
            let mut writer = LevelWriter::create(path.clone(), 0, direct).unwrap();
            let state = vec![1; BLOCK_BYTES / 2];
            let mut reserve = |bytes| spill.reserve(bytes, 0);
            for id in 0..4 {
                writer.push(id, QUEUED, &state, &mut reserve).unwrap();
            }
            let released = if abandon {
                writer.abandon()
            } else {
                let file = writer.finish(&mut reserve).unwrap();
                assert_eq!(fs::metadata(&path).unwrap().len(), file.bytes());
                file.remove()
            };
            assert!(released > 0);
            spill.release(released);
            assert_eq!(spill.used, 0);
            assert!(!path.exists());
        }
    }
}

#[test]
fn a_failed_level_file_deletion_returns_no_disk_credit() {
    let folder = Folder::new("remove-fails");
    let file = write(&folder, 0, &[10]);
    fs::remove_file(&file.path).unwrap();
    fs::create_dir(&file.path).unwrap();
    assert_eq!(file.remove(), 0);
}

fn expected(first: usize, lengths: &[usize]) -> Vec<(usize, Vec<u8>)> {
    lengths
        .iter()
        .enumerate()
        .filter(|(index, _)| index % 2 == 0)
        .map(|(index, length)| (first + index, state(first + index, *length)))
        .collect()
}

#[test]
fn a_direct_level_file_has_the_bytes_of_a_buffered_one_and_reads_back_equal() {
    let folder = Folder::new("direct");
    let request = Options {
        direct_io: true,
        ..Options::default()
    };
    let wanted = direct_io::wanted(&request);
    assert_eq!(wanted, direct_io::AVAILABLE);
    let mut crossing = vec![100_000; 40];
    crossing[20] = BLOCK_BYTES + 7;
    crossing.extend([3, 0, 20]);
    let cases: [(&str, Vec<usize>); 5] = [
        ("crossing", crossing),
        ("empty", Vec::new()),
        ("one", vec![1]),
        ("odd", vec![4_093, 0, 5]),
        ("past the bound", vec![100_003; 200]),
    ];
    for (name, lengths) in cases {
        let buffered = write_with(&folder, &format!("{name}.buffered"), 11, &lengths, false);
        let direct = write_with(&folder, &format!("{name}.direct"), 11, &lengths, wanted);
        assert_eq!(direct.direct, direct_io::AVAILABLE, "{name}");
        if !wanted {
            let writer = write_with(&folder, &format!("{name}.forced"), 11, &lengths, true);
            assert!(writer.direct);
            assert_eq!(writer.bytes(), buffered.bytes(), "{name}");
            assert!(
                fs::read(&writer.path).unwrap() == fs::read(&buffered.path).unwrap(),
                "{name}: the block writer differs"
            );
            assert!(
                read_all(&writer).unwrap() == expected(11, &lengths),
                "{name}: the block reader differs"
            );
        }
        assert_eq!(direct.bytes(), buffered.bytes(), "{name}");
        assert!(
            fs::read(&direct.path).unwrap() == fs::read(&buffered.path).unwrap(),
            "{name}: the bytes differ"
        );
        assert!(
            read_all(&direct).unwrap() == expected(11, &lengths),
            "{name}: the states differ"
        );
    }
}

#[test]
fn a_damaged_direct_level_file_is_an_error() {
    let folder = Folder::new("direct-damaged");
    let edits: [(&str, Box<dyn Fn(&mut Vec<u8>)>); 3] = [
        (
            "wrong checksum",
            Box::new(|bytes| bytes[HEADER_BYTES + 7] ^= 1),
        ),
        (
            "longer than the rest of the file",
            Box::new(|bytes| bytes.truncate(bytes.len() - 1)),
        ),
        (
            "bytes after its last record",
            Box::new(|bytes| bytes.push(0)),
        ),
    ];
    for (index, (expected, edit)) in edits.into_iter().enumerate() {
        let level = write_with(&folder, &format!("{index}"), 3, &[5_000, 0, 9_000], true);
        corrupt(&level, edit);
        let error = read_all(&level).unwrap_err();
        assert!(
            error.contains("is damaged") && error.contains(expected),
            "{expected}: {error}"
        );
    }
}

#[test]
fn a_failed_direct_write_is_an_error_of_the_level_file() {
    let folder = Folder::new("direct-failed");
    let path = folder.0.join("level.log");
    fs::write(&path, b"").unwrap();
    let file = File::open(&path).unwrap();
    let writer = direct_io::DirectWriter::with_file(path.clone(), file, false).unwrap();
    let mut level = LevelWriter::with_writer(path.clone(), 0, writer);
    let big = vec![1u8; BLOCK_BYTES / 2];
    let mut error = None;
    for id in 0..40 {
        if let Err(failed) = level.push(id, QUEUED, &big, &mut no_budget) {
            error = Some(failed);
            break;
        }
    }
    let error = error.unwrap_or_else(|| level.finish(&mut no_budget).err().unwrap());
    assert!(
        error.starts_with(&format!(
            "cannot write native level file {}",
            path.display()
        )),
        "{error}"
    );
}
