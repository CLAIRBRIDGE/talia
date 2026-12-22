use super::*;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("talia-direct-io-{}-{name}", std::process::id()));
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

fn pattern(length: usize) -> Vec<u8> {
    (0..length)
        .map(|index| (index * 7 + index / 251) as u8)
        .collect()
}

fn round_trip(folder: &Folder, length: usize, refuse: bool) -> Vec<u8> {
    let path = folder.0.join(format!("file-{length}-{refuse}"));
    let bytes = pattern(length);
    let mut writer = DirectWriter::create_with(path.clone(), refuse).unwrap();
    for piece in bytes.chunks(1_000) {
        writer.write(piece).unwrap();
    }
    assert_eq!(writer.finish().unwrap(), length as u64);
    assert_eq!(
        fs::metadata(&path).unwrap().len(),
        length as u64,
        "{length}"
    );
    let mut reader = DirectReader::open_with(&path, length as u64, refuse).unwrap();
    let mut back = Vec::new();
    reader.read_to_end(&mut back).unwrap();
    back
}

#[test]
fn a_direct_file_reads_back_equal_at_every_size() {
    let folder = Folder::new("sizes");
    let sizes = [
        0,
        1,
        ALIGN - 1,
        ALIGN,
        ALIGN + 1,
        BLOCK - 1,
        BLOCK,
        BLOCK + 1,
        (BLOCKS_PER_FILE + 3) * BLOCK + 12_345,
    ];
    for refuse in [false, true] {
        for length in sizes {
            assert!(
                round_trip(&folder, length, refuse) == pattern(length),
                "{length} bytes, refused {refuse}"
            );
        }
    }
}

#[test]
fn a_refused_direct_open_writes_the_file_through_the_page_cache() {
    let folder = Folder::new("refused");
    let path = folder.0.join("file");
    let (file, direct) = open(&path, true, true).unwrap();
    assert!(!direct);
    drop(file);
    assert!(fs::metadata(&path).is_ok());
    let (_, direct) = open(&path, false, true).unwrap();
    assert!(!direct);
    if AVAILABLE {
        let (_, direct) = open(&path, false, false).unwrap();
        assert!(direct, "this file system takes O_DIRECT");
    }
}

#[test]
fn a_failed_write_is_an_error_of_the_writer() {
    let folder = Folder::new("failed");
    let path = folder.0.join("file");
    fs::write(&path, b"").unwrap();
    let file = File::open(&path).unwrap();
    let mut writer = DirectWriter::with_file(path.clone(), file, false).unwrap();
    let block = vec![1u8; BLOCK];
    let mut failed = None;
    for _ in 0..2 * BLOCKS_PER_FILE {
        if let Err(error) = writer.write(&block) {
            failed = Some(error);
            break;
        }
    }
    let error = match failed {
        Some(error) => error,
        None => writer.finish().unwrap_err(),
    };
    assert!(!error.to_string().is_empty());
    assert_eq!(fs::metadata(&path).unwrap().len(), 0);
}

#[test]
fn a_failed_block_allocation_is_a_terminal_write_error() {
    let folder = Folder::new("allocation-failure");
    let path = folder.0.join("file");
    fail_next_block_allocation();
    let error = DirectWriter::create_bounded(path.clone(), 1).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
    assert!(!path.exists());

    let mut writer = DirectWriter::create(path.clone()).unwrap();
    fail_next_block_allocation();
    let error = writer.write(b"first write").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
    assert_eq!(writer.len(), 0);
    assert_eq!(writer.memory_bytes(), 0);
    assert_eq!(
        writer.write(b"another write").unwrap_err().kind(),
        error.kind()
    );
    assert_eq!(writer.finish().unwrap_err().kind(), error.kind());
    assert_eq!(fs::metadata(path).unwrap().len(), 0);
}

#[test]
fn a_row_given_to_the_writer_is_read_back_after_its_write() {
    let folder = Folder::new("rows");
    let path = folder.0.join("rows");
    let mut writer = DirectWriter::create(path.clone()).unwrap();
    let bytes = pattern(BLOCK + 10);
    writer.write(&bytes).unwrap();
    assert_eq!(
        (writer.sent(), writer.tail()),
        (BLOCK as u64, &bytes[BLOCK..])
    );
    writer.wait_written(BLOCK as u64).unwrap();
    assert!(fs::read(&path).unwrap() == bytes[..BLOCK]);
}
