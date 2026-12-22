use super::*;

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "talia-columns-{}-{name}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn buffered_offset_rows_cross_the_flush_boundary_intact() {
    let folder = Folder::new("offset-boundary");
    let path = folder.0.join("offsets");
    let mut column = FixedColumn::<28>::create(path.clone()).unwrap();
    let bytes = if cfg!(target_os = "macos") {
        256 * 1024
    } else {
        direct_io::BLOCK
    };
    let rows = bytes.div_ceil(28);
    let data: Vec<_> = (0..rows + 3).map(|id| [(id % 251) as u8; 28]).collect();
    for row in &data {
        column.push(*row).unwrap();
    }
    assert_eq!(column.written, rows);
    assert!(column.buffer.capacity() <= 2 * bytes);
    let mut crossing = [[0; 28]; 5];
    assert_eq!(column.get_rows(rows - 2, &mut crossing).unwrap(), 5);
    assert_eq!(crossing, data[rows - 2..]);
    assert_eq!(column.get(rows).unwrap(), Some(data[rows]));
    column.flush().unwrap();
    assert_eq!(fs::read(path).unwrap(), data.as_flattened());
}

#[test]
fn buffered_and_direct_columns_have_equal_rows_and_file_bytes_around_blocks() {
    let folder = Folder::new("sizes");
    let block_rows = direct_io::BLOCK / 16;
    for count in [
        0,
        1,
        block_rows - 1,
        block_rows,
        block_rows + 1,
        2 * block_rows + 1,
    ] {
        let bytes: Vec<_> = (0..count).map(|id| (id as u128).to_le_bytes()).collect();
        let buffered_path = folder.0.join(format!("{count}.buffered"));
        let direct_path = folder.0.join(format!("{count}.direct"));
        let mut buffered = FixedColumn::<16>::create(buffered_path.clone()).unwrap();
        let mut direct = FixedColumn::<16>::create_for(direct_path.clone(), true).unwrap();
        for row in &bytes {
            buffered.push(*row).unwrap();
            direct.push(*row).unwrap();
        }
        assert_eq!(buffered.len(), count);
        assert_eq!(direct.len(), count);
        assert!(buffered.memory_bytes() <= buffered.path.capacity() + direct_io::BLOCK);
        assert!(count == 0 || buffered.memory_bytes() >= 16);
        if count > 0 {
            assert_eq!(buffered.get(count - 1).unwrap(), Some(bytes[count - 1]));
            assert_eq!(direct.get(count - 1).unwrap(), Some(bytes[count - 1]));
        }
        assert_eq!(buffered.get(count).unwrap(), None);
        let mut back = vec![[0; 16]; count + 1];
        assert_eq!(buffered.get_rows(0, &mut back).unwrap(), count);
        assert_eq!(&back[..count], bytes);
        back.fill([0; 16]);
        assert_eq!(direct.get_rows(0, &mut back).unwrap(), count);
        assert_eq!(&back[..count], bytes);
        buffered.flush().unwrap();
        direct.direct.take().unwrap().finish().unwrap();
        assert_eq!(fs::read(buffered_path).unwrap(), bytes.as_flattened());
        assert_eq!(fs::read(direct_path).unwrap(), bytes.as_flattened());
    }
}

type Link = Option<(u32, u32)>;

fn link(parent: Option<Parent>) -> Link {
    parent.map(|parent| (parent.state.get(), parent.label))
}

fn sample_links(count: usize) -> Vec<Option<Parent>> {
    (0..count)
        .map(|id| (id % 7 != 0).then(|| Parent::new(id / 2, (id as u32).wrapping_mul(2654435761))))
        .collect()
}

fn links_of(table: &ParentTable) -> Vec<Link> {
    table.rows().map(|row| link(row.unwrap())).collect()
}

#[test]
fn the_memory_and_disk_parent_tables_give_equal_links() {
    let folder = Folder::new("parents");
    let parents = sample_links(140_000);
    let links: Vec<Link> = parents.iter().map(|parent| link(*parent)).collect();
    for direct in [false, true] {
        let mut memory = ParentTable::Memory(Vec::new());
        let mut moving = ParentTable::Memory(Vec::new());
        for (id, parent) in parents.iter().enumerate() {
            memory.push(*parent).unwrap();
            if id == 5_000 {
                moving
                    .move_to_disk(folder.0.join(format!("parents-{direct}.col")), direct)
                    .unwrap();
                assert!(matches!(moving, ParentTable::Disk(_)));
            }
            moving.push(*parent).unwrap();
        }
        assert_eq!(memory.len(), links.len());
        assert_eq!(moving.len(), links.len());
        assert_eq!(links_of(&memory), links, "direct {direct}");
        assert_eq!(links_of(&moving), links, "direct {direct}");
        assert_eq!(memory.rows().size_hint(), (links.len(), Some(links.len())));
        for id in [0, 1, 4_095, 4_096, 5_000, 5_001, 131_071, 131_072, 139_999] {
            assert_eq!(link(moving.get(id).unwrap().unwrap()), links[id], "id {id}");
            assert_eq!(
                link(memory.get(id).unwrap().unwrap()),
                link(moving.get(id).unwrap().unwrap())
            );
        }
        assert!(moving.get(links.len()).unwrap().is_none());
    }
}
