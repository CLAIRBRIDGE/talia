use super::*;

#[test]
fn empty_disk_tables_charge_their_indirect_owners() {
    let folder = SpillDirectory(std::env::temp_dir().join(format!(
        "talia-table-ledger-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed),
    )));
    fs::create_dir(&folder.0).unwrap();
    let mut exact = StateTable::new();
    let path = folder.0.join("states.bin");
    exact.spill(path.clone()).unwrap();
    let exact_floor = std::mem::size_of::<Mutex<File>>()
        + std::mem::size_of::<File>()
        + std::mem::size_of::<Mutex<OffsetIndex>>()
        + 6 * std::mem::size_of::<usize>()
        + path.with_extension("offsets").as_os_str().len();
    assert!(exact.memory_capacity_bytes() >= exact_floor);

    let mut rows = StateTable::fingerprints();
    let path = folder.0.join("fp.col");
    rows.spill(path.clone()).unwrap();
    let rows_floor = std::mem::size_of::<Mutex<FixedColumn<16>>>()
        + 2 * std::mem::size_of::<usize>()
        + path.as_os_str().len();
    assert!(rows.memory_capacity_bytes() >= rows_floor);

    let mut trace = StateTable::fingerprints();
    let options = Options {
        disabled_optimizations: DisabledOptimizations {
            direct_io: true,
            ..Default::default()
        },
        ..Default::default()
    };
    assert!(
        trace
            .spill_trace_until(&folder.0, &|| false, &options)
            .unwrap()
    );
    let trace_floor = std::mem::size_of::<Mutex<TraceRows>>()
        + folder.0.join("idx.col").as_os_str().len()
        + folder.0.join("chk.col").as_os_str().len();
    assert!(trace.memory_capacity_bytes() >= trace_floor);
}

#[test]
fn a_buffered_fingerprint_spill_writes_whole_blocks() {
    let path = std::env::temp_dir().join(format!(
        "talia-fp-blocks-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let mut table = StateTable::fingerprints();
    table.spill(path.clone()).unwrap();
    let block_rows = direct_io::BLOCK / 16;
    for id in 0..2 * block_rows + 1 {
        let row = (id as u128).to_le_bytes();
        table.push(Row::Fingerprint(row)).unwrap();
        if [
            1,
            block_rows - 1,
            block_rows,
            block_rows + 1,
            2 * block_rows + 1,
        ]
        .contains(&(id + 1))
        {
            assert_eq!(table.get(id).unwrap().as_bytes(), row);
            assert_eq!(
                fs::metadata(&path).unwrap().len(),
                ((id + 1) / block_rows * direct_io::BLOCK) as u64,
                "row {id}: only complete blocks reach disk"
            );
            assert!(table.memory_capacity_bytes() >= 16);
        }
    }
    let reader = table.disk_reader();
    assert_eq!(
        reader.get(2 * block_rows).unwrap(),
        table.get(2 * block_rows).unwrap()
    );
    drop(reader);
    drop(table);
    fs::remove_file(path).unwrap();
}

#[test]
fn table_spill_prefix_rollback_hides_disk_and_row_suffixes() {
    for fingerprints in [false, true] {
        let path = std::env::temp_dir().join(format!(
            "talia-prefix-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed),
        ));
        let mut table = if fingerprints {
            StateTable::fingerprints()
        } else {
            StateTable::new()
        };
        for n in 0..8 {
            let state = EncodedState::encode(&State(vec![Value::Int(n)]));
            table.push(Row::new(&state, fingerprints)).unwrap();
        }
        table.spill(path.clone()).unwrap();
        assert!(matches!(&table, StateTable::Rows(..)) == fingerprints);
        assert!(matches!(&table, StateTable::Disk { .. }) == !fingerprints);
        let prefix: Vec<_> = (0..6).map(|id| table.get(id).unwrap()).collect();
        table.keep_prefix(6);
        assert_eq!(table.len(), 6);
        for (id, row) in prefix.iter().enumerate() {
            assert_eq!(table.get(id).unwrap(), *row);
        }
        assert_eq!(table.disk_reader().len(), 6);
        drop(table);
        if !fingerprints {
            fs::remove_file(path.with_extension("offsets")).unwrap();
        }
        fs::remove_file(path).unwrap();
    }
}

#[test]
fn exact_offset_columns_share_appends_and_reject_corruption() {
    let folder = std::env::temp_dir().join(format!(
        "talia-offsets-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&folder).unwrap();
    for name in ["states.bin", "keys.bin"] {
        let path = folder.join(name);
        let mut table = StateTable::new();
        table
            .push(Row::State(EncodedState::from_bytes(vec![1, 2])))
            .unwrap();
        table.spill(path.clone()).unwrap();
        let reader = table.disk_reader();
        table
            .push(Row::State(EncodedState::from_bytes(vec![3, 4, 5])))
            .unwrap();
        assert_eq!(reader.len(), 2);
        assert_eq!(reader.get(1).unwrap().as_bytes(), &[3, 4, 5]);
        assert_eq!(reader.read_run(0, 2).unwrap().len(), 2);
        if let StateTable::Disk { offsets, .. } = &table {
            offsets.lock().unwrap().flush().unwrap();
        } else {
            panic!("expected exact disk table");
        }
        let mut index = OpenOptions::new()
            .write(true)
            .open(path.with_extension("offsets"))
            .unwrap();
        index.seek(SeekFrom::Start(0)).unwrap();
        index.write_all(&[255]).unwrap();
        assert!(reader.get(0).is_err());
        assert!(reader.read_run(0, 2).is_err());
        drop(index);
        drop(reader);
        drop(table);
        fs::remove_file(path.with_extension("offsets")).unwrap();
        fs::remove_file(path).unwrap();
    }
    fs::remove_dir(folder).unwrap();
}

#[test]
fn rows_appended_after_a_spill_read_back_whatever_the_tail_holds() {
    let path = std::env::temp_dir().join(format!(
        "talia-tail-{}-{}.bin",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let mut table = StateTable::new();
    table
        .push(Row::State(EncodedState::from_bytes(vec![9; 3])))
        .unwrap();
    table.spill(path.clone()).unwrap();
    let row = |id: usize| -> Vec<u8> { vec![(id % 251) as u8; 40 + (id * 7) % 500] };
    let view = table.disk_reader();
    let mut written = 1;
    while written < 2_500 {
        table
            .push(Row::State(EncodedState::from_bytes(row(written))))
            .unwrap();
        written += 1;
        if written % 300 == 0 || written == 2_499 {
            for id in [written - 1, 0, written / 2] {
                let expected = if id == 0 { vec![9; 3] } else { row(id) };
                assert_eq!(table.get(id).unwrap().as_bytes(), &expected[..], "{id}");
            }
            let run = table.read_run(written - 5, 5).unwrap();
            for (at, state) in run.iter().enumerate() {
                assert_eq!(state.as_bytes(), &row(written - 5 + at)[..]);
            }
        }
    }
    assert_eq!(view.get(0).unwrap().as_bytes(), &[9; 3]);
    assert_eq!(
        view.get(written - 1).unwrap().as_bytes(),
        &row(written - 1)[..]
    );
    let after = table.disk_reader();
    assert_eq!(after.len(), written);
    for id in [1, written / 3, written - 1] {
        assert_eq!(after.get(id).unwrap().as_bytes(), &row(id)[..], "{id}");
    }
    assert_eq!(after.read_run(0, written).unwrap().len(), written);
    drop((view, after, table));
    fs::remove_file(path.with_extension("offsets")).unwrap();
    fs::remove_file(path).unwrap();
}

#[test]
fn interrupted_exact_spill_keeps_the_memory_table() {
    for stop_at in [3, 4] {
        let path = std::env::temp_dir().join(format!(
            "talia-offset-stop-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed)
        ));
        let mut table = StateTable::new();
        table
            .push(Row::State(EncodedState::from_bytes(vec![1, 2])))
            .unwrap();
        let options = Options::default();
        let checks = std::cell::Cell::new(0);
        let stop = || {
            checks.set(checks.get() + 1);
            checks.get() >= stop_at
        };
        assert!(!table.spill_until(path.clone(), &stop, &options).unwrap());
        assert_eq!(checks.get(), stop_at);
        assert!(table.is_resident());
        assert_eq!(table.get(0).unwrap().as_bytes(), &[1, 2]);
        assert!(!path.with_extension("offsets").exists());
        assert!(!path.exists());
    }
}
