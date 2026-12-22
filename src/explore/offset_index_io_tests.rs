use super::*;

#[test]
fn partial_key_index_write_hides_both_row_suffixes() {
    const CHILD: &str = "TALIA_TEST_KEY_INDEX_LIMIT_CHILD";
    const PASSED: &str = "partial key index write and rollback observed";
    if std::env::var_os(CHILD).is_none() {
        let (_, name) = concat!(
            module_path!(),
            "::partial_key_index_write_hides_both_row_suffixes"
        )
        .split_once("::")
        .unwrap();
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&child.stdout);
        assert!(
            child.status.success() && stdout.contains(PASSED),
            "child exited with {}\n{stdout}\n{}",
            child.status,
            String::from_utf8_lossy(&child.stderr),
        );
        return;
    }

    let folder = SpillDirectory(std::env::temp_dir().join(format!(
        "talia-offset-partial-{}-{}",
        std::process::id(),
        SPILL_ID.fetch_add(1, Ordering::Relaxed),
    )));
    let options = Options {
        spill_directory: Some(folder.0.clone()),
        disk_limit_bytes: Some(4 * direct_io::BLOCK as u64),
        ..Options::default()
    };
    let source = r#"
state n: Int
init { n = 0 }
action advance { next { n' = n + 1 } }
step { advance }
invariant nonnegative { n >= 0 }
spec main { allow Deadlock }
"#;
    let parsed = crate::parser::parse("offset-write.tal", source).unwrap();
    let checked = crate::check::check(parsed).unwrap();
    let compilation = crate::backend::compile(&checked, "Model").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = search_setup::prepare(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        &options,
        Instant::now(),
        None,
    )
    .unwrap_or_else(|_| panic!("the offset-write model prepares successfully"))
    .graph;

    let mut spill = NativeSpill::new(&options).unwrap();
    let state_path = spill.path.join("states.bin");
    let key_path = spill.path.join("keys.bin");
    let key_index = key_path.with_extension("offsets");
    let prefix = direct_io::BLOCK.div_ceil(OFFSET_ROW_BYTES) - 1;
    let state = EncodedState::from_slice(&[1]);
    let key = EncodedState::from_slice(&[2]);
    let row_and_offset = 1 + OFFSET_ROW_BYTES as u64;
    let initial_charge = 2 * prefix as u64 * row_and_offset;
    spill.reserve(initial_charge, prefix).unwrap();
    graph.spill = Some(spill);

    graph.states = StateTable::Memory(vec![state.clone(); prefix]);
    graph.keys = StateTable::new();
    graph.states.spill(state_path.clone()).unwrap();
    graph.keys.spill(key_path.clone()).unwrap();
    for _ in 0..prefix {
        graph.keys.push(Row::State(key.clone())).unwrap();
    }
    let state_reader = graph.states.disk_reader();
    let key_reader = graph.keys.disk_reader();
    assert_eq!(fs::metadata(&key_index).unwrap().len(), 0);

    let limit = (direct_io::BLOCK / 2 + 1) as u64;
    assert!(prefix as u64 + 1 < limit);
    let limits = libc::rlimit {
        rlim_cur: limit as libc::rlim_t,
        rlim_max: limit as libc::rlim_t,
    };
    // SAFETY: `limits` is initialized, and SIG_IGN is a valid SIGXFSZ disposition.
    unsafe {
        assert_ne!(libc::signal(libc::SIGXFSZ, libc::SIG_IGN), libc::SIG_ERR);
        assert_eq!(libc::setrlimit(libc::RLIMIT_FSIZE, &limits), 0);
    }

    let suffix = EncodedState::from_slice(&[3]);
    let error = push_spilled_state(
        &mut graph,
        Row::State(suffix.clone()),
        Some(suffix),
        NO_INDEX,
    )
    .unwrap_err();
    assert!(error.starts_with(&format!(
        "cannot write native column {}:",
        key_index.display()
    )));
    assert_eq!(fs::metadata(&key_index).unwrap().len(), limit);
    graph.states.sync().unwrap();
    graph.keys.sync().unwrap();
    for path in [&state_path, &key_path] {
        assert_eq!(fs::metadata(path).unwrap().len(), prefix as u64 + 1);
    }
    assert_eq!(
        graph.spill.as_ref().unwrap().used,
        initial_charge + 2 * row_and_offset
    );
    for (table, value) in [
        (&graph.states, &state),
        (&state_reader, &state),
        (&graph.keys, &key),
        (&key_reader, &key),
    ] {
        assert_eq!(table.len(), prefix);
        assert_eq!(&table.get(0).unwrap(), value);
        assert_eq!(&table.get(prefix - 1).unwrap(), value);
        assert!(table.get(prefix).is_err());
        assert_eq!(
            table.read_run(prefix - 1, 1).unwrap().as_slice(),
            std::slice::from_ref(value)
        );
        assert!(table.read_run(prefix - 1, 2).is_err());
    }
    drop((state_reader, key_reader));
    drop(graph);
    assert_eq!(fs::read_dir(&folder.0).unwrap().count(), 0);
    println!("{PASSED}");
}
