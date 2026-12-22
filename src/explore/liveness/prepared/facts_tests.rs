use super::*;
use std::sync::atomic::AtomicBool;

fn builder(words: usize, rows: bool) -> EdgeBuilder<'static> {
    EdgeBuilder {
        scenario: "s".into(),
        steps: Vec::new(),
        words,
        wide: false,
        rows,
        permute: false,
        view: rows,
        variables: 3,
        instances: (0..70)
            .map(|n| ActionInstance {
                symbol: SymbolId(n % 2),
                arguments: vec![],
            })
            .collect(),
        faults: Mutex::new(Vec::new()),
        resolved: (0..64 * words).map(|_| AtomicBool::new(false)).collect(),
        peak: std::sync::atomic::AtomicUsize::new(0),
    }
}

fn payload(flags: u64, label: u32, words: &[u64]) -> Vec<u8> {
    let mut bytes = flags.to_le_bytes().to_vec();
    bytes.extend_from_slice(&label.to_le_bytes());
    for word in words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes
}

fn error(message: &str) -> RuntimeError {
    RuntimeError {
        stop: None,
        message: message.into(),
        source: crate::ast::Span {
            file: String::new(),
            line: 0,
            column: 0,
            start: 0,
            end: 0,
            node: None,
        },
    }
}

#[test]
fn a_payload_parses_into_its_parts() {
    let facts = builder(2, false)
        .parse(&payload(0b101, 7, &[1, 2, 3, 4]))
        .unwrap();
    assert_eq!(facts.flags, 0b101);
    assert_eq!(facts.label, Some(6));
    assert_eq!(facts.row, vec![1, 2]);
    assert_eq!(facts.faulty, vec![3, 4]);
    assert!(facts.rows.is_none());
    let none = builder(0, false).parse(&payload(1, 0, &[])).unwrap();
    assert_eq!((none.label, none.row.len()), (None, 0));
}

#[test]
fn bytes_of_another_size_do_not_parse() {
    assert!(builder(1, false).parse(&payload(1, 0, &[1])).is_none());
    assert!(builder(0, false).parse(&payload(1, 0, &[1])).is_none());
    assert!(builder(0, true).parse(&payload(1, 0, &[])).is_none());
    assert!(builder(0, true).parse(&payload(1, 0, &[0, 0, 0])).is_none());
}

#[test]
fn the_rows_part_gives_the_graph_edge() {
    let mut bytes = payload(1, 5, &[]);
    for word in [0b101u64, 1 << 3 | 1, 1] {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes.extend_from_slice(&4u32.to_le_bytes());
    bytes.extend_from_slice(&[7, 8, 9]);
    let builder = builder(0, true);
    let facts = builder.parse(&bytes).unwrap();
    let edge = builder.graph_edge(&facts, 42, 0).unwrap();
    assert_eq!(edge.target, 42);
    assert_eq!(edge.transition, Some(4));
    assert!(edge.changes_state);
    assert_eq!(edge.changed_variables, vec![true, false, true]);
    let symbols: Vec<usize> = edge.fairness_instances.iter().map(|i| i.symbol.0).collect();
    assert_eq!(symbols, vec![0, 1]);
    assert_eq!(edge.concrete_successor.unwrap().as_bytes(), &[7, 8, 9]);
    let mut none = payload(0, 0, &[]);
    for word in [0u64, 0, 0] {
        none.extend_from_slice(&word.to_le_bytes());
    }
    none.extend_from_slice(&0u32.to_le_bytes());
    let facts = builder.parse(&none).unwrap();
    let edge = builder.graph_edge(&facts, 0, 0).unwrap();
    assert!(edge.concrete_successor.is_none() && edge.fairness_instances.is_empty());
}

#[test]
fn an_error_is_found_by_its_column_and_its_step_and_then_goes() {
    let builder = builder(1, false);
    {
        let mut kept = builder.faults.lock().unwrap();
        kept.push((3, (5, 1), error("late")));
        kept.push((3, (2, 0), error("first")));
        kept.push((9, (2, 0), error("other column")));
    }
    assert!(builder.errors(&[0], (2, 0)).is_empty());
    assert!(builder.errors(&[1 << 3], (4, 4)).is_empty());
    let found = builder.errors(&[1 << 3], (2, 0));
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].0, found[0].1.message.as_str()), (3, "first"));
    assert_eq!(builder.kept_faults(), 1);
}

#[test]
fn a_resolved_column_keeps_no_error() {
    let builder = builder(1, false);
    builder
        .faults
        .lock()
        .unwrap()
        .push((3, (5, 1), error("late")));
    builder
        .faults
        .lock()
        .unwrap()
        .push((4, (5, 2), error("other")));
    builder.resolve(3);
    assert_eq!(builder.kept_faults(), 1);
    assert!(builder.resolved[3].load(std::sync::atomic::Ordering::Relaxed));
}

#[test]
fn an_entry_of_the_fault_list_takes_under_400_bytes() {
    if !crate::test_tools::own_process::proceed(
        module_path!(),
        "an_entry_of_the_fault_list_takes_under_400_bytes",
    ) {
        return;
    }
    fn resident() -> u64 {
        crate::memory::read_resident_bytes().expect("resident memory size")
    }
    const N: usize = 200_000;
    let builder = builder(1, false);
    let file = "x".repeat(60);
    let before = resident();
    {
        let mut kept = builder.faults.lock().unwrap();
        for index in 0..N {
            let mut failure = error(&format!("division by zero in step {index}"));
            failure.source.file = file.clone();
            kept.push((0, (index, 0), failure));
        }
    }
    let after = resident();
    assert!(
        after > before,
        "missing resident growth after inserting faults"
    );
    let per_entry = (after - before) / N as u64;
    println!("fault list entry: {per_entry} bytes resident");
    assert!(per_entry < 400, "{per_entry} bytes per entry");
    assert_eq!(builder.kept_faults(), N);
}

#[test]
fn a_standalone_builder_carries_the_successor_for_the_permutation_only() {
    let mut bytes = payload(1, 5, &[]);
    bytes.extend_from_slice(&0b011u64.to_le_bytes());
    bytes.extend_from_slice(&4u32.to_le_bytes());
    bytes.extend_from_slice(&[7, 8, 9]);
    for (view, kept) in [(false, None), (true, Some(vec![7u8, 8, 9]))] {
        let builder = EdgeBuilder::standalone("s", &[], 3, view, true);
        assert!(builder.permutes());
        let facts = builder.parse(&bytes).unwrap();
        assert_eq!(
            facts.rows.as_ref().unwrap().concrete.as_deref(),
            Some(&[7u8, 8, 9][..])
        );
        let edge = builder.graph_edge(&facts, 3, 2).unwrap();
        assert_eq!((edge.target, edge.permutation), (3, 2));
        assert_eq!(edge.changed_variables, vec![true, true, false]);
        assert_eq!(
            edge.concrete_successor
                .map(|state| state.as_bytes().to_vec()),
            kept,
            "view {view}"
        );
    }
    assert!(
        EdgeBuilder::standalone("s", &[], 3, false, false)
            .parse(&bytes[..bytes.len() - 1])
            .is_none()
    );
}
