use super::fixture::with_unmoved_flat_search;
use super::*;
use std::collections::HashMap;

struct Table(HashMap<u128, StateId>);

impl IdLookup for Table {
    fn lookup(
        &mut self,
        queries: &[IdQuery<'_>],
        out: &mut Vec<Option<StateId>>,
    ) -> Result<(), SeenError> {
        out.extend(queries.iter().map(|query| self.0.get(&query.fp).copied()));
        Ok(())
    }
}

fn fp(n: u32) -> u128 {
    (u128::from(n.wrapping_mul(0x9E37_79B9)) << 96) | u128::from(n)
}

fn rows(sources: std::ops::Range<u32>) -> (EdgeBuffers, Vec<(StateId, u32, StateId, Vec<u8>)>) {
    let mut buffer = EdgeBuffers::default();
    let mut expected = Vec::new();
    for source in sources {
        for t in 0..3u32 {
            let target = (source * 7 + t * 13) % 50;
            let payload = vec![source as u8, t as u8];
            buffer.push(EdgeRow {
                source,
                t,
                target_fp: fp(target),
                target_key: None,
                payload: payload.clone().into(),
            });
            expected.push((source, t, target, payload));
        }
    }
    (buffer, expected)
}

fn spool_files(search: &Search<'_, '_>, shared: &Shared<'_>) -> usize {
    let _ = search;
    let folder = &shared.graph.spill.as_ref().unwrap().path;
    fs::read_dir(folder)
        .unwrap()
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("edge"))
        .count()
}

#[test]
fn the_spool_of_a_search_resolves_and_leaves_nothing() {
    let _slabs = row_slab::test_pin::pin(0);
    with_unmoved_flat_search(false, |search| {
        let mut shared = search.shared.lock().unwrap();
        let stored = shared.graph.states.len();
        let (first, mut expected) = rows(0..20);
        let (second, more) = rows(20..40);
        search.seen_disk.hand_edges(first);
        search.join_edges(&mut shared, 2).unwrap();
        assert_eq!(spool_files(search, &shared), 1);
        search.seen_disk.hand_edges(second);
        expected.extend(more);
        let mut ids = Table((0..50).map(|n| (fp(n), n + 100)).collect());
        let mut delivered = Vec::new();
        let end = search
            .resolve_edges_with(&mut shared, 2, &mut ids, &mut |graph, edge| {
                assert_eq!(graph.states.len(), stored);
                delivered.push((
                    edge.source,
                    edge.t,
                    edge.target - 100,
                    edge.payload.into_vec(),
                ));
                Ok(())
            })
            .unwrap();
        assert_eq!(end, EdgeEnd::Delivered(expected.len() as u64));
        expected.sort_by_key(|edge| (edge.0, edge.1));
        assert_eq!(delivered, expected);
        assert_eq!(spool_files(search, &shared), 0);
        assert_eq!(search.seen.phase_b_live_bytes(), 0);
        let end = search
            .resolve_edges_with(&mut shared, 3, &mut ids, &mut |_, _| unreachable!())
            .unwrap();
        assert_eq!(end, EdgeEnd::Delivered(0));
    });
}

#[test]
fn a_stopped_search_drops_the_spool_and_the_rows_not_joined() {
    let _slabs = row_slab::test_pin::pin(0);
    with_unmoved_flat_search(false, |search| {
        let mut shared = search.shared.lock().unwrap();
        let (first, _) = rows(0..10);
        let (second, _) = rows(10..20);
        search.seen_disk.hand_edges(first);
        search.join_edges(&mut shared, 2).unwrap();
        search.seen_disk.hand_edges(second);
        search.stopped.store(true, Ordering::Relaxed);
        let mut ids = Table(HashMap::new());
        let end = search
            .resolve_edges_with(&mut shared, 2, &mut ids, &mut |_, _| unreachable!())
            .unwrap();
        assert_eq!(end, EdgeEnd::Stopped);
        assert_eq!(spool_files(search, &shared), 0);
        search.stopped.store(false, Ordering::Relaxed);
        let end = search
            .resolve_edges_with(&mut shared, 2, &mut ids, &mut |_, _| unreachable!())
            .unwrap();
        assert_eq!(end, EdgeEnd::Delivered(0));
    });
}
