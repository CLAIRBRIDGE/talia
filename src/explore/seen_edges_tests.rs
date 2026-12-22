use super::*;
use std::collections::HashMap;

fn mix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn fp_of(n: u32, exact: bool) -> u128 {
    if BOUNDARY.get() {
        return match n % 4 {
            0 | 1 => 5u128 << 120,
            2 => (5u128 << 120) - 1,
            _ => 6u128 << 120,
        };
    }
    let n = if exact && n == 1 { 0 } else { n };
    (u128::from(mix(u64::from(n))) << 64) | u128::from(mix((u64::from(n) + 1) << 40))
}

fn key_of(n: u32) -> Vec<u8> {
    format!("state-{n}-{}", "k".repeat(n as usize % 7)).into_bytes()
}

thread_local! {
    static BOUNDARY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

struct Oracle {
    exact: bool,
    ids: HashMap<(u128, Vec<u8>), StateId>,
    last: Option<(u128, Vec<u8>)>,
    calls: usize,
    missing: Option<u128>,
}

impl Oracle {
    fn new(states: u32, exact: bool) -> Self {
        let ids = (0..states)
            .map(|n| {
                (
                    (fp_of(n, exact), if exact { key_of(n) } else { Vec::new() }),
                    n,
                )
            })
            .collect();
        Self {
            exact,
            ids,
            last: None,
            calls: 0,
            missing: None,
        }
    }
}

impl IdLookup for Oracle {
    fn restart(&mut self) {
        self.last = None;
    }

    fn lookup(
        &mut self,
        queries: &[IdQuery<'_>],
        out: &mut Vec<Option<StateId>>,
    ) -> Result<(), SeenError> {
        self.calls += 1;
        for query in queries {
            assert_eq!(query.key.is_some(), self.exact);
            let at = (query.fp, query.key.unwrap_or(&[]).to_vec());
            if let Some(last) = &self.last {
                assert!(*last <= at, "the queries are not ascending");
            }
            out.push(if self.missing == Some(query.fp) {
                None
            } else {
                self.ids.get(&at).copied()
            });
            self.last = Some(at);
        }
        Ok(())
    }
}

type Edge = (StateId, u32, StateId, Vec<u8>);

fn payload_of(source: u32, t: u32) -> Vec<u8> {
    let length = (mix(u64::from(source) << 20 | u64::from(t)) % 41) as usize;
    (0..length).map(|n| (source + t + n as u32) as u8).collect()
}

fn graph(sources: u32, states: u32) -> Vec<Edge> {
    let mut edges = Vec::new();
    for source in 0..sources {
        for t in 0..(mix(u64::from(source)) % 7) as u32 {
            let target = (mix(u64::from(source) * 31 + u64::from(t)) % u64::from(states)) as u32;
            edges.push((source, t, target, payload_of(source, t)));
        }
    }
    edges
}

struct Folder {
    spill: NativeSpill,
}

impl Folder {
    fn new() -> Self {
        let options = Options {
            disk_limit_bytes: Some(256 << 20),
            ..Options::default()
        };
        Self {
            spill: NativeSpill::new(&options).unwrap(),
        }
    }

    fn files(&self) -> Vec<String> {
        fs::read_dir(&self.spill.path)
            .unwrap()
            .flatten()
            .map(|entry| entry.file_name().to_string_lossy().into_owned())
            .filter(|name| name.starts_with("edge"))
            .collect()
    }
}

fn run(
    folder: &mut Folder,
    by_fp: bool,
    edges: &[Edge],
    exact: bool,
    workers: usize,
    chunks: usize,
    budget: usize,
    stop: bool,
    oracle: &mut Oracle,
) -> Result<(EdgeEnd, Vec<Edge>), SeenError> {
    let mut state = EdgeState::default();
    let set_live = |_: usize| {};
    let stopper = move || stop;
    let mut env = Env {
        ctx: &mut folder.spill,
        spill_of: |spill| spill,
        held: 0,
        direct: false,
        by_fp,
        exact,
        budget,
        set_live: &set_live,
        stop: &stopper,
    };
    let per_chunk = edges.len().div_ceil(chunks);
    for chunk in edges.chunks(per_chunk.max(1)) {
        let mut buffers: Vec<EdgeBuffers> = (0..workers).map(|_| EdgeBuffers::default()).collect();
        for (n, (source, t, target, payload)) in chunk.iter().enumerate() {
            buffers[n % workers].push(EdgeRow {
                source: *source,
                t: *t,
                target_fp: fp_of(*target, exact),
                target_key: exact.then(|| EncodedState::from_bytes(key_of(*target))),
                payload: payload.clone().into(),
            });
        }
        join(&mut state, &mut env, 3, buffers)?;
    }
    let spool = state.spool.take().expect("a spool");
    let mut delivered = Vec::new();
    let end = resolve(spool, &mut env, 3, oracle, &mut |_, edge| {
        delivered.push((edge.source, edge.t, edge.target, edge.payload.into_vec()));
        Ok(())
    })?;
    Ok((end, delivered))
}

fn expected(edges: &[Edge]) -> Vec<Edge> {
    let mut edges = edges.to_vec();
    edges.sort_by_key(|edge| (edge.0, edge.1));
    edges
}

fn the_edges_come_back_in_order_with_the_ids_of_their_targets_for(by_fp: bool) {
    let edges = graph(400, 900);
    assert!(edges.len() > 1_000);
    for exact in [false, true] {
        for (workers, chunks, budget) in [
            (1, 1, 1 << 20),
            (4, 5, 1 << 20),
            (3, 7, 2_048),
            (8, 20, 600),
            (2, 9, 64),
        ] {
            let mut folder = Folder::new();
            let mut oracle = Oracle::new(900, exact);
            let (end, delivered) = run(
                &mut folder,
                by_fp,
                &edges,
                exact,
                workers,
                chunks,
                budget,
                false,
                &mut oracle,
            )
            .unwrap();
            let name = format!("exact={exact} workers={workers} chunks={chunks} budget={budget}");
            assert_eq!(end, EdgeEnd::Delivered(edges.len() as u64), "{name}");
            assert_eq!(delivered, expected(&edges), "{name}");
            if budget < 1 << 20 {
                assert!(oracle.calls > 1, "{name}: one pass only");
            }
            assert_eq!(
                folder.files(),
                Vec::<String>::new(),
                "{name}: files left (by_fp={by_fp})"
            );
            assert_eq!(folder.spill.used, 0, "{name}: disk bytes left");
        }
    }
}

fn a_target_that_is_not_stored_is_an_error_for(by_fp: bool) {
    let edges = graph(50, 100);
    let mut folder = Folder::new();
    let mut oracle = Oracle::new(100, false);
    oracle.missing = Some(fp_of(edges[3].2, false));
    let error = run(
        &mut folder,
        by_fp,
        &edges,
        false,
        2,
        3,
        1 << 20,
        false,
        &mut oracle,
    )
    .unwrap_err();
    assert!(error.to_string().contains("count 7"), "{error}");
    assert_eq!(folder.files(), Vec::<String>::new());
}

fn a_lost_row_buffer_or_segment_gives_the_count_error_for(by_fp: bool) {
    let edges = graph(80, 100);
    for (fault, count) in [
        ("edge-drop-row", "count 6"),
        ("edge-lose-buffer", "count 6"),
        ("edge-drop-segment", "count 6"),
    ] {
        FAULT.set(Some(fault));
        let mut folder = Folder::new();
        let mut oracle = Oracle::new(100, false);
        let result = run(
            &mut folder,
            by_fp,
            &edges,
            false,
            2,
            2,
            1 << 20,
            false,
            &mut oracle,
        );
        FAULT.set(None);
        let error = result.unwrap_err();
        assert!(error.to_string().contains(count), "{fault}: {error}");
    }
}

fn a_stop_drops_the_spool_for(by_fp: bool) {
    let edges = graph(80, 100);
    let mut folder = Folder::new();
    let mut oracle = Oracle::new(100, false);
    let (end, delivered) = run(
        &mut folder,
        by_fp,
        &edges,
        false,
        2,
        2,
        1 << 20,
        true,
        &mut oracle,
    )
    .unwrap();
    assert_eq!(end, EdgeEnd::Stopped);
    assert!(delivered.is_empty());
    assert_eq!(folder.files(), Vec::<String>::new());
    assert_eq!(folder.spill.used, 0);
}

fn an_edge_spooled_twice_is_an_error_for(by_fp: bool) {
    let mut edges = graph(40, 100);
    edges.push(edges[5].clone());
    let mut folder = Folder::new();
    let mut oracle = Oracle::new(100, false);
    let error = run(
        &mut folder,
        by_fp,
        &edges,
        false,
        2,
        2,
        1 << 20,
        false,
        &mut oracle,
    )
    .unwrap_err();
    assert!(error.to_string().contains("twice"), "{error}");
}

fn empty_and_long_payloads_come_back_for(by_fp: bool) {
    let mut edges = graph(30, 50);
    for edge in &mut edges {
        edge.3 = match (edge.0 + edge.1) % 3 {
            0 => Vec::new(),
            1 => vec![7; 3],
            _ => vec![(edge.0 % 251) as u8; 70_000],
        };
    }
    let mut folder = Folder::new();
    let mut oracle = Oracle::new(50, true);
    let (end, delivered) = run(
        &mut folder,
        by_fp,
        &edges,
        true,
        2,
        3,
        1 << 20,
        false,
        &mut oracle,
    )
    .unwrap();
    assert_eq!(end, EdgeEnd::Delivered(edges.len() as u64));
    assert_eq!(delivered, expected(&edges));
}

#[test]
fn the_edges_come_back_in_order_with_the_ids_of_their_targets() {
    the_edges_come_back_in_order_with_the_ids_of_their_targets_for(false);
    the_edges_come_back_in_order_with_the_ids_of_their_targets_for(true);
}

#[test]
fn a_target_that_is_not_stored_is_an_error() {
    a_target_that_is_not_stored_is_an_error_for(false);
    a_target_that_is_not_stored_is_an_error_for(true);
}

#[test]
fn a_lost_row_buffer_or_segment_gives_the_count_error() {
    a_lost_row_buffer_or_segment_gives_the_count_error_for(false);
    a_lost_row_buffer_or_segment_gives_the_count_error_for(true);
}

#[test]
fn a_stop_drops_the_spool() {
    a_stop_drops_the_spool_for(false);
    a_stop_drops_the_spool_for(true);
}

#[test]
fn an_edge_spooled_twice_is_an_error() {
    an_edge_spooled_twice_is_an_error_for(false);
    an_edge_spooled_twice_is_an_error_for(true);
}

#[test]
fn empty_and_long_payloads_come_back() {
    empty_and_long_payloads_come_back_for(false);
    empty_and_long_payloads_come_back_for(true);
}

#[test]
fn twins_on_a_partition_boundary_get_their_own_ids() {
    BOUNDARY.set(true);
    let edges = graph(120, 200);
    for by_fp in [false, true] {
        for (chunks, budget) in [(1, 1 << 20), (5, 600)] {
            let mut folder = Folder::new();
            let mut oracle = Oracle::new(200, true);
            let (end, delivered) = run(
                &mut folder,
                by_fp,
                &edges,
                true,
                3,
                chunks,
                budget,
                false,
                &mut oracle,
            )
            .unwrap();
            let name = format!("by_fp={by_fp} chunks={chunks} budget={budget}");
            assert_eq!(end, EdgeEnd::Delivered(edges.len() as u64), "{name}");
            assert_eq!(delivered, expected(&edges), "{name}");
        }
    }
    BOUNDARY.set(false);
}

#[test]
fn a_hub_bucket_over_its_share_is_settled_in_chunks() {
    let mut edges = graph(300, 400);
    for source in 0..300u32 {
        edges.push((source, 9, 7, payload_of(source, 9)));
    }
    for exact in [false, true] {
        for by_fp in [false, true] {
            let mut folder = Folder::new();
            let mut oracle = Oracle::new(400, exact);
            let (end, delivered) = run(
                &mut folder,
                by_fp,
                &edges,
                exact,
                4,
                6,
                600,
                false,
                &mut oracle,
            )
            .unwrap();
            let name = format!("exact={exact} by_fp={by_fp}");
            assert_eq!(end, EdgeEnd::Delivered(edges.len() as u64), "{name}");
            assert_eq!(delivered, expected(&edges), "{name}");
            if by_fp {
                assert!(oracle.calls >= 6, "{name}: {} calls", oracle.calls);
            }
        }
    }
}
