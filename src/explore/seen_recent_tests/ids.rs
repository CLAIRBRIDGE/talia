use super::fixture::with_unmoved_search_transport;
use super::runs::{KIND_FP_ID, KIND_FP_KEY_ID};
use super::*;

const MODEL: &str = include_str!("../../../tests/fixtures/seen_disk/multi_init.tal");

fn state(n: i64) -> EncodedState {
    EncodedState::encode(&State(vec![Value::Int(n), Value::Int(n)]))
}

fn initial_pairs<'m>(
    search: &Search<'_, 'm>,
    shared: &Shared<'m>,
) -> Vec<(u128, Option<Vec<u8>>, u32)> {
    if search.seen.is_exact() {
        let table = if search.uses_keys {
            &shared.graph.keys
        } else {
            &shared.graph.states
        };
        (0..shared.graph.states.len())
            .map(|id| {
                let key = table.get(id).unwrap();
                let fp = fp_word(search.seen.key_fingerprint(&key));
                (fp, Some(key.as_bytes().to_vec()), id as u32)
            })
            .collect()
    } else {
        search
            .initial_ids_from_rows(shared)
            .unwrap()
            .into_iter()
            .map(|(fp, id)| (fp_word(fp), None, id))
            .collect()
    }
}

fn enter_with_ids<'m>(
    search: &Search<'_, 'm>,
    shared: &mut Shared<'m>,
) -> Vec<(u128, Option<Vec<u8>>, u32)> {
    let pairs = initial_pairs(search, shared);
    if search.seen.is_exact() {
        search
            .enter_candidate_mode(shared, "test", EntryIds::Rows)
            .unwrap();
    } else {
        let list: Vec<(Fingerprint, StateId)> = pairs
            .iter()
            .map(|(fp, _, id)| (Fingerprint((*fp >> 64) as u64, *fp as u64), *id))
            .collect();
        search
            .enter_candidate_mode(shared, "test", EntryIds::Fingerprints(list.to_vec()))
            .unwrap();
    }
    pairs
}

fn ask(
    search: &Search<'_, '_>,
    mut pairs: Vec<(u128, Option<Vec<u8>>, u32)>,
) -> Vec<Option<StateId>> {
    pairs.sort_by(|left, right| (left.0, &left.1).cmp(&(right.0, &right.1)));
    let queries: Vec<IdQuery<'_>> = pairs
        .iter()
        .map(|(fp, key, _)| IdQuery {
            fp: *fp,
            key: key.as_deref(),
        })
        .collect();
    let mut out = Vec::new();
    search.id_lookup().lookup(&queries, &mut out).unwrap();
    out
}

#[test]
fn ids_come_from_r_and_from_runs() {
    let _slabs = row_slab::test_pin::pin(0);
    with_unmoved_search_transport(
        MODEL,
        "main",
        None,
        false,
        true,
        &[true, false],
        |search, _, _| {
            let exact = search.seen.is_exact();
            let mut shared = search.shared.lock().unwrap();
            let pairs = enter_with_ids(search, &mut shared);
            assert_eq!(pairs.len(), 6);
            {
                let files = search.seen_disk.files.lock().unwrap();
                assert!(files.ids);
                let runs: Vec<_> = files.runs.iter().flatten().collect();
                assert!(!runs.is_empty());
                let kind = if exact { KIND_FP_KEY_ID } else { KIND_FP_ID };
                assert!(runs.iter().all(|run| run.kind == kind));
            }
            let expected: Vec<Option<StateId>> = {
                let mut sorted = pairs.clone();
                sorted.sort_by(|left, right| (left.0, &left.1).cmp(&(right.0, &right.1)));
                sorted.iter().map(|pair| Some(pair.2)).collect()
            };
            assert_eq!(ask(search, pairs.clone()), expected);
            let key = state(70);
            let fp = search.seen.key_fingerprint(&key);
            search.recent_insert_id(fp, &key, 41);
            let new = vec![(fp_word(fp), exact.then(|| key.as_bytes().to_vec()), 41)];
            assert_eq!(ask(search, new.clone()), vec![Some(41)]);
            assert_eq!(
                search.seen.recent_pinned_id(fp, exact.then_some(&key)),
                Some(41)
            );
            search.sweep(&mut shared).unwrap();
            assert_eq!(
                search.seen.recent_pinned_id(fp, exact.then_some(&key)),
                None
            );
            assert_eq!(ask(search, new), vec![Some(41)]);
            assert_eq!(ask(search, pairs.clone()), expected);
            let other = state(71);
            let other_fp = search.seen.key_fingerprint(&other);
            let nothing = vec![(
                fp_word(other_fp),
                exact.then(|| other.as_bytes().to_vec()),
                0,
            )];
            assert_eq!(ask(search, nothing), vec![None]);
            let files = search.seen_disk.files.lock().unwrap();
            let kind = if exact { KIND_FP_KEY_ID } else { KIND_FP_ID };
            assert!(files.runs.iter().flatten().all(|run| run.kind == kind));
        },
    );
}

#[test]
fn a_lookup_without_ids_is_an_error() {
    let _slabs = row_slab::test_pin::pin(0);
    with_unmoved_search_transport(
        MODEL,
        "main",
        None,
        false,
        true,
        &[true, false],
        |search, _, _| {
            let query = |search: &Search<'_, '_>| {
                let queries = [IdQuery {
                    fp: 1,
                    key: search.seen.is_exact().then_some(&[1u8][..]),
                }];
                search.id_lookup().lookup(&queries, &mut Vec::new())
            };
            let before = query(search).unwrap_err().to_string();
            assert!(before.contains("keeps none"), "{before}");
            let mut shared = search.shared.lock().unwrap();
            search
                .enter_candidate_mode(&mut shared, "test", EntryIds::No)
                .unwrap();
            drop(shared);
            let after = query(search).unwrap_err().to_string();
            assert!(after.contains("keeps none"), "{after}");
            if search.seen.is_exact() {
                assert!(
                    search
                        .id_lookup()
                        .lookup(&[IdQuery { fp: 1, key: None }], &mut Vec::new())
                        .is_err()
                );
            }
        },
    );
}

#[test]
fn the_entry_with_ids_refuses_a_wrong_request() {
    let _slabs = row_slab::test_pin::pin(0);
    with_unmoved_search_transport(
        MODEL,
        "main",
        None,
        false,
        true,
        &[true, false],
        |search, _, _| {
            let exact = search.seen.is_exact();
            let mut shared = search.shared.lock().unwrap();
            let states = shared.graph.states.len();
            let refused = |result: Result<(), SeenError>, text: &str| {
                let error = result.unwrap_err().to_string();
                assert!(error.contains(text), "{error}");
            };
            if exact {
                let list = [(Fingerprint(1, 1), 0)];
                refused(
                    search.enter_candidate_mode(
                        &mut shared,
                        "test",
                        EntryIds::Fingerprints(list.to_vec()),
                    ),
                    "other mode",
                );
            } else {
                refused(
                    search.enter_candidate_mode(&mut shared, "test", EntryIds::Rows),
                    "other mode",
                );
                refused(
                    search.enter_candidate_mode(
                        &mut shared,
                        "test",
                        EntryIds::Fingerprints(Vec::new()),
                    ),
                    "no initial IDs",
                );
                let short = [(Fingerprint(1, 1), 0)];
                refused(
                    search.enter_candidate_mode(
                        &mut shared,
                        "test",
                        EntryIds::Fingerprints(short.to_vec()),
                    ),
                    "1 initial IDs for 6 stored",
                );
                let mut list = search.initial_ids_from_rows(&shared).unwrap();
                list[2].0 = Fingerprint(0xdead, 0xbeef);
                refused(
                    search.enter_candidate_mode(
                        &mut shared,
                        "test",
                        EntryIds::Fingerprints(list.to_vec()),
                    ),
                    "no initial state has it",
                );
            }
            assert_eq!(shared.graph.states.len(), states);
        },
    );
}

#[test]
fn the_list_of_the_entry_is_checked() {
    let _slabs = row_slab::test_pin::pin(0);
    let fp = |n: u64| Fingerprint(n, n + 1);
    let good: Vec<_> = (0..4).map(|n| (fp(n as u64), n)).collect();
    let table = entry_list(good.clone(), 4).unwrap();
    assert_eq!(table.len(), 4);
    assert_eq!(entry_id(&table, fp_word(fp(2))), Some(2));
    assert!(entry_list(Vec::new(), 0).unwrap().is_empty());
    assert!(
        entry_list(Vec::new(), 3)
            .unwrap_err()
            .contains("no initial IDs")
    );
    assert!(
        entry_list(good.clone(), 3)
            .unwrap_err()
            .contains("4 initial IDs for 3")
    );
    assert!(
        entry_list(good[..2].to_vec(), 3)
            .unwrap_err()
            .contains("2 initial IDs for 3")
    );
    let mut order = good.clone();
    order.swap(1, 2);
    assert!(
        entry_list(order, 4)
            .unwrap_err()
            .contains("entry 1 has ID 2")
    );
    let mut gap = good.clone();
    gap[3].1 = 9;
    assert!(entry_list(gap, 4).unwrap_err().contains("entry 3 has ID 9"));
    let mut twice = good.clone();
    twice[3].0 = twice[0].0;
    assert!(entry_list(twice, 4).unwrap_err().contains("twice"));
}

#[test]
fn the_sorted_entry_table_finds_first_last_and_missing() {
    let fp = |n: u64| Fingerprint((n + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15), n + 1);
    let list: Vec<_> = (0..1000).map(|n| (fp(n as u64), n)).collect();
    let table = entry_list(list.clone(), 1000).unwrap();
    assert!(
        table
            .windows(2)
            .all(|pair| fp_word(pair[0].0) < fp_word(pair[1].0))
    );
    let (first, last) = (table[0], table[999]);
    assert_eq!(entry_id(&table, fp_word(first.0)), Some(first.1));
    assert_eq!(entry_id(&table, fp_word(last.0)), Some(last.1));
    for (fingerprint, id) in &list {
        assert_eq!(entry_id(&table, fp_word(*fingerprint)), Some(*id));
    }
    assert_eq!(entry_id(&table, 0), None);
    assert_eq!(entry_id(&table, u128::MAX), None);
    assert_eq!(entry_id(&table, fp_word(first.0) + 1), None);
    let mut twice = list;
    twice[999].0 = twice[3].0;
    let error = entry_list(twice, 1000).unwrap_err();
    assert!(
        error.contains(&format!("{:032x} twice", fp_word(fp(3)))),
        "{error}"
    );
}
