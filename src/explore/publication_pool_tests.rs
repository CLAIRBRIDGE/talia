use super::*;
use crate::{backend, check, parser};

const MODEL: &str = r#"
state x: Int
state payload: List(Int)
init {
  choose n in 0..2 {
    x = n
    payload = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  }
}
action select(i: Int) { next { x' = i } }
action stay { next {} }
action broken {
  require x != 2 || 1 // (2 - x) > 0
  next { x' = 2 }
}
step { choose { select(1)
  select(2)
  stay } }
spec main { fair select(1)
  strong fair select(2) }
spec failing { fair broken }
"#;

fn candidates<'a>(
    explorer: &Explorer<'a>,
    frontier: &[(usize, EncodedState)],
    spec: &str,
    length: usize,
) -> Vec<(usize, successor::Successor<'a>)> {
    let seen = Visited::new(1, true);
    let mut candidates = Vec::new();
    for (id, encoded) in frontier {
        let before = encoded.decode_in(explorer);
        for mut transition in explorer.successors("", &before).unwrap() {
            if candidates.len() % 2 == 0 {
                transition.instances = Arc::from([]);
            }
            let successor =
                successor::prepare(explorer, "", spec, transition, false, &seen, None).unwrap();
            candidates.push((*id, successor));
        }
    }
    assert!(length <= candidates.len());
    candidates.truncate(length);
    if let Some((_, successor)) = candidates.get_mut(1) {
        successor.transition.assertion = Some(0);
    }
    candidates
}

fn storage(candidates: &[(usize, successor::Successor<'_>)]) -> Vec<[usize; 7]> {
    candidates
        .iter()
        .map(|(id, successor)| {
            [
                *id,
                successor.encoded.as_bytes().as_ptr() as usize,
                successor.key.as_bytes().as_ptr() as usize,
                successor.transition.successor.0.as_ptr() as usize,
                successor.transition.arguments.as_ptr() as usize,
                successor.transition.instances.as_ptr() as usize,
                Arc::as_ptr(&successor.claim) as usize,
            ]
        })
        .collect()
}

fn assert_prepared_equal(
    actual: &[parallel_publication::Prepared<'_>],
    expected: &[parallel_publication::Prepared<'_>],
) {
    assert_eq!(actual.len(), expected.len());
    for (index, (actual, expected)) in actual.iter().zip(expected).enumerate() {
        match (actual, expected) {
            (Some(Ok(actual)), Some(Ok(expected))) => {
                assert_eq!(actual.changed_variables, expected.changed_variables);
                assert_eq!(actual.fairness_instances, expected.fairness_instances);
            }
            (Some(Err(actual)), Some(Err(expected))) => {
                assert_eq!(actual.message, expected.message);
                assert_eq!(actual.source, expected.source);
            }
            (None, None) => {}
            _ => panic!("prepared variant differs at index {index}"),
        }
    }
}

#[test]
fn publication_pool_preparation_matches_whole_level() {
    let checked = check::check(parser::parse("publication-pool.tal", MODEL).unwrap()).unwrap();
    let model = backend::resolve::resolve(&checked).unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&model, &checked, &arena);
    let frontier: Arc<Vec<_>> = Arc::new(
        explorer
            .initial_states("")
            .unwrap()
            .iter()
            .enumerate()
            .map(|(index, state)| (7 + 4 * index, EncodedState::encode(state)))
            .collect(),
    );
    assert!(frontier.iter().all(|(_, state)| state.block_bytes() > 0));
    let frontier_states = frontier.iter().map(|(id, state)| (*id, state)).collect();
    for workers in [1, 2, 8] {
        let options = Options {
            workers,
            ..Options::default()
        };
        for spec in ["main", "failing"] {
            let (conditions, _) = liveness::fairness(&explorer, "", spec).unwrap();
            assert!(!conditions.is_empty());
            let started = Instant::now();
            with_pool(
                &explorer,
                "",
                &conditions,
                &options,
                None,
                started,
                None,
                None,
                true,
                |pool| {
                    assert_eq!(pool.workers.len(), workers);
                    for length in [0, 1, 3, 8, 9, 1, 0, 9] {
                        let mut candidates = candidates(&explorer, &frontier, spec, length);
                        let allocation = candidates.as_ptr();
                        let capacity = candidates.capacity();
                        let original_storage = storage(&candidates);
                        let expected = parallel_publication::prepare_borrowed(
                            &explorer,
                            "",
                            &candidates,
                            &frontier_states,
                            &conditions,
                            &options,
                            None,
                            None,
                            started,
                            None,
                        )
                        .unwrap();
                        let actual = pool.prepare(&mut candidates, &frontier).unwrap();
                        assert_eq!(candidates.len(), length);
                        assert_eq!(candidates.as_ptr(), allocation);
                        assert_eq!(candidates.capacity(), capacity);
                        assert_eq!(storage(&candidates), original_storage);
                        assert_eq!(Arc::strong_count(&frontier), 1);
                        assert_prepared_equal(&actual, &expected);
                        if length == 9 {
                            assert!(actual.iter().any(Option::is_none));
                            assert!(actual.iter().any(|edge| matches!(edge, Some(Ok(_)))));
                            if spec == "failing" {
                                assert!(actual.iter().any(|edge| matches!(edge, Some(Err(_)))));
                            } else {
                                assert!(actual.iter().flatten().all(Result::is_ok));
                                assert!(actual.iter().any(|edge| {
                                    matches!(edge, Some(Ok(edge)) if !edge.fairness_instances.is_empty())
                                }));
                            }
                        }
                    }
                },
            );
        }
    }
}
