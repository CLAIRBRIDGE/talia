use super::*;

#[test]
fn coordinator_environment_capacity_refuses_a_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    parked_owner_refusal(None, |_| {
        let before = environment::parked_thread_bytes();
        let count = before / std::mem::size_of::<Option<Value<'_>>>() + 8192;
        drop(Environment::new(count));
        (0, count * std::mem::size_of::<Option<Value<'_>>>() - before)
    });
}

#[test]
fn coordinator_symmetry_scratch_refuses_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    let group = SymmetryGroup::from_sets(&[symmetry::SetSpec {
        owner: SymbolId(0),
        variants: 2,
        members: vec![0, 1],
    }]);
    parked_owner_refusal(None, |_| {
        let before = symmetry::parked_work_bytes();
        let key = group.canonical(&State(vec![Value::Int(1); before + 8192]));
        (0, key.as_bytes().len() - before)
    });
}

#[test]
fn prepared_symmetry_refuses_parked_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    let sets: Vec<_> = (0..6)
        .map(|owner| symmetry::SetSpec {
            owner: SymbolId(owner),
            variants: 2,
            members: vec![0, 1],
        })
        .collect();
    let mut group = SymmetryGroup::from_sets(&sets);
    group.permutations.reserve_exact(16_384);
    let worker_floor =
        group.permutations.capacity() * std::mem::size_of::<BTreeMap<(SymbolId, usize), usize>>();
    parked_owner_refusal(Some(&group), |shared| {
        let cloned = shared.graph.symmetry.as_ref().unwrap();
        assert!(group.permutations.capacity() > 2 * cloned.permutations.capacity());
        assert!(cloned.permutations.iter().all(|map| map.len() == 12));
        (0, worker_floor)
    });
}

#[test]
fn spilled_parent_column_path_refuses_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    parked_owner_refusal(None, |shared| {
        let graph = &mut shared.graph;
        let mut path = graph
            .spill
            .as_ref()
            .unwrap()
            .path
            .join("test-parent-ledger.col");
        path.reserve_exact(1 << 16);
        let path_capacity = path.capacity();
        let old = graph.parents.memory_bytes();
        graph.parents.move_to_disk(path, false).unwrap();
        (0, path_capacity.checked_sub(old).unwrap())
    });
}

#[test]
fn classifier_rows_refuse_parked_sweep_before_publication_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    let group = SymmetryGroup::from_sets(&[symmetry::SetSpec {
        owner: SymbolId(0),
        variants: 2,
        members: vec![0, 1],
    }]);
    with_parked_search(None, false, |search| {
        let state = State(vec![Value::Int(1); 4096]);
        let encoded = EncodedState::encode(&state);
        let canonical = group.canonical_from(&state, &encoded);
        let rows = encoded.as_bytes().len() + canonical.as_bytes().len();
        drop(canonical);
        let before = memory::parked_thread_bytes();
        assert_parked_owner_refusal(search, |explorer, _| {
            let mut environment = explorer.scenario_environment("main").unwrap();
            let classified = explorer
                .classify_successor(
                    "main",
                    "main",
                    &state,
                    &encoded,
                    false,
                    Some(&group),
                    &mut environment,
                )
                .unwrap();
            assert!(!classified.key(&encoded, false).shares_block(&encoded));
            assert_eq!(explorer.classifications.len(), 1);
            drop((environment, encoded, classified));
            assert_eq!(memory::parked_thread_bytes(), before);
            (0, rows)
        });
    });
}

const EVALUATOR_OWNER_SOURCE: &str = r#"
param a: Int
param b: Int
param c: Int
param d: Int
param e: Int
param f: Int
const seed = a
const saved = b
state x: Int
derived current = x + a
init { x = 0 }
step { next { x' = x + 1 } }
invariant bounded { x < 20 }
spec main { check bounded }
scenario first {
    a = 1
    b = 2
    c = 3
    d = 4
    e = 5
    f = 6
}
scenario second {
    a = 6
    b = 5
    c = 4
    d = 3
    e = 2
    f = 1
}
"#;

fn evaluator_symbol(explorer: &Explorer<'_>, name: &str) -> SymbolId {
    SymbolId(
        explorer
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == name)
            .unwrap(),
    )
}

#[test]
fn constant_memo_parameter_storage_refuses_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search_source(
        EVALUATOR_OWNER_SOURCE,
        "first",
        None,
        false,
        |search, _, _| {
            let explorer = search.explorer;
            let environment = explorer.scenario_environment("first").unwrap();
            let key = |name| {
                constants::Constants::key(
                    explorer.model,
                    evaluator_symbol(explorer, name),
                    &environment,
                )
                .unwrap()
            };
            explorer.constants.insert(key("seed"), Value::Int(1));
            let saved = key("saved");
            drop(environment);
            let parameters =
                explorer.model.parameters.len() * std::mem::size_of::<Option<Value<'_>>>();
            assert_parked_owner_refusal(search, |explorer, _| {
                explorer.constants.insert(saved, Value::Int(2));
                (0, parameters)
            });
        },
    );
}

#[test]
fn lazy_derived_indexes_refuse_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search_source(
        EVALUATOR_OWNER_SOURCE,
        "first",
        None,
        false,
        |search, _, _| {
            let symbols = search.explorer.model.symbols.len();
            let parameters = search.explorer.model.parameters.len() * std::mem::size_of::<usize>();
            assert_parked_owner_refusal(search, |explorer, _| {
                let environment = explorer.scenario_environment("first").unwrap();
                let symbol = evaluator_symbol(explorer, "current");
                drop(
                    explorer
                        .constants
                        .derived
                        .key(explorer.model, symbol, &environment),
                );
                (0, symbols * std::mem::size_of::<bool>() + parameters)
            });
        },
    );
}

#[test]
fn cached_scenario_rows_refuse_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search_source(
        EVALUATOR_OWNER_SOURCE,
        "first",
        None,
        false,
        |search, _, _| {
            let bytes = search.explorer.model.parameters.len()
                * std::mem::size_of::<(SymbolId, Value<'_>)>();
            assert_parked_owner_refusal(search, |explorer, _| {
                let environment = explorer.scenario_environment("second").unwrap();
                assert_eq!(
                    environment[evaluator_symbol(explorer, "a").0],
                    Some(Value::Int(6))
                );
                (0, bytes)
            });
        },
    );
}

#[test]
fn worker_integer_range_span_refuses_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, false, |search| {
        let label = "range".repeat(2048);
        let mut source = search.explorer.model.symbols[0].origin.generated(label);
        source.file = "file".repeat(4096);
        assert!(search.explorer.integer_range.warning().is_none());
        let bytes = source.file.len() + source.node.as_ref().unwrap().len();
        assert_parked_owner_refusal(search, |explorer, _| {
            let value = std::thread::scope(|scope| {
                scope
                    .spawn(|| explorer.integer(1i64 << 40, &source))
                    .join()
                    .unwrap()
            });
            assert_eq!(value, Value::Int(1i64 << 40));
            drop(source);
            assert!(explorer.integer_range.warning().is_some());
            assert!(explorer.integer_range.parked_bytes() >= bytes);
            (0, bytes)
        });
    });
}

#[test]
fn retained_arena_root_buckets_refuse_parked_sweep_in_both_modes() {
    let _slabs = row_slab::test_pin::pin(0);
    with_parked_search(None, false, |search| {
        let count = 256;
        let arena = search.explorer.arena;
        let values: Vec<_> = (0..count)
            .map(|id| Value::String(arena.string(&format!("prior graph root {id}"))))
            .collect();
        assert_parked_owner_refusal(search, |explorer, _| {
            explorer.retained_value_roots.lock().unwrap().extend(values);
            (0, count * std::mem::size_of::<Value<'_>>())
        });
    });
}

#[cfg(all(feature = "native", unix, not(target_arch = "wasm32")))]
#[test]
fn coordinator_slab_memo_heap_rows_refuse_parked_sweep_in_both_modes() {
    if std::env::var_os("NEXTEST").is_none() {
        return;
    }
    let _slabs = row_slab::Search::start(true);
    with_parked_search(None, false, |search| {
        let bytes = 16 << 10;
        assert_parked_owner_refusal(search, |_, _| {
            let before = row_slab::mapped_slab_bytes();
            let row = EncodedState::from_bytes(vec![7; bytes]).settled();
            assert!(row.slab_identity().is_some());
            drop(row);
            (row_slab::mapped_slab_bytes() - before, bytes)
        });
        row_slab::release_thread_slab();
    });
}

#[cfg(all(feature = "native", unix, not(target_arch = "wasm32")))]
#[test]
fn pooled_slab_memo_heap_rows_refuse_parked_sweep_in_both_modes() {
    if std::env::var_os("NEXTEST").is_none() {
        return;
    }
    let _slabs = row_slab::Search::start(true);
    with_parked_search(None, false, |search| {
        let workers = 2;
        let bytes = 16 << 10;
        let settle = AtomicBool::new(false);
        let expand = |_: &LevelWork<'_>| {
            if settle.load(Ordering::Relaxed) {
                let row = EncodedState::from_bytes(vec![7; bytes]).settled();
                assert!(row.slab_identity().is_some());
            }
        };
        pool::expand_with_pool(workers, search.seen, &expand, |run| {
            let work = run(LevelWork::new(Vec::new()), workers);
            assert_parked_owner_refusal(search, |_, _| {
                let before = row_slab::mapped_slab_bytes();
                settle.store(true, Ordering::Relaxed);
                drop(run(work, workers));
                (row_slab::mapped_slab_bytes() - before, workers * bytes)
            });
        });
    });
}
