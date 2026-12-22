use super::*;

fn hash(value: &Value<'_>) -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut h);
    h.finish()
}

#[test]
fn values_are_copy_without_destructors_and_arrays_are_interned() {
    fn is_copy<T: Copy>() {}
    is_copy::<Value<'_>>();
    assert!(!std::mem::needs_drop::<Value<'_>>());
    assert!(std::mem::size_of::<Value<'_>>() <= 32);
    assert!(!std::mem::needs_drop::<FunctionValue<'_>>());
    let arena = ValueArena::default();
    let a = arena.values(vec![Value::Int(3), Value::Bool(true)]);
    let b = arena.values(vec![Value::Int(3), Value::Bool(true)]);
    assert!(std::ptr::eq(a.as_ptr(), b.as_ptr()));
}

#[test]
fn inline_slices_keep_sizes_alignment_and_identity() {
    use super::value_arena::layout_sizes;
    assert_eq!(layout_sizes(), (32, 16, 16));
    let arena = ValueArena::default();
    let empty = arena.symbols(&[]);
    assert_eq!(
        empty.as_ptr() as usize % std::mem::align_of::<SymbolId>(),
        0
    );
    assert!(empty.is_empty());
    assert_eq!(empty.identity(), arena.symbols(&[]).identity());
    let text = arena.string("abc");
    assert_eq!(text.as_str(), "abc");
    assert_eq!(arena.string("").as_str(), "");
    let values = arena.values_from_slice(&[Value::String(text), Value::Int(1)]);
    assert_eq!(
        values.as_ptr() as usize % std::mem::align_of::<Value<'_>>(),
        0
    );
    assert_eq!(values.identity(), arena.values(values.to_vec()).identity());
}

#[test]
fn temporary_subsets_reuse_storage_instead_of_growing_per_evaluation() {
    let arena = ValueArena::default();
    let keys = ValueSet::new(&arena, (0..4).map(Value::Int));
    let first = ValueSet::new(&arena, [Value::Int(0)]);
    let reduced = keys.difference(&first);
    let bytes = arena.allocated_bytes();
    for _ in 0..10_000 {
        assert!(keys.difference(&first).shares_storage(&reduced));
    }
    assert_eq!(arena.allocated_bytes(), bytes);
}

#[test]
fn canonical_comparison_hash_and_encoding_ignore_arena_identity() {
    let left = ValueArena::default();
    let right = ValueArena::default();
    fn make(arena: &ValueArena) -> Value<'_> {
        Value::Map(ValueMap::new(
            arena,
            [
                (
                    Value::Int(2),
                    Value::Set(ValueSet::new(arena, [Value::Int(5), Value::Int(3)])),
                ),
                (
                    Value::Int(1),
                    Value::Tuple(arena.values(vec![Value::Bool(true)])),
                ),
            ],
        ))
    }
    let a = make(&left);
    let b = make(&right);
    assert_eq!(a, b);
    assert_eq!(a.cmp(&b), CmpOrdering::Equal);
    assert_eq!(hash(&a), hash(&b));
    let stored = State(vec![a]).store();
    assert_eq!(
        stored.0.as_bytes(),
        &[1, 6, 2, 0, 2, 10, 1, 2, 0, 4, 5, 2, 0, 6, 0, 10]
    );
    assert_eq!(stored, State(vec![b]).store());
    assert_eq!(stored.load(&right), State(vec![b]));
}

#[test]
fn foreign_nested_values_are_copied_into_destination_storage() {
    let destination = ValueArena::default();
    {
        let source = ValueArena::default();
        let string = Value::String(source.string("hello"));
        let nested = Value::Tuple(source.values(vec![string]));
        let copied = destination.values(vec![nested]);
        assert_eq!(copied[0], nested);
    }
    let nested = Value::Tuple(destination.values(vec![Value::String(destination.string("hello"))]));
    let bytes = destination.allocated_bytes();
    let copied = destination.values(vec![nested]);
    assert_eq!(copied[0], nested);
    assert_eq!(destination.allocated_bytes(), bytes);
}

#[test]
fn moving_owner_preserves_interned_storage_and_its_owner_pointer() {
    let arena = ValueArena::default();
    arena.values(vec![Value::Int(8)]);
    let moved = arena;
    let values = moved.values(vec![Value::Int(8)]);
    let mut set = ValueSet::new(&moved, values.iter().copied());
    set.insert(Value::Int(9));
    assert_eq!(
        set.iter().copied().collect::<Vec<_>>(),
        [Value::Int(8), Value::Int(9)]
    );
}

#[test]
fn concurrent_allocations_share_one_canonical_array() {
    let arena = ValueArena::default();
    thread::scope(|scope| {
        let workers: Vec<_> = (0..12)
            .map(|_| {
                scope.spawn(|| {
                    let mut last = arena.values(vec![Value::Int(1), Value::Int(2)]);
                    for _ in 0..1_000 {
                        last = arena.values(vec![Value::Int(1), Value::Int(2)]);
                    }
                    last
                })
            })
            .collect();
        let results: Vec<_> = workers
            .into_iter()
            .map(|worker| worker.join().unwrap())
            .collect();
        assert!(
            results
                .iter()
                .all(|value| std::ptr::eq(value.as_ptr(), results[0].as_ptr()))
        );
    });
}

#[test]
fn collection_reclaims_unique_temporaries_and_preserves_recursive_roots() {
    let arena = ValueArena::default();
    let keep = Value::Tuple(arena.values(vec![
        Value::String(arena.string("root")),
        Value::Map(ValueMap::new(
            &arena,
            [(
                Value::Int(1),
                Value::Set(ValueSet::new(&arena, [Value::Int(3)])),
            )],
        )),
    ]));
    let bytes = arena.allocated_bytes();
    for epoch_index in 0..1_000 {
        arena.values(vec![Value::Int(epoch_index), Value::Int(9)]);
        let epoch = arena.next_epoch();
        keep.mark(epoch);
        // SAFETY: keep is the only surviving compound root; no workers run.
        unsafe {
            arena.sweep(epoch);
        }
        assert_eq!(arena.allocated_bytes(), bytes);
    }
    let Value::Tuple(values) = keep else {
        unreachable!()
    };
    assert_eq!(values[0], Value::String(arena.string("root")));
    let Value::Map(map) = values[1] else {
        unreachable!()
    };
    let Value::Set(set) = map[&Value::Int(1)] else {
        unreachable!()
    };
    assert!(set.contains(&Value::Int(3)));
}

#[test]
fn front_table_never_returns_an_entry_of_another_arena() {
    let first = ValueArena::default();
    let second = ValueArena::default();
    let values = [Value::Int(1), Value::Int(2)];
    let in_first = first.values_from_slice(&values);
    let in_second = second.values_from_slice(&values);
    assert!(!std::ptr::eq(in_first.as_ptr(), in_second.as_ptr()));
    let again = first.values_from_slice(&values);
    assert!(std::ptr::eq(in_first.as_ptr(), again.as_ptr()));
}

#[test]
fn front_table_forgets_entries_when_a_collection_starts() {
    let arena = ValueArena::default();
    let values = [Value::Int(7), Value::Int(8)];
    assert_eq!(&*arena.values_from_slice(&values), &values);
    let bytes = arena.allocated_bytes();
    let epoch = arena.next_epoch();
    // SAFETY: this test holds no handle into the arena and no other thread runs.
    unsafe { arena.sweep(epoch) };
    assert!(arena.allocated_bytes() < bytes);
    assert_eq!(&*arena.values_from_slice(&values), &values);
    assert_eq!(arena.allocated_bytes(), bytes);
}

#[test]
fn front_table_switch_keeps_interning() {
    let mut arena = ValueArena::default();
    arena.set_intern_front_enabled(false);
    let values = [Value::Int(3), Value::Int(4)];
    let first = arena.values_from_slice(&values);
    let second = arena.values_from_slice(&values);
    assert!(std::ptr::eq(first.as_ptr(), second.as_ptr()));
}
