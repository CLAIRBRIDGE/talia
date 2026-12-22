use super::*;

fn streamed_digest(bytes: &[u8], width: usize) -> [u8; 16] {
    let mut hash = Polyval::new(&FIELD_KEY.into());
    let mut block = [0; 16];
    let mut filled = 0;
    for fragment in bytes.chunks(width) {
        for &byte in fragment {
            block[filled] = byte;
            filled += 1;
            if filled == 16 {
                hash.update(&[block.into()]);
                block = [0; 16];
                filled = 0;
            }
        }
    }
    if filled != 0 {
        hash.update(&[block.into()]);
    }
    hash.update(&[(bytes.len() as u128).to_le_bytes().into()]);
    hash.finalize().into()
}

#[test]
fn field_padding_and_length_ignore_arbitrary_fragment_boundaries() {
    let bytes: Vec<_> = (0..240).map(|n| (n * 29) as u8).collect();
    for length in 0..=bytes.len() {
        for offset in 0..16.min(length + 1) {
            let input = &bytes[offset..length];
            for width in 1..=33 {
                assert_eq!(digest(input), streamed_digest(input, width));
            }
        }
    }
    assert_ne!(digest(&[42]), digest(&[42, 0]));
}

#[test]
fn memo_and_byte_parser_agree_for_tags_and_shared_slice_constructors() {
    let arena = ValueArena::default();
    let items = arena.values(vec![Value::Int(-200), Value::Int(2)]);
    let a = Value::List(items);
    let b = Value::Tuple(items);
    let c = Value::Set(ValueSet::new(&arena, items.iter().copied()));
    let d = Value::Record(SymbolId(128), items);
    let e = Value::Record(SymbolId(129), items);
    let f = Value::Message(SymbolId(128), arena.string("some"), items);
    let g = Value::Message(SymbolId(128), arena.string("other"), items);
    let h = Value::Map(ValueMap::new(
        &arena,
        [(Value::Int(0), a), (Value::Int(1), b)],
    ));
    let i = Value::Map(ValueMap::new(
        &arena,
        [(Value::Int(0), c), (Value::Int(1), d)],
    ));
    let fields = [a, b, c, d, e, f, g, h, i];
    let mut memo = Memo::new(&arena);
    let mut bytes = Vec::new();
    for fields in [
        fields.as_slice(),
        &[],
        &[Value::Bool(false), Value::Enum(SymbolId(1), 7)],
    ] {
        for tagged in [false, true] {
            let state = State(fields.to_vec());
            let canonical = EncodedState::encode(&state);
            for _ in 0..2 {
                let (encoded, parts) = memo.encode(&state, tagged, &arena, &mut bytes, |_, _| {});
                assert_eq!(canonical.as_bytes(), encoded.as_bytes());
                assert_eq!(
                    parts.finish(0),
                    from_bytes(encoded.as_bytes(), false, |_, _| {})
                );
                for tag in [0, 1] {
                    assert_eq!(
                        parts.finish(tag),
                        from_bytes(encoded.tagged(tag).as_bytes(), true, |_, _| {})
                    );
                }
                assert_ne!(parts.finish(0), parts.finish(1));
            }
        }
    }
    assert!(memo.hits > 0);
    let mut encodings = HashSet::default();
    let mut fingerprints = HashSet::default();
    for field in fields {
        let state = EncodedState::encode(&State(vec![field]));
        assert!(fingerprints.insert(from_bytes(state.as_bytes(), false, |_, _| {})));
        assert!(encodings.insert(state));
    }
}

#[test]
fn memo_drops_entries_after_arena_and_epoch_changes() {
    let arena = ValueArena::default();
    let other = ValueArena::default();
    let state = State(vec![Value::List(arena.values(vec![Value::Int(7)]))]);
    let mut memo = Memo::new(&arena);
    let mut bytes = Vec::new();
    for _ in 0..2 {
        memo.encode(&state, false, &arena, &mut bytes, |_, _| {});
    }
    assert_eq!(memo.hits, 1);
    arena.next_epoch();
    memo.encode(&state, false, &arena, &mut bytes, |_, _| {});
    assert_eq!(memo.hits, 1);
    let (canonical, foreign) = memo.encode(&state, false, &other, &mut bytes, |_, _| {});
    assert_eq!(memo.hits, 1);
    assert_eq!(
        foreign.finish(0),
        from_bytes(canonical.as_bytes(), false, |_, _| {})
    );
    assert!(memo.entries.iter().all(Option::is_none));
}

#[test]
fn bound_counts_all_examined_keys_and_maxima_from_different_rows() {
    let longest = LongestKey::for_parts(true, 2);
    let counts = longest.parts().unwrap();
    counts.note_field(0, 129);
    counts.note_field(1, 16);
    counts.note_examined(9);
    counts.note_field(0, 17);
    counts.note_field(1, 256);
    counts.note_examined(13);
    counts.note_classification(12);
    assert_eq!(counts.report(), (22, 12, 30));
}

#[test]
fn deferred_row_keeps_cached_field_when_a_later_field_hits_its_slot() {
    use std::hash::BuildHasher;

    let arena = ValueArena::default();
    let a = Value::List(arena.values((0..80).map(Value::Int).collect()));
    let mut memo = Memo::new(&arena);
    let slot = |value: Value<'_>| memo.hasher.hash_one(value.cache_identity()) as usize % SLOTS;
    let b = (0..5000)
        .map(|n| Value::List(arena.values(vec![Value::Int(n)])))
        .find(|value| slot(*value) == slot(a))
        .expect("some distinct values contend for the same cache slot");
    let state = State(vec![a, b, Value::Bool(true), a]);
    let mut scratch = Vec::new();
    memo.encode(&State(vec![a]), false, &arena, &mut scratch, |_, _| {});
    let expected = EncodedState::encode(&state);
    let before = memo.materialized;
    let (parts, len) = memo.defer(&state, &arena, &mut scratch, |_, _| {});
    assert_eq!(memo.materialized, before);
    assert!(scratch.len() < len);
    assert_eq!(len, expected.as_bytes().len());
    assert_eq!(memo.materialize(&scratch).as_bytes(), expected.as_bytes());
    assert_eq!(memo.materialized, before + 1);
    assert_eq!(
        parts.finish(1),
        from_bytes(expected.tagged(1).as_bytes(), true, |_, _| {})
    );
}

#[test]
fn classification_counts_hits_as_well_as_misses() {
    let arena = ValueArena::default();
    let mut memo = Memo::new(&arena);
    let fp = Fingerprint(2, 3);
    let failed = vec![String::from("constraint")];
    assert_eq!(memo.classify(fp, || Ok(failed.clone())).unwrap(), failed);
    assert_eq!(
        memo.classify(fp, || panic!("a cache hit does not evaluate the clause"))
            .unwrap(),
        failed
    );
    assert_eq!(memo.classification_examined(), 2);
    assert_eq!(memo.constraint_hits, 1);
}

fn encoded_len(value: &Value<'_>) -> usize {
    let mut bytes = Vec::new();
    encode_value(value, &mut bytes);
    bytes.len()
}

fn list_of<'a>(arena: &'a ValueArena, from: i64, count: i64) -> Value<'a> {
    Value::List(arena.values((from..from + count).map(|n| Value::Int(n % 64)).collect()))
}

#[test]
fn the_byte_budget_holds_a_large_field_and_never_more_than_the_budget() {
    let arena = ValueArena::default();
    let mut memo = Memo::new(&arena);
    memo.max_field = usize::MAX;
    memo.budget = 4096;
    let mut bytes = Vec::new();
    let fields: Vec<_> = (0..6).map(|n| list_of(&arena, 7 * n, 400)).collect();
    assert!(encoded_len(&fields[0]) > 600, "{}", encoded_len(&fields[0]));
    for field in &fields {
        memo.encode(&State(vec![*field]), false, &arena, &mut bytes, |_, _| {});
        assert!(
            memo.held_bytes <= memo.budget,
            "{} bytes held",
            memo.held_bytes
        );
        let held: usize = memo.entries.iter().flatten().map(|f| f.bytes.len()).sum();
        assert_eq!(held, memo.held_bytes);
    }
    assert!(
        memo.entries.iter().flatten().count() < fields.len(),
        "the hand evicted"
    );
    let large = list_of(&arena, 50_000, 1500);
    assert!(encoded_len(&large) > 2048 && encoded_len(&large) <= 4096);
    let (hits, oversized) = (memo.hits, memo.oversized);
    for _ in 0..2 {
        memo.encode(&State(vec![large]), false, &arena, &mut bytes, |_, _| {});
    }
    assert_eq!(memo.hits, hits + 1);
    assert_eq!(memo.oversized, oversized);
    assert!(memo.held_bytes <= memo.budget);
    let huge = list_of(&arena, 90_000, 3000);
    assert!(encoded_len(&huge) > memo.budget);
    let (hits, oversized) = (memo.hits, memo.oversized);
    for _ in 0..2 {
        memo.encode(&State(vec![huge]), false, &arena, &mut bytes, |_, _| {});
    }
    assert_eq!(memo.hits, hits);
    assert_eq!(memo.oversized, oversized + 2);
}

#[test]
fn the_old_cap_does_not_hold_a_field_above_2048_bytes() {
    let arena = ValueArena::default();
    let mut memo = Memo::new(&arena);
    memo.max_field = NARROW_FIELD_BYTES;
    memo.budget = SLOTS * NARROW_FIELD_BYTES;
    let mut bytes = Vec::new();
    let large = list_of(&arena, 50_000, 1500);
    assert!(encoded_len(&large) > 2048);
    for _ in 0..2 {
        memo.encode(&State(vec![large]), false, &arena, &mut bytes, |_, _| {});
    }
    assert_eq!((memo.hits, memo.oversized), (0, 2));
    let small = list_of(&arena, 0, 100);
    for _ in 0..2 {
        memo.encode(&State(vec![small]), false, &arena, &mut bytes, |_, _| {});
    }
    assert_eq!(memo.hits, 1);
    assert!(Memo::max_heap_bytes() > 0);
}
