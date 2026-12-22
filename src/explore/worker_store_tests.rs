use super::*;

fn entry(id: usize) -> FrontierEntry<'static> {
    let bytes = [id as u8; INLINE_STATE_BYTES];
    (id, EncodedState::Inline { len: 1, bytes }, None)
}

fn ids(next: &mut [LevelEntry<'static>]) -> Vec<usize> {
    next.iter_mut().map(|entry| entry.get().0).collect()
}

#[test]
fn next_level_orders_a_single_nonempty_part_by_assigned_id() {
    let parts = || vec![vec![entry(12), entry(10), entry(15)]];
    let mut ordered = next_level(parts(), 10, 6, true, false);
    assert_eq!(ids(&mut ordered), [10, 12, 15]);
    let mut unordered = next_level(parts(), 10, 6, false, false);
    assert_eq!(ids(&mut unordered), [12, 10, 15]);
}

#[test]
fn next_level_has_id_order_and_its_exact_length() {
    let parts = || {
        vec![
            vec![entry(10), entry(12), entry(15), entry(17)],
            vec![entry(11), entry(14)],
        ]
    };
    let mut next = next_level(parts(), 10, 8, true, false);
    assert_eq!(ids(&mut next), [10, 11, 12, 14, 15, 17]);
    assert_eq!(next.capacity(), next.len());
    let mut next = next_level(parts(), 10, 8, false, false);
    assert_eq!(ids(&mut next), [10, 12, 15, 17, 11, 14]);
    assert_eq!(next.capacity(), next.len());
}
