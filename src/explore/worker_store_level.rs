use super::*;

pub(super) fn next_level<'a>(
    parts: Vec<Vec<FrontierEntry<'a>>>,
    start: usize,
    count: usize,
    by_id: bool,
    renumbered: bool,
) -> Vec<LevelEntry<'a>> {
    if !by_id || (parts.len() < 2 && !renumbered) {
        let mut next = Vec::with_capacity(parts.iter().map(Vec::len).sum());
        for mut part in parts {
            if by_id {
                part.sort_unstable_by_key(|entry| entry.0);
            }
            next.extend(part.into_iter().map(LevelEntry::new));
        }
        return next;
    }
    let mut next: Vec<LevelEntry<'a>> = std::iter::repeat_with(LevelEntry::empty)
        .take(count)
        .collect();
    for entry in parts.into_iter().flatten() {
        next[entry.0 - start].put(entry);
    }
    next.retain_mut(LevelEntry::is_some);
    next.shrink_to_fit();
    next
}
