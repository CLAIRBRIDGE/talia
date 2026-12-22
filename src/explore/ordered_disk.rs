use super::*;

fn empty() -> EncodedState {
    EncodedState::Inline {
        len: 0,
        bytes: [0; INLINE_STATE_BYTES],
    }
}

fn is_empty(state: &EncodedState) -> bool {
    matches!(state, EncodedState::Inline { len: 0, .. })
}

pub(super) fn active(eligible: bool, states: &StateTable) -> bool {
    eligible && states.exact_on_disk()
}

pub(super) fn drop_resident(
    frontier: &mut Arc<Vec<(usize, EncodedState)>>,
    from: usize,
    next: &mut [(usize, EncodedState)],
    retained: &mut memory::FrontierBytes,
) {
    let level = Arc::get_mut(frontier).expect("ordered workers retained the level");
    let release = |entries: &mut [(usize, EncodedState)]| {
        let mut freed = 0;
        for (_, state) in entries.iter_mut().filter(|(_, state)| !is_empty(state)) {
            freed += state.block_bytes();
            *state = empty();
        }
        freed
    };
    let from_index = from.min(level.len());
    let current = release(&mut level[from_index..]);
    let later = release(next);
    retained.total = retained.total.saturating_sub(current + later);
    if let Some(split) = &mut retained.ordered {
        split.current_encoding_bytes = split.current_encoding_bytes.saturating_sub(current);
        split.next_encoding_bytes = split.next_encoding_bytes.saturating_sub(later);
    }
    crate::observe::engine_event("ordered_frontier_disk_drop", || {
        serde_json::json!({
            "from": from,
            "current_bytes": current,
            "next": next.len(),
            "next_bytes": later,
        })
    });
}

pub(super) fn load(
    frontier: &mut Arc<Vec<(usize, EncodedState)>>,
    range: std::ops::Range<usize>,
    states: &StateTable,
    retained: &mut memory::FrontierBytes,
) -> Result<usize, String> {
    let level = Arc::get_mut(frontier).expect("ordered workers retained the level");
    let entries = &mut level[range.clone()];
    let (mut runs, mut rows, mut bytes) = (0, 0, 0);
    let mut at = 0;
    while at < entries.len() {
        if !is_empty(&entries[at].1) {
            at += 1;
            continue;
        }
        let mut end = at + 1;
        while end < entries.len()
            && is_empty(&entries[end].1)
            && entries[end].0 == entries[end - 1].0 + 1
        {
            end += 1;
        }
        let read = states
            .read_run(entries[at].0, end - at)
            .inspect_err(|error| {
                crate::observe::engine_event(
                    "ordered_frontier_disk_failed",
                    || serde_json::json!({ "start": range.start, "error": error }),
                );
            })?;
        for (entry, state) in entries[at..end].iter_mut().zip(read) {
            bytes += state.block_bytes();
            entry.1 = state;
        }
        runs += 1;
        rows += end - at;
        at = end;
    }
    if rows == 0 {
        return Ok(0);
    }
    retained.total = retained.total.saturating_add(bytes);
    if let Some(split) = &mut retained.ordered {
        split.current_encoding_bytes += bytes;
    }
    crate::observe::engine_event("ordered_frontier_disk", || {
        serde_json::json!({
            "start": range.start, "end": range.end, "rows": rows, "runs": runs, "bytes": bytes,
        })
    });
    Ok(rows)
}

pub(super) fn enqueue(
    next: &mut Vec<(usize, EncodedState)>,
    id: usize,
    encoded: EncodedState,
    on_disk: bool,
    retained: &mut memory::FrontierBytes,
) {
    if on_disk {
        let block = encoded.block_bytes();
        retained.total = retained.total.saturating_sub(block);
        if let Some(split) = &mut retained.ordered {
            split.publication_pending_bytes = split.publication_pending_bytes.saturating_sub(block);
        }
        next.push((id, empty()));
    } else {
        next.push((id, encoded));
    }
    if let Some(split) = &mut retained.ordered {
        split.enqueued(next);
    }
}
