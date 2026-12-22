use super::*;

pub(super) struct MergeById {
    parts: Vec<std::iter::Peekable<std::vec::IntoIter<PendingState>>>,
}

impl MergeById {
    pub(super) fn new(mut pending: Vec<Vec<PendingState>>) -> Self {
        let unsorted = pending
            .iter()
            .filter(|part| part.windows(2).any(|pair| pair[0].id > pair[1].id))
            .count();
        if unsorted > 0 {
            crate::observe::engine_event(
                "pending_unsorted",
                || serde_json::json!({ "lists": pending.len(), "unsorted": unsorted }),
            );
            for part in &mut pending {
                part.sort_unstable_by_key(|stored| stored.id);
            }
        }
        Self {
            parts: pending
                .into_iter()
                .map(|part| part.into_iter().peekable())
                .collect(),
        }
    }
}

impl Iterator for MergeById {
    type Item = PendingState;

    fn next(&mut self) -> Option<PendingState> {
        let mut smallest: Option<(usize, usize)> = None;
        for (at, part) in self.parts.iter_mut().enumerate() {
            if let Some(head) = part.peek()
                && smallest.is_none_or(|(_, id)| head.id < id)
            {
                smallest = Some((at, head.id));
            }
        }
        let (at, _) = smallest?;
        self.parts[at].next()
    }
}
