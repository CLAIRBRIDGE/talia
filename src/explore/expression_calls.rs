use super::*;

#[derive(Default)]
pub(super) struct ActionRelations<'a> {
    before: Option<State<'a>>,
    pub(super) values: HashMap<EvalCacheKey<'a>, HashSet<State<'a>>>,
    #[cfg(test)]
    pub(super) generations: usize,
}
impl<'a> ActionRelations<'a> {
    pub(super) fn parked_bytes(&self) -> usize {
        let before = self
            .before
            .as_ref()
            .map_or(0, |state| memory::vec_bytes(&state.0));
        let bytes = before.saturating_add(memory::eval_map_bytes(&self.values));
        self.values.iter().fold(bytes, |bytes, (key, states)| {
            let states = states
                .iter()
                .fold(memory::eval_set_bytes(states), |bytes, state| {
                    bytes.saturating_add(memory::vec_bytes(&state.0))
                });
            bytes
                .saturating_add(memory::vec_bytes(&key.arguments))
                .saturating_add(memory::vec_bytes(&key.captures))
                .saturating_add(states)
        })
    }

    pub(super) fn context(&mut self, before: &State<'a>) {
        if self.before.as_ref() != Some(before) {
            self.before = Some(before.clone());
            self.values.clear();
        }
    }
}
