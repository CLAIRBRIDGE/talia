use super::*;
use crate::explore::worker_panic::LockAny;

impl Explorer<'_> {
    pub(in super::super) fn parked_evaluator_bytes(&self) -> usize {
        let scenarios = self.scenario_bindings.values().fold(
            memory::eval_map_bytes(&self.scenario_bindings),
            |sum, bindings| sum.saturating_add(bindings.parked_bytes()),
        );
        self.parked_worker_caches_bytes()
            .saturating_add(self.classifications.parked_bytes())
            .saturating_add(self.constants.parked_bytes())
            .saturating_add(self.constants.derived.parked_index_bytes())
            .saturating_add(self.integer_range.parked_bytes())
            .saturating_add(scenarios)
            .saturating_add(memory::eval_set_bytes(
                &self.retained_value_roots.lock_any(),
            ))
    }

    pub(in super::super) fn parked_worker_caches_bytes(&self) -> usize {
        let action = self.action_buffers.parked_bytes(|buffers| {
            buffers
                .iter()
                .fold(memory::vec_bytes(buffers), |bytes, buffer| {
                    bytes.saturating_add(buffer.parked_bytes())
                })
        });
        let update = self.update_buffers.parked_bytes(|buffers| {
            buffers
                .iter()
                .fold(memory::vec_bytes(buffers), |bytes, buffer| {
                    bytes.saturating_add(buffer.parked_bytes())
                })
        });
        let memos = self.type_memos.parked_bytes(|memos| {
            memos.iter().fold(memory::vec_bytes(memos), |bytes, map| {
                bytes.saturating_add(memory::eval_map_bytes(map))
            })
        });
        let lists = self.instance_lists.parked_bytes(|lists| {
            lists
                .iter()
                .fold(memory::eval_set_bytes(lists), |bytes, list| {
                    let bytes = bytes.saturating_add(memory::arc_bytes(list));
                    list.iter().fold(bytes, |bytes, instance| {
                        bytes.saturating_add(memory::vec_bytes(&instance.arguments))
                    })
                })
        });
        let validation = self
            .state_validation
            .parked_bytes(refinements::StateValidation::parked_bytes);
        let relations = self
            .action_relations
            .parked_bytes(expression_calls::ActionRelations::parked_bytes);
        let invariants = self
            .invariant_memo
            .parked_bytes(invariant_memo::Memo::parked_bytes);
        self.action_cache
            .parked_bytes()
            .saturating_add(self.constants.derived.parked_bytes())
            .saturating_add(validation)
            .saturating_add(relations)
            .saturating_add(invariants)
            .saturating_add(action)
            .saturating_add(update)
            .saturating_add(memos)
            .saturating_add(lists)
    }

    pub(in super::super) fn with_worker_caches<R>(&self, f: impl FnOnce() -> R) -> R {
        self.action_cache.with_worker(|| {
            self.constants.derived.with_worker(|| {
                self.state_validation.scope(|| {
                    self.action_relations.scope(|| {
                        self.action_buffers.scope(|| {
                            self.update_buffers.scope(|| {
                                self.instance_lists.scope(|| {
                                    self.invariant_memo.scope(|| self.type_memos.scope(f))
                                })
                            })
                        })
                    })
                })
            })
        })
    }
}
