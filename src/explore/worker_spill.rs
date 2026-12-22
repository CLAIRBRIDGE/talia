use super::*;

impl<'model> Search<'_, 'model> {
    pub(super) fn maybe_spill(
        &self,
        shared: &mut Shared<'model>,
        estimate: Option<usize>,
        spill_requested: bool,
    ) -> Result<(), String> {
        if self.stop_with_shared(shared) {
            return Ok(());
        }
        let (seen, frontier) = (self.seen, shared.frontier_bytes);
        let held = estimate.unwrap_or_else(|| {
            estimated_graph_bytes(&shared.graph, seen, frontier)
                .saturating_add(self.explorer.parked_worker_caches_bytes())
        });
        let margin = self.level_margin(&shared.graph, held);
        let requested_in = spill_requested;
        let margin_asked = margin > 0
            && self.memory_limit.is_some()
            && crate::memory::near_limit_with(margin as u64);
        let spill_requested = spill_requested || margin_asked;
        let was_spilled = shared.graph.spill.is_some();
        crate::observe::engine_event("spill_decision", || {
            serde_json::json!({
                "route": if self.renum.is_some() { "renumbered" } else if self.at_once { "at-once" } else { "ram" },
                "states": shared.graph.states.len(),
                "held": held,
                "frontier_bytes": frontier.total,
                "margin": margin,
                "margin_parts": self.renum.as_ref().map(|keys| {
                    let (growth, join, level) = keys.margin_parts(shared.graph.states.len(), held);
                    serde_json::json!({"state_bytes": growth, "join_bytes": join, "next_level_states": level})
                }),
                "requested_in": requested_in,
                "margin_asked": margin_asked,
                "requested": spill_requested,
                "near_limit": crate::memory::near_limit(),
                "resident": crate::memory::read_resident_bytes().unwrap_or(0),
                "spill_at": crate::memory::spill_point(),
                "limit": self.memory_limit,
                "held_over_limit": self.memory_limit.is_some_and(|limit| held > limit),
                "held_and_margin_over_limit": self.memory_limit.is_some_and(|limit| held.saturating_add(margin) > limit),
                "already_spilled": was_spilled,
            })
        });
        if search_lifecycle::spill_over_with_signal(
            &mut shared.graph,
            self.options,
            seen,
            self.uses_keys,
            self.memory_limit,
            frontier,
            spill_requested,
            |graph| {
                estimate
                    .unwrap_or_else(|| {
                        estimated_graph_bytes(graph, seen, frontier)
                            .saturating_add(self.explorer.parked_worker_caches_bytes())
                    })
                    .saturating_add(margin)
            },
        )? {
            self.stop_with_shared(shared);
        }
        Ok(())
    }
}
