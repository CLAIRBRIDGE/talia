use super::*;
use crate::explore::worker_panic::LockAny;
use crate::spec_trace::spec_step;

pub(super) fn collect_every_level() -> bool {
    static EVERY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *EVERY.get_or_init(|| {
        crate::test_hook!("VALUE_GC_EVERY_LEVEL").is_ok_and(|value| !value.is_empty())
    })
}

impl<'a> Graph<'a> {
    fn visit_values(&self, mut visit: impl FnMut(Value<'a>)) {
        for witness in self.step_properties.values() {
            for value in &witness.successor.0 {
                visit(*value);
            }
        }
        for label in &self.labels {
            for (_, value) in &label.arguments {
                visit(*value);
            }
            for instance in label.instances.iter() {
                for value in &instance.arguments {
                    visit(*value);
                }
            }
        }
        for edge in &self.edges {
            for instance in &edge.fairness_instances {
                for value in &instance.arguments {
                    visit(*value);
                }
            }
        }
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn retain_graph_values(&self, graph: &Graph<'a>) {
        if !self.value_collection {
            return;
        }
        let mut roots = self.retained_value_roots.lock_any();
        graph.visit_values(|value| {
            if value.storage_arena().is_some() {
                roots.insert(value);
            }
        });
    }

    /// The caller must be at a BFS level boundary, with all workers idle and no
    /// candidates/environments from the previous level left alive. Other graph
    /// runs are sequential and register their roots before the next run begins.
    #[track_caller]
    pub(super) unsafe fn collect_value_garbage(
        &self,
        graph: &Graph<'a>,
        fairness: &[liveness::FairCondition<'a>],
    ) {
        unsafe { self.collect_value_garbage_with_roots(graph, fairness, &[]) }
    }

    /// As `collect_value_garbage`, and `roots` (for example the kept values of
    /// frontier states) survive the sweep.
    #[track_caller]
    pub(super) unsafe fn collect_value_garbage_with_roots(
        &self,
        graph: &Graph<'a>,
        fairness: &[liveness::FairCondition<'a>],
        roots: &[&State<'a>],
    ) {
        if !self.value_collection {
            spec_step!("collect_choice", collect = false);
            return;
        }
        if self.arena.allocated_bytes() < self.next_value_collection.load(Ordering::Relaxed) {
            spec_step!("collect_choice", collect = false);
            return;
        }
        let collection_before = self.arena.allocated_bytes();
        let epoch = self.arena.next_epoch();
        spec_step!("collect_choice", collect = true, epoch = epoch);
        for name in self.cached_strings.values() {
            Value::String(*name).mark(epoch);
        }
        for value in self.literal_values.iter().flatten() {
            value.mark(epoch);
        }
        self.constants.derived.clear();
        self.action_relations.clear();
        self.action_cache.clear();
        self.instance_lists.clear();
        self.invariant_memo.clear();
        self.state_validation.clear();
        self.constants.mark(epoch);
        for bindings in self.scenario_bindings.values() {
            bindings.mark(epoch);
        }
        for value in self.retained_value_roots.lock_any().iter() {
            value.mark(epoch);
        }
        graph.visit_values(|value| value.mark(epoch));
        for condition in fairness {
            condition.mark_values(epoch);
        }
        for state in roots {
            for value in &state.0 {
                value.mark(epoch);
            }
        }
        spec_step!("collect_mark");
        // SAFETY: the private checking driver owns the arena and the safepoint
        // contract above accounts for every surviving internal Value container.
        #[cfg(feature = "gc-poison")]
        let poisoned_before = self.arena.poisoned_so_far();
        unsafe {
            self.arena.sweep(epoch);
        }
        #[cfg(feature = "gc-poison")]
        self.arena
            .note_site(std::panic::Location::caller(), poisoned_before);
        spec_step!("collect_sweep");
        let live = self.arena.allocated_bytes();
        memory::observation::collection(collection_before, live);
        let graph_roots = graph
            .labels
            .len()
            .saturating_mul(std::mem::size_of::<TransitionLabel<'a>>())
            .saturating_add(
                graph
                    .edges
                    .len()
                    .saturating_mul(std::mem::size_of::<GraphEdge<'a>>()),
            );
        let minimum = if cfg!(test) || collect_every_level() {
            0
        } else {
            8 << 20
        };
        let allowance = live.max(minimum).max(graph_roots / 2);
        let next = if collect_every_level() {
            0
        } else {
            live.saturating_add(allowance)
        };
        self.next_value_collection.store(next, Ordering::Relaxed);
    }
}
