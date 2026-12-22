use super::*;

#[derive(serde::Serialize)]
pub(super) struct GraphCharge {
    state_bytes: usize,
    state_table: usize,
    key_table: usize,
    parents: usize,
    adjacency: usize,
    fairness_adjacency: usize,
    edges: usize,
    edge_heap: usize,
    labels: usize,
    label_payload: usize,
    stopped_sets: usize,
    properties: usize,
    graph_metadata: usize,
    visited: usize,
    visited_fixed: usize,
    frontier: usize,
    arena: usize,
    liveness_files: usize,
    slab_bytes: usize,
    shared: usize,
}

impl GraphCharge {
    pub(super) fn sample<'a>(
        graph: &Graph<'a>,
        seen: &Visited,
        frontier: FrontierBytes,
        arena: usize,
    ) -> Self {
        Self {
            state_bytes: graph.state_bytes,
            state_table: graph.states.memory_capacity_bytes(),
            key_table: graph.keys.memory_capacity_bytes(),
            parents: graph.parents.memory_bytes(),
            adjacency: vec_bytes(&graph.adjacency),
            fairness_adjacency: vec_bytes(&graph.fairness_adjacency),
            edges: vec_bytes(&graph.edges),
            edge_heap: graph.edge_heap_bytes,
            labels: vec_bytes(&graph.labels),
            label_payload: graph.labels.iter().fold(0usize, |sum, label| {
                sum.saturating_add(label_owned_bytes(label))
            }),
            stopped_sets: stopped_set_charge(graph.constraint_stopped.capacity())
                .saturating_add(stopped_set_charge(graph.action_stopped.capacity())),
            properties: property_memory_bytes(graph),
            graph_metadata: graph_metadata_bytes(graph),
            visited: seen.estimated_bytes(),
            visited_fixed: seen.fixed_memory_bytes(),
            frontier: frontier.total,
            arena,
            liveness_files: liveness::files_bytes(graph),
            slab_bytes: row_slab::mapped_slab_bytes(),
            shared: graph.counted_twice(frontier),
        }
    }

    pub(super) fn slabs(&self) -> usize {
        self.slab_bytes / row_slab::SLAB_BYTES
    }

    pub(super) fn estimate(&self) -> usize {
        let total = [
            self.state_bytes,
            self.state_table,
            self.key_table,
            self.parents,
            self.adjacency,
            self.fairness_adjacency,
            self.edges,
            self.edge_heap,
            self.labels,
            self.label_payload,
            self.stopped_sets,
            self.properties,
            self.graph_metadata,
            self.visited,
            self.visited_fixed,
            self.frontier,
            self.arena,
            self.liveness_files,
            self.slab_bytes,
        ]
        .into_iter()
        .fold(0usize, usize::saturating_add);
        if total == usize::MAX {
            total
        } else {
            total.saturating_sub(self.shared)
        }
    }
}
