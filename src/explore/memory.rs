use super::*;

#[path = "memory_charge.rs"]
mod charge;
#[path = "memory_error.rs"]
mod error;
#[path = "memory_events.rs"]
mod events;
pub(super) use events::{
    add_seen_entry_ids, evaluator_caches, evaluator_caches_resident, measure_evaluator_caches,
    print_memory_diag, print_memory_event, print_memory_high, seen_entry_ids, sub_seen_entry_ids,
};
#[path = "memory_observation.rs"]
pub(super) mod observation;
#[path = "memory_split.rs"]
pub(super) mod split;
pub(super) use error::engine_error;
mod tables;
pub(super) use tables::CliTable;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(super) use tables::{
    CliTableScope, cli_tables_active, close_cli_spill, retire_cli_spill, wait_for_cli_tables,
};
pub(super) use tables::{push_spilled_state, spill_state_tables};

pub(super) fn vec_bytes<T>(vector: &Vec<T>) -> usize {
    vector.capacity().saturating_mul(std::mem::size_of::<T>())
}

pub(super) fn eval_map_bytes<K, V>(map: &HashMap<K, V>) -> usize {
    visited::hash_capacity_charge::<(K, V)>(map.capacity())
}

pub(super) fn eval_set_bytes<K>(set: &HashSet<K>) -> usize {
    visited::hash_capacity_charge::<K>(set.capacity())
}

pub(super) fn parked_thread_bytes() -> usize {
    symmetry::parked_work_bytes()
        .saturating_add(eval_cache::parked_thread_bytes())
        .saturating_add(environment::parked_thread_bytes())
        .saturating_add(value_arena::parked_front_bytes())
        .saturating_add(row_slab::parked_thread_bytes())
}

pub(super) fn edge_heap_bytes(edge: &GraphEdge<'_>) -> usize {
    const BLOCK_HEADER: usize = 16;
    let block = |bytes: usize| {
        if bytes == 0 { 0 } else { bytes + BLOCK_HEADER }
    };
    let instances =
        block(edge.fairness_instances.capacity() * std::mem::size_of::<ActionInstance<'_>>())
            + edge
                .fairness_instances
                .iter()
                .map(|instance| {
                    block(instance.arguments.capacity() * std::mem::size_of::<Value<'_>>())
                })
                .sum::<usize>();
    let successor = edge
        .concrete_successor
        .as_ref()
        .map_or(0, EncodedState::allocated_bytes);
    block(edge.changed_variables.capacity())
        + instances
        + successor
        + 2 * std::mem::size_of::<u32>()
}

#[derive(Clone, Copy, Default)]
pub(super) struct FrontierBytes {
    pub total: usize,
    pub shared: usize,
    pub ordered: Option<split::Split>,
}

impl FrontierBytes {
    pub(super) fn push(&mut self, state: &EncodedState, row: Option<&EncodedState>) {
        self.total = self.total.saturating_add(state.allocated_bytes());
        if row.is_some_and(|row| row.shares_block(state)) {
            self.shared += state.block_bytes();
        }
    }
}

pub(super) fn shared_row_bytes(
    state: &EncodedState,
    key: Option<&EncodedState>,
    held: Option<&EncodedState>,
) -> usize {
    let row = key.unwrap_or(state);
    let with_visited = held
        .filter(|held| held.shares_block(row))
        .map_or(0, EncodedState::block_bytes);
    let in_tables = key
        .filter(|key| key.shares_block(state))
        .map_or(0, |_| state.block_bytes());
    with_visited + in_tables
}

impl Graph<'_> {
    pub(super) fn count_row(
        &mut self,
        row: &Row,
        key: Option<&EncodedState>,
        held: Option<&EncodedState>,
    ) {
        if self.spill.is_none() {
            self.state_bytes += row.held_bytes() + key.map_or(0, EncodedState::allocated_bytes);
            self.shared_bytes += row
                .state()
                .map_or(0, |state| shared_row_bytes(state, key, held));
        }
    }

    pub(super) fn counted_twice(&self, frontier: FrontierBytes) -> usize {
        if self.states.is_resident() {
            self.shared_bytes + frontier.shared
        } else {
            self.shared_bytes
        }
    }
}

fn stopped_set_charge(capacity: usize) -> usize {
    if capacity == 0 {
        return 0;
    }
    capacity
        .saturating_mul(2)
        .saturating_mul(std::mem::size_of::<usize>() + 1)
        .saturating_add(32)
}

fn property_memory_bytes(graph: &Graph<'_>) -> usize {
    fn table<T>(capacity: usize) -> usize {
        if capacity == 0 {
            return 0;
        }
        capacity
            .saturating_mul(2)
            .saturating_mul(std::mem::size_of::<T>().saturating_add(1))
            .saturating_add(16)
            .saturating_add(std::mem::align_of::<T>().max(16))
    }
    let keys = graph
        .properties
        .keys()
        .chain(graph.stopped_always.keys())
        .chain(graph.step_properties.keys())
        .fold(0usize, |sum, name| sum.saturating_add(name.capacity()));
    let witnesses = graph.step_properties.values().fold(0usize, |sum, witness| {
        sum.saturating_add(
            witness
                .successor
                .0
                .capacity()
                .saturating_mul(std::mem::size_of::<Value<'_>>()),
        )
    });
    table::<(String, usize)>(graph.properties.capacity())
        .saturating_add(table::<(String, bool)>(graph.stopped_always.capacity()))
        .saturating_add(table::<(String, StepWitness<'_>)>(
            graph.step_properties.capacity(),
        ))
        .saturating_add(keys)
        .saturating_add(witnesses)
}

pub(super) fn shared_allocation_bytes(payload: usize, alignment: usize) -> usize {
    payload
        .saturating_add(2 * std::mem::size_of::<usize>())
        .saturating_add(alignment.max(std::mem::align_of::<usize>()))
}

pub(super) fn arc_bytes<T: ?Sized>(arc: &Arc<T>) -> usize {
    let value = arc.as_ref();
    shared_allocation_bytes(std::mem::size_of_val(value), std::mem::align_of_val(value))
}

pub(super) fn span_storage(span: &Span) -> usize {
    span.file.capacity().saturating_add(
        span.node
            .as_ref()
            .map_or(0, |node| shared_allocation_bytes(node.len(), 1)),
    )
}

pub(super) fn runtime_error_heap_bytes(error: &RuntimeError) -> usize {
    error
        .message
        .capacity()
        .saturating_add(span_storage(&error.source))
}

fn shared_span_bytes(span: &Span) -> usize {
    shared_allocation_bytes(std::mem::size_of::<Span>(), std::mem::align_of::<Span>())
        .saturating_add(span_storage(span))
}

pub(super) fn btree_node_bytes<K, V>(entries: usize) -> usize {
    if entries == 0 {
        return 0;
    }
    let nodes = if entries < 11 {
        1
    } else {
        1 + (entries - 1) / 5
    };
    let internal = (nodes + 3) / 6;
    let align = std::mem::align_of::<K>()
        .max(std::mem::align_of::<V>())
        .max(std::mem::align_of::<usize>());
    let field = |size: usize| size.next_multiple_of(align);
    let leaf = field(std::mem::size_of::<[K; 11]>())
        + field(std::mem::size_of::<[V; 11]>())
        + field(std::mem::size_of::<usize>())
        + 2 * field(std::mem::size_of::<u16>());
    nodes
        .saturating_mul(leaf)
        .saturating_add(internal.saturating_mul(field(std::mem::size_of::<[usize; 12]>())))
}

#[derive(Default)]
pub(super) struct PreparedMetadata {
    graph_bytes: usize,
    pub(super) worker_symmetry_bytes: usize,
    pub(super) worker_property_bytes: usize,
}

impl PreparedMetadata {
    pub(super) fn new(
        counts: &BTreeMap<String, u64>,
        graph: Option<&SymmetryGroup>,
        worker: Option<&SymmetryGroup>,
    ) -> Self {
        let nodes = btree_node_bytes::<String, u64>(counts.len());
        let keys_and_nodes = counts
            .keys()
            .fold(nodes, |n, key| n.saturating_add(key.capacity()));
        Self {
            graph_bytes: keys_and_nodes.saturating_add(graph.map_or(0, |g| {
                g.owned_buffer_bytes()
                    .saturating_add(g.shared_counter_bytes())
            })),
            worker_symmetry_bytes: worker.map_or(0, SymmetryGroup::owned_buffer_bytes),
            worker_property_bytes: 0,
        }
    }

    pub(super) fn set_worker_properties(
        &mut self,
        properties: &Vec<(String, String, ExprId)>,
        step_properties: &Vec<(String, ExprId, bool)>,
    ) {
        let slots = vec_bytes(properties).saturating_add(vec_bytes(step_properties));
        let states = properties.iter().fold(slots, |bytes, (name, kind, _)| {
            bytes
                .saturating_add(name.capacity())
                .saturating_add(kind.capacity())
        });
        self.worker_property_bytes = step_properties.iter().fold(states, |bytes, (name, _, _)| {
            bytes.saturating_add(name.capacity())
        });
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
#[test]
fn prepared_tree_nodes_cover_the_pinned_leaf_and_split_layouts() {
    let mut counts = BTreeMap::new();
    assert_eq!(PreparedMetadata::new(&counts, None, None).graph_bytes, 0);
    for id in 0..12 {
        let mut key = String::with_capacity(100);
        use std::fmt::Write;
        write!(key, "constraint{id}").unwrap();
        counts.insert(key, id as u64);
    }
    let names: usize = counts.keys().map(String::capacity).sum();
    assert!(PreparedMetadata::new(&counts, None, None).graph_bytes >= names + 2 * 368 + 464);
    let permutation_nodes = btree_node_bytes::<(SymbolId, usize), usize>;
    assert_eq!(permutation_nodes(0), 0);
    assert!(permutation_nodes(1) >= 280);
    assert!(permutation_nodes(12) >= 2 * 280 + 376);
}

fn graph_metadata_bytes(graph: &Graph<'_>) -> usize {
    let counts = &graph.transitions_by_site;
    counts
        .chooses
        .capacity()
        .saturating_add(counts.actions.capacity())
        .saturating_mul(std::mem::size_of::<usize>())
        .saturating_add(graph.prepared_metadata.graph_bytes)
        .saturating_add(graph.scenario.capacity())
        .saturating_add(
            graph
                .spill
                .as_ref()
                .map_or(0, |spill| spill.path.capacity()),
        )
        .saturating_add(graph.stopped_job.as_ref().map_or(0, |(job, reason)| {
            job.capacity().saturating_add(reason.capacity())
        }))
        .saturating_add(graph.error.as_ref().map_or(0, runtime_error_heap_bytes))
}

fn label_owned_bytes(label: &TransitionLabel<'_>) -> usize {
    let instances = label.instances.iter().fold(0usize, |sum, instance| {
        sum.saturating_add(
            instance
                .arguments
                .capacity()
                .saturating_mul(std::mem::size_of::<Value<'_>>()),
        )
    });
    label
        .arguments
        .capacity()
        .saturating_mul(std::mem::size_of::<(SymbolId, Value<'_>)>())
        .saturating_add(shared_span_bytes(&label.source))
        .saturating_add(shared_span_bytes(&label.edge))
        .saturating_add(shared_allocation_bytes(
            label
                .instances
                .len()
                .saturating_mul(std::mem::size_of::<ActionInstance<'_>>()),
            std::mem::align_of::<ActionInstance<'_>>(),
        ))
        .saturating_add(instances)
}

pub(super) fn worker_label_index_bytes(labels: &HashMap<TransitionLabel<'_>, u32>) -> usize {
    let table = if labels.capacity() == 0 {
        0
    } else {
        labels
            .capacity()
            .saturating_mul(2)
            .saturating_mul(std::mem::size_of::<(TransitionLabel<'_>, u32)>().saturating_add(1))
            .saturating_add(16)
            .saturating_add(std::mem::align_of::<(TransitionLabel<'_>, u32)>().max(16))
    };
    labels.keys().fold(table, |sum, label| {
        sum.saturating_add(label_owned_bytes(label))
    })
}

pub(super) fn estimated_graph_bytes<'a>(
    graph: &Graph<'a>,
    seen: &Visited,
    frontier: FrontierBytes,
) -> usize {
    graph_bytes_with_arena(graph, seen, frontier, graph.arena.allocated_bytes())
}

pub(super) fn estimated_parked_graph_bytes(
    graph: &Graph<'_>,
    seen: &Visited,
    frontier: FrontierBytes,
) -> usize {
    let arena = graph.arena;
    graph_bytes_with_arena(
        graph,
        seen,
        frontier,
        arena.parked_bytes().max(arena.allocated_bytes()),
    )
}

fn graph_bytes_with_arena<'a>(
    graph: &Graph<'a>,
    seen: &Visited,
    frontier: FrontierBytes,
    arena_bytes: usize,
) -> usize {
    charge::GraphCharge::sample(graph, seen, frontier, arena_bytes).estimate()
}
