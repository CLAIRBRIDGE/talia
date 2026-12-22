use super::*;

use memory::split::Split;

pub(super) fn frontier_bytes(
    frontier: &Vec<(usize, EncodedState)>,
    states: &StateTable,
) -> memory::FrontierBytes {
    let mut bytes = search_lifecycle::frontier_bytes(frontier, states);
    if crate::observe::engine_log_on() {
        bytes.ordered = Some(Split {
            current_count: frontier.len(),
            current_capacity: frontier.capacity(),
            current_encoding_bytes: bytes.total,
            ..Default::default()
        });
    }
    bytes
}

fn argument_bytes(successor: &successor::Successor<'_>) -> usize {
    let transition = &successor.transition;
    transition.arguments.capacity() * std::mem::size_of::<(SymbolId, Value<'_>)>()
        + transition
            .instances
            .iter()
            .map(|instance| instance.arguments.capacity() * std::mem::size_of::<Value<'_>>())
            .sum::<usize>()
}

impl Split {
    pub(super) fn begin_batch(
        &mut self,
        frontier: &[(usize, EncodedState)],
        range: std::ops::Range<usize>,
    ) {
        self.expanded_encoding_bytes += frontier[self.expanded_count..range.start]
            .iter()
            .map(|(_, state)| state.allocated_bytes())
            .sum::<usize>();
        self.expanded_count = range.start;
        self.active_source_count = range.len();
        self.active_source_encoding_bytes = frontier[range]
            .iter()
            .map(|(_, state)| state.allocated_bytes())
            .sum();
    }

    pub(super) fn source_map(&mut self, capacity: usize) {
        self.source_map_capacity = capacity;
        self.source_map_bytes = capacity * (std::mem::size_of::<(usize, &EncodedState)>() + 1);
    }

    pub(super) fn candidates(&mut self, candidates: &[(usize, successor::Successor<'_>)]) {
        for (_, successor) in candidates {
            self.candidate_count += 1;
            self.candidate_encoding_bytes += successor.encoded.allocated_bytes();
            self.candidate_accounted_bytes += search_lifecycle::candidate_bytes(successor);
            self.candidate_decoded_capacity += successor.transition.successor.0.capacity();
            self.candidate_argument_bytes += argument_bytes(successor);
        }
    }

    pub(super) fn take_candidate(&mut self, successor: &successor::Successor<'_>) {
        self.candidate_count = self.candidate_count.saturating_sub(1);
        self.candidate_encoding_bytes = self
            .candidate_encoding_bytes
            .saturating_sub(successor.encoded.allocated_bytes());
        self.candidate_accounted_bytes = self
            .candidate_accounted_bytes
            .saturating_sub(search_lifecycle::candidate_bytes(successor));
        self.candidate_decoded_capacity = self
            .candidate_decoded_capacity
            .saturating_sub(successor.transition.successor.0.capacity());
        self.candidate_argument_bytes = self
            .candidate_argument_bytes
            .saturating_sub(argument_bytes(successor));
    }

    pub(super) fn admitting(&mut self, encoded: &EncodedState) {
        self.publication_pending_bytes += encoded.allocated_bytes();
    }

    pub(super) fn enqueued(&mut self, frontier: &Vec<(usize, EncodedState)>) {
        self.next_count = frontier.len();
        self.next_capacity = frontier.capacity();
        self.next_encoding_bytes += self.publication_pending_bytes;
        self.publication_pending_bytes = 0;
    }

    pub(super) fn prepared(&mut self, edges: &Option<Vec<parallel_publication::Prepared<'_>>>) {
        self.prepared_count = 0;
        self.prepared_capacity = edges.as_ref().map_or(0, Vec::capacity);
        self.prepared_bytes =
            self.prepared_capacity * std::mem::size_of::<parallel_publication::Prepared<'_>>();
        if let Some(edges) = edges {
            for edge in edges.iter().flatten() {
                self.prepared_count += 1;
                self.prepared_bytes += prepared_heap_bytes(edge);
            }
        }
    }

    pub(super) fn take_prepared(
        &mut self,
        edge: Option<&Result<parallel_publication::Edge<'_>, RuntimeError>>,
    ) {
        if let Some(edge) = edge {
            self.prepared_count = self.prepared_count.saturating_sub(1);
            self.prepared_bytes = self
                .prepared_bytes
                .saturating_sub(prepared_heap_bytes(edge));
        }
    }

    pub(super) fn release_batch(&mut self) {
        self.prepared_count = 0;
        self.prepared_capacity = 0;
        self.prepared_bytes = 0;
    }

    pub(super) fn released(&mut self, range: std::ops::Range<usize>, freed: usize, kept: usize) {
        debug_assert_eq!(self.expanded_count, range.start);
        self.released_count += range.len();
        self.released_bytes += freed;
        self.current_encoding_bytes = self.current_encoding_bytes.saturating_sub(freed);
        self.expanded_encoding_bytes += kept;
        self.expanded_count = range.end;
        self.active_source_count = 0;
        self.active_source_encoding_bytes = 0;
        self.source_map_capacity = 0;
        self.source_map_bytes = 0;
    }
}

fn prepared_heap_bytes(edge: &Result<parallel_publication::Edge<'_>, RuntimeError>) -> usize {
    edge.as_ref().map_or(0, |edge| {
        edge.changed_variables.capacity()
            + edge.fairness_instances.capacity() * std::mem::size_of::<ActionInstance<'_>>()
            + edge
                .fairness_instances
                .iter()
                .map(|instance| instance.arguments.capacity() * std::mem::size_of::<Value<'_>>())
                .sum::<usize>()
    })
}
