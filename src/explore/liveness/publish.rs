use super::prepared::EdgeBuilder;
use super::*;
use std::borrow::Cow;

impl<'a> Graph<'a> {
    pub(in crate::explore) fn liveness_state(
        &mut self,
        explorer: &Explorer<'a>,
        id: usize,
        state: &EncodedState,
    ) {
        if !self.edge_rows_dropped {
            self.adjacency.push(vec![]);
            self.fairness_adjacency.push(vec![]);
        }
        if let Some(atoms) = self.liveness_atoms.as_mut() {
            atoms.publish(explorer, id, state);
        }
    }

    pub(in crate::explore) fn next_edge(&mut self, source: usize) -> Result<u32, String> {
        let edge_id = crate::explore::id_limit::edge_id(self.edge_ids())?;
        if !self.edge_rows_dropped {
            self.adjacency[source].push(edge_id);
            self.fairness_adjacency[source].push(edge_id);
        }
        Ok(edge_id)
    }

    pub(in crate::explore) fn push_edge(
        &mut self,
        explorer: &Explorer<'a>,
        (source, edge_id): (usize, u32),
        row: GraphEdge<'a>,
        conditions: &[FairCondition<'a>],
        (before, after): (&EncodedState, &EncodedState),
    ) {
        if let Some(atoms) = self.liveness_atoms.as_mut() {
            let into_stopped = self.constraint_stopped.contains(&(row.target as usize));
            let step = (after != before && !into_stopped).then_some((before, after));
            atoms.publish_edge(
                explorer,
                edge_id as usize,
                Some(source),
                &row,
                conditions,
                step,
            );
        }
        if !self.edge_rows_dropped {
            self.edge_heap_bytes += crate::explore::memory::edge_heap_bytes(&row);
            self.edges.push(row);
        }
    }

    pub(in crate::explore) fn push_resolved_edge(
        &mut self,
        explorer: &Explorer<'a>,
        builder: &EdgeBuilder<'a>,
        (source, t): (usize, u32),
        target: u32,
        payload: &[u8],
    ) -> Result<(), String> {
        let Some(facts) = builder.parse(payload) else {
            return Err(format!(
                "edge ({source}, {t}): the payload does not fit its builder"
            ));
        };
        let permutation = match (builder.permutes(), self.symmetry.as_ref()) {
            (true, Some(group)) => {
                let encoded = facts
                    .rows
                    .as_ref()
                    .and_then(|rows| rows.concrete.as_deref())
                    .map(EncodedState::from_slice)
                    .ok_or_else(|| format!("edge ({source}, {t}) carries no successor"))?;
                let successor = encoded.decode_in(explorer);
                let representative =
                    graph_state(explorer, self, target as usize).map_err(|error| error.message)?;
                group.transporter(&representative, &successor, &encoded)
            }
            _ => 0,
        };
        let row = if self.edge_rows_dropped {
            None
        } else {
            Some(
                builder
                    .graph_edge(&facts, target, permutation)
                    .ok_or_else(|| format!("edge ({source}, {t}): no row part in the payload"))?,
            )
        };
        if self.liveness_atoms.is_none() && row.is_none() {
            return Err(format!(
                "edge ({source}, {t}): a graph with no prepared atoms keeps its edge rows in RAM"
            ));
        }
        let into_stopped = self.constraint_stopped.contains(&(target as usize));
        let edge_id = self.next_edge(source)? as usize;
        if let Some(atoms) = self.liveness_atoms.as_mut() {
            atoms.publish_payload(builder, (source, t, edge_id), target, into_stopped, &facts);
        }
        if let Some(row) = row {
            self.edge_heap_bytes += crate::explore::memory::edge_heap_bytes(&row);
            self.edges.push(row);
        }
        Ok(())
    }

    pub(in crate::explore) fn keep_edge_rows_on_disk(
        &mut self,
        conditions: &[FairCondition<'a>],
        variables: usize,
    ) -> bool {
        let kept = self
            .liveness_atoms
            .as_mut()
            .is_some_and(|atoms| atoms.keep_extras(conditions, variables));
        if kept {
            self.edge_rows_dropped = true;
            self.adjacency = Vec::new();
            self.fairness_adjacency = Vec::new();
        }
        kept
    }

    pub(in crate::explore) fn liveness_rows_kept(&self) -> bool {
        !self.fairness_adjacency.is_empty()
            || self
                .liveness_atoms
                .as_ref()
                .is_some_and(PreparedAtoms::has_extras)
    }

    pub(in crate::explore) fn edge_rows_readable(&self) -> bool {
        !self.edge_rows_dropped
            || self
                .liveness_atoms
                .as_ref()
                .is_some_and(PreparedAtoms::has_extras)
    }

    pub(in crate::explore) fn edge(&self, edge: u32) -> Cow<'_, GraphEdge<'a>> {
        match self.edges.get(edge as usize) {
            Some(row) => Cow::Borrowed(row),
            None => Cow::Owned(match self.liveness_atoms.as_ref() {
                Some(atoms) => atoms.rebuilt_edge(edge),
                None => unreachable!("an edge row is neither in RAM nor on disk"),
            }),
        }
    }

    pub(in crate::explore) fn out_edges(&self, state: u32) -> Vec<u32> {
        match self
            .adjacency
            .get(state as usize)
            .filter(|_| !self.edge_rows_dropped)
        {
            Some(edges) => edges.clone(),
            None => {
                let mut out = Vec::new();
                system::successors(self, state, &mut out);
                out.into_iter().map(|(edge, _)| edge).collect()
            }
        }
    }

    pub(in crate::explore) fn liveness_level_end(
        &mut self,
        end: usize,
        stop: &dyn Fn() -> bool,
    ) -> bool {
        self.liveness_atoms
            .as_mut()
            .is_some_and(|atoms| atoms.end_level(end, stop))
    }

    pub(in crate::explore) fn edge_ids(&self) -> usize {
        if self.edge_rows_dropped {
            self.liveness_atoms
                .as_ref()
                .map_or(0, |atoms| atoms.edges_published())
        } else {
            self.edges.len()
        }
    }
}
