use crate::backend::core::{
    self, ActionId, ActionKind, DefinitionKind, ExprId, ExprKind, SymbolId, SymbolKind, Write,
};
use std::collections::BTreeSet;

mod reader;
use reader::Reader;

#[derive(Clone, Debug)]
pub(super) struct Variables(Vec<u64>);

impl Variables {
    fn empty(count: usize) -> Self {
        Self(vec![0; count.div_ceil(64)])
    }

    fn all(count: usize) -> Self {
        Self(vec![u64::MAX; count.div_ceil(64)])
    }

    fn insert(&mut self, index: usize) {
        self.0[index / 64] |= 1 << (index % 64);
    }

    pub(super) fn contains(&self, index: usize) -> bool {
        self.0[index / 64] & (1 << (index % 64)) != 0
    }

    fn indices(&self, count: usize) -> Vec<usize> {
        (0..count).filter(|index| self.contains(*index)).collect()
    }

    fn extend(&mut self, other: &Self) {
        for (word, incoming) in self.0.iter_mut().zip(&other.0) {
            *word |= incoming;
        }
    }

    pub(super) fn intersects(&self, other: &Self) -> bool {
        self.0.iter().zip(&other.0).any(|(a, b)| a & b != 0)
    }
}

#[derive(Clone, Debug)]
pub(super) struct Reads {
    pub(super) variables: Variables,
    pub(super) state_only: bool,
}

impl Reads {
    fn extend(&mut self, other: Self) {
        self.variables.extend(&other.variables);
        self.state_only &= other.state_only;
    }
}

#[derive(Clone, Debug)]
pub(super) struct Action {
    pub(super) writes: Variables,
}

impl Action {
    pub(super) fn writes_with_changes(
        &self,
        before: &super::State<'_>,
        after: &super::State<'_>,
    ) -> Variables {
        let mut writes = self.writes.clone();
        for (index, (a, b)) in before.0.iter().zip(&after.0).enumerate() {
            if !writes.contains(index) && a != b {
                writes.insert(index);
            }
        }
        writes
    }
}

pub(super) struct Conjunct {
    pub(super) expression: ExprId,
    pub(super) reads: Reads,
    pub(super) memo_reads: Option<Vec<usize>>,
}

pub(super) struct Analysis {
    pub(super) actions: Vec<Option<Action>>,
    pub(super) conjuncts: Vec<Vec<Conjunct>>,
}

impl Analysis {
    pub(super) fn owned_bytes(&self) -> usize {
        use super::memory::vec_bytes;

        let actions = self
            .actions
            .iter()
            .flatten()
            .fold(vec_bytes(&self.actions), |n, action| {
                n.saturating_add(vec_bytes(&action.writes.0))
            });
        self.conjuncts.iter().fold(
            actions.saturating_add(vec_bytes(&self.conjuncts)),
            |n, group| {
                group
                    .iter()
                    .fold(n.saturating_add(vec_bytes(group)), |n, conjunct| {
                        n.saturating_add(vec_bytes(&conjunct.reads.variables.0))
                            .saturating_add(conjunct.memo_reads.as_ref().map_or(0, vec_bytes))
                    })
            },
        )
    }

    pub(super) fn new(model: &core::Model, properties: &[(String, String, ExprId)]) -> Self {
        let reader = Reader::new(model);
        let actions = model
            .symbols
            .iter()
            .enumerate()
            .map(|(index, _)| match reader.definitions[index] {
                Some(DefinitionKind::Action { body, .. }) => {
                    Some(reader.action(*body, &mut BTreeSet::new(), 0))
                }
                _ => None,
            })
            .collect();
        let conjuncts = properties
            .iter()
            .map(|(_, kind, expression)| {
                let mut leaves = Vec::new();
                if kind == "invariant" {
                    reader.conjuncts(*expression, &mut leaves, &mut BTreeSet::new(), 0);
                } else {
                    leaves.push(*expression);
                }
                leaves
                    .into_iter()
                    .map(|expression| {
                        let reads = reader.expression(
                            expression,
                            &BTreeSet::new(),
                            &mut BTreeSet::new(),
                            0,
                        );
                        let quantified =
                            matches!(model.expression(expression).kind, ExprKind::Quant { .. });
                        let memo_reads = (reads.state_only && quantified)
                            .then(|| reads.variables.indices(model.states.len()))
                            .filter(|slots| slots.len() <= super::invariant_memo::MAX_READS);
                        Conjunct {
                            expression,
                            reads,
                            memo_reads,
                        }
                    })
                    .collect()
            })
            .collect();
        Self { actions, conjuncts }
    }
}

pub(super) fn state_only_values(model: &core::Model) -> Vec<bool> {
    let reader = Reader::new(model);
    reader
        .definitions
        .iter()
        .map(|definition| match definition {
            Some(DefinitionKind::Value(body)) => {
                reader
                    .expression(*body, &BTreeSet::new(), &mut BTreeSet::new(), 0)
                    .state_only
            }
            _ => false,
        })
        .collect()
}

#[cfg(test)]
mod owned_bytes_tests {
    use super::*;

    #[test]
    fn plan_charges_nested_allocated_capacities() {
        let mut actions = Vec::with_capacity(3);
        actions.push(Some(Action {
            writes: Variables(Vec::with_capacity(4)),
        }));
        let mut group = Vec::with_capacity(5);
        group.push(Conjunct {
            expression: ExprId(0),
            reads: Reads {
                variables: Variables(Vec::with_capacity(6)),
                state_only: true,
            },
            memo_reads: Some(Vec::with_capacity(7)),
        });
        let mut conjuncts = Vec::with_capacity(2);
        conjuncts.push(group);
        let plan = Analysis { actions, conjuncts };
        let expected = plan.actions.capacity() * std::mem::size_of::<Option<Action>>()
            + plan.actions[0].as_ref().unwrap().writes.0.capacity() * std::mem::size_of::<u64>()
            + plan.conjuncts.capacity() * std::mem::size_of::<Vec<Conjunct>>()
            + plan.conjuncts[0].capacity() * std::mem::size_of::<Conjunct>()
            + plan.conjuncts[0][0].reads.variables.0.capacity() * std::mem::size_of::<u64>()
            + plan.conjuncts[0][0].memo_reads.as_ref().unwrap().capacity()
                * std::mem::size_of::<usize>();
        assert_eq!(plan.owned_bytes(), expected);
    }
}
