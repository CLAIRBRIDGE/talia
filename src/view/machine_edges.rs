use super::*;
use crate::view::variants::{KeyMatch, path_bindings, write_keys};

pub(super) struct Rule<'a> {
    pub(super) model: &'a core::Model,
    pub(super) expander: &'a Expander<'a>,
    pub(super) state: &'a str,
    pub(super) kind: MachineKind,
    pub(super) variants: &'a BTreeSet<String>,
    pub(super) machine: &'a tags::Machine,
}

impl Rule<'_> {
    fn sources(&self, guards: &[core::ExprId], key: &KeyMatch) -> Option<Constraint> {
        if self.kind == MachineKind::Enum {
            resolved_constrained_variants(
                self.model,
                self.expander,
                guards,
                self.state,
                self.variants,
                key,
            )
        } else {
            tags::resolved_constrained_tags(
                self.model,
                self.expander,
                guards,
                self.state,
                self.machine,
                key,
            )
        }
    }

    fn targets(&self, value: core::ExprId, key: &KeyMatch) -> Vec<String> {
        if self.kind == MachineKind::Enum {
            resolved_targets(
                self.model,
                self.expander,
                key,
                value,
                self.state,
                self.variants,
            )
        } else {
            tags::resolved_tag_targets(
                self.model,
                self.expander,
                key,
                value,
                self.state,
                self.variants,
            )
        }
    }

    pub(super) fn path_edges(
        &self,
        action: &str,
        action_source: &Span,
        path: &ResolvedPath,
        grouping: Option<&structure::Edge>,
        edges: &mut BTreeSet<Edge>,
    ) {
        let edge = |from: String, to: String, preserves: bool, qualifier: Option<String>| Edge {
            action: action.to_string(),
            from,
            to,
            preserves,
            qualifier,
            condition: grouping.and_then(|edge| edge.condition.clone()),
            condition_span: grouping.and_then(|edge| edge.condition_span.clone()),
            delta: grouping.map(|edge| edge.delta.clone()).unwrap_or_default(),
            source: action_source.clone(),
        };
        let bindings = path_bindings(self.expander, path);
        let writes: Vec<(KeyMatch, core::ExprId)> = path
            .writes
            .iter()
            .filter(|write| resolved_write_state(self.model, write) == self.state)
            .flat_map(|write| write_keys(self.expander, write, &bindings))
            .collect();
        if writes.is_empty() {
            match self.sources(&path.guards, &KeyMatch::Any) {
                Some(constraint) => {
                    for source in constraint.values {
                        edges.insert(edge(
                            source.clone(),
                            source,
                            true,
                            constraint.qualifier.clone(),
                        ));
                    }
                }
                None => {
                    edges.insert(edge("any".into(), "unchanged".into(), true, None));
                }
            }
            return;
        }
        for (key, value) in writes {
            let targets: BTreeSet<_> = self.targets(value, &key).into_iter().collect();
            let (sources, qualifier) = self
                .sources(&path.guards, &key)
                .map(|constraint| {
                    (
                        constraint.values.into_iter().collect(),
                        constraint.qualifier,
                    )
                })
                .unwrap_or_else(|| (vec!["any".to_string()], None));
            for source in sources {
                for target in &targets {
                    let keeps = target == KEEPS;
                    let to = if keeps {
                        source.clone()
                    } else {
                        target.clone()
                    };
                    edges.insert(edge(source.clone(), to, keeps, qualifier.clone()));
                }
            }
        }
    }
}
