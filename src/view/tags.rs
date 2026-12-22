use super::variants::{KeyMatch, resolved_state_key_reference};
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MachineKind {
    Enum,
    Tags,
    Bool,
}

impl MachineKind {
    pub fn name(self) -> &'static str {
        match self {
            MachineKind::Enum => "enum",
            MachineKind::Tags => "tags",
            MachineKind::Bool => "bool",
        }
    }
}

pub(crate) const FALLBACK_NOTE: &str = "Drawn from the actions' code by the tag of each value, not from a run: a step shown here may never run.";

pub(super) struct Machine {
    pub(super) kind: MachineKind,
    pub(super) name: String,
    pub(super) nodes: Vec<String>,
    pub(super) map: bool,
}

const FALSE: &str = "False";
const TRUE: &str = "True";

fn bool_node(value: bool) -> &'static str {
    if value { TRUE } else { FALSE }
}

pub(super) fn fallback_type(checked: &Checked, state: &str) -> Option<Machine> {
    fn descend(checked: &Checked, ty: usize, map: bool) -> Option<Machine> {
        match checked.types.get(ty) {
            Type::Map(_, value) => descend(checked, *value, true),
            Type::Bool => Some(Machine {
                kind: MachineKind::Bool,
                name: "Bool".into(),
                nodes: vec![FALSE.into(), TRUE.into()],
                map,
            }),
            Type::Record(name) | Type::Parameterized(name, _) => {
                let record = checked.records.get(name)?;
                if !record.is_message() {
                    return None;
                }
                let declared =
                    checked
                        .declarations
                        .iter()
                        .find_map(|declaration| match &declaration.kind {
                            DeclKind::Message(constructors) if declaration.name == *name => Some(
                                constructors
                                    .iter()
                                    .map(|constructor| constructor.name.clone())
                                    .collect::<Vec<_>>(),
                            ),
                            _ => None,
                        });
                let nodes = declared
                    .filter(|nodes| {
                        nodes.len() == record.constructors.len()
                            && nodes
                                .iter()
                                .all(|node| record.constructors.contains_key(node))
                    })
                    .unwrap_or_else(|| record.constructors.keys().cloned().collect());
                Some(Machine {
                    kind: MachineKind::Tags,
                    name: name.clone(),
                    nodes,
                    map,
                })
            }
            _ => None,
        }
    }
    descend(checked, *checked.globals.get(state)?, false)
}

pub(super) fn direct_tag(expression: &Expr, nodes: &BTreeSet<String>) -> Option<String> {
    let known = |name: &str| nodes.contains(name).then(|| name.to_string());
    match &expression.kind {
        ExprKind::Parenthesized(inner) => direct_tag(inner, nodes),
        ExprKind::Name(name) => known(name),
        ExprKind::Bool(value) => known(bool_node(*value)),
        ExprKind::Record { constructor, .. } => known(constructor),
        ExprKind::Call(callee, _) => match &callee.kind {
            ExprKind::Name(name) => known(name),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn resolved_tag_targets(
    model: &core::Model,
    expander: &Expander<'_>,
    key: &KeyMatch,
    expression: core::ExprId,
    state: &str,
    nodes: &BTreeSet<String>,
) -> Vec<String> {
    match &model.expression(expression).kind {
        core::ExprKind::Message { constructor, .. } if nodes.contains(constructor) => {
            return vec![constructor.clone()];
        }
        core::ExprKind::Literal(core::Literal::Bool(value))
            if nodes.contains(bool_node(*value)) =>
        {
            return vec![bool_node(*value).into()];
        }
        _ => {}
    }
    let keeps = |id: core::ExprId| match &model.expression(id).kind {
        core::ExprKind::Name(_) => {
            resolved_state_key_reference(model, &expander.expression(id), state, key)
        }
        core::ExprKind::Index(root, _)
            if matches!(model.expression(*root).kind, core::ExprKind::Name(_)) =>
        {
            resolved_state_key_reference(model, &expander.expression(id), state, key)
        }
        _ => false,
    };
    if keeps(expression) {
        return vec![KEEPS.into()];
    }
    match &model.expression(expression).kind {
        core::ExprKind::Case { arms, .. } => arms
            .iter()
            .flat_map(|(_, arm)| resolved_tag_targets(model, expander, key, *arm, state, nodes))
            .collect(),
        _ => vec!["computed".into()],
    }
}

pub(super) fn resolved_constrained_tags(
    model: &core::Model,
    expander: &Expander<'_>,
    guards: &[core::ExprId],
    state: &str,
    machine: &Machine,
    key: &KeyMatch,
) -> Option<Constraint> {
    let mut found: Option<BTreeSet<String>> = None;
    for guard in guards {
        let expression = expander.expression(*guard);
        if let Some(values) = expression_tags(model, &expression, state, machine, key) {
            found = Some(match found {
                Some(current) => current.intersection(&values).cloned().collect(),
                None => values,
            });
        }
    }
    found.map(|values| Constraint {
        values,
        qualifier: None,
    })
}

fn tag_atom(
    model: &core::Model,
    expression: &AnalyzedExpr,
    machine: &Machine,
) -> Option<(String, bool)> {
    match expression {
        AnalyzedExpr::Literal(AnalyzedLiteral::Bool(value))
            if machine.kind == MachineKind::Bool =>
        {
            Some((bool_node(*value).into(), true))
        }
        AnalyzedExpr::Case(id) if machine.kind == MachineKind::Tags => {
            match &model.expression(*id).kind {
                core::ExprKind::Message {
                    constructor,
                    fields,
                } if machine.nodes.contains(constructor) => {
                    Some((constructor.clone(), fields.is_empty()))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn expression_tags(
    model: &core::Model,
    expression: &AnalyzedExpr,
    state: &str,
    machine: &Machine,
    key: &KeyMatch,
) -> Option<BTreeSet<String>> {
    let atom = |candidate: &AnalyzedExpr, value: &AnalyzedExpr| {
        resolved_state_key_reference(model, candidate, state, key)
            .then(|| tag_atom(model, value, machine))
            .flatten()
    };
    match expression {
        _ if machine.kind == MachineKind::Bool
            && resolved_state_key_reference(model, expression, state, key) =>
        {
            Some(BTreeSet::from([TRUE.to_string()]))
        }
        AnalyzedExpr::Unary(core::Unary::Not, value)
            if machine.kind == MachineKind::Bool
                && resolved_state_key_reference(model, value, state, key) =>
        {
            Some(BTreeSet::from([FALSE.to_string()]))
        }
        AnalyzedExpr::Binary(core::Binary::Equal, left, right) => atom(left, right)
            .or_else(|| atom(right, left))
            .map(|(tag, _)| BTreeSet::from([tag])),
        AnalyzedExpr::Binary(core::Binary::NotEqual, left, right) => {
            let (tag, exact) = atom(left, right).or_else(|| atom(right, left))?;
            exact.then(|| {
                machine
                    .nodes
                    .iter()
                    .filter(|node| **node != tag)
                    .cloned()
                    .collect()
            })
        }
        AnalyzedExpr::Binary(core::Binary::And, left, right) => {
            match (
                expression_tags(model, left, state, machine, key),
                expression_tags(model, right, state, machine, key),
            ) {
                (Some(left), Some(right)) => Some(left.intersection(&right).cloned().collect()),
                (Some(values), None) | (None, Some(values)) => Some(values),
                (None, None) => None,
            }
        }
        AnalyzedExpr::Binary(core::Binary::Or, left, right) => {
            let mut left = expression_tags(model, left, state, machine, key)?;
            left.extend(expression_tags(model, right, state, machine, key)?);
            Some(left)
        }
        _ => None,
    }
}
