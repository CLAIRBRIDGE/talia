use super::super::core::{self, SymbolId, ValueType};
#[cfg(feature = "native")]
use super::{NESTED_MAP, UNRANGED_INT};
use std::collections::BTreeSet;

#[cfg(feature = "native")]
pub(super) fn z3_checks<'a>(
    model: &core::Model,
    reasons: impl IntoIterator<Item = &'a String>,
) -> bool {
    reasons
        .into_iter()
        .all(|reason| reason == UNRANGED_INT || reason == NESTED_MAP)
        && crate::symbolic::inductive_model_refusal(model).is_none()
        && !model
            .expressions
            .iter()
            .any(|expression| expression.ty.any(|node| matches!(node, ValueType::String)))
        && !model
            .records
            .keys()
            .any(|owner| contains_itself(model, *owner))
}

#[cfg(not(feature = "native"))]
pub(super) fn z3_checks<'a>(
    _model: &core::Model,
    _reasons: impl IntoIterator<Item = &'a String>,
) -> bool {
    false
}

fn field_types(model: &core::Model, owner: SymbolId) -> Vec<ValueType> {
    let record = &model.records[&owner];
    record
        .fields
        .iter()
        .chain(record.constructors.values().flatten())
        .map(|(_, ty)| ty.clone())
        .collect()
}

fn reaches(model: &core::Model, ty: &ValueType, predicate: impl Fn(&ValueType) -> bool) -> bool {
    let mut pending = vec![ty.clone()];
    let mut seen = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        let mut records = Vec::new();
        let found = ty.any(|node| {
            if let ValueType::Record(owner) = node {
                records.push(*owner);
            }
            predicate(node)
        });
        if found {
            return true;
        }
        for owner in records {
            if seen.insert(owner) {
                pending.extend(field_types(model, owner));
            }
        }
    }
    false
}

#[cfg(feature = "native")]
fn contains_itself(model: &core::Model, owner: SymbolId) -> bool {
    field_types(model, owner).iter().any(|field| {
        reaches(
            model,
            field,
            |node| matches!(node, ValueType::Record(inner) if *inner == owner),
        )
    })
}

pub(crate) fn holds_string(model: &core::Model, ty: &ValueType) -> bool {
    reaches(model, ty, |node| matches!(node, ValueType::String))
}

pub(crate) fn string_closure_states(model: &core::Model) -> Vec<SymbolId> {
    model
        .states
        .iter()
        .copied()
        .filter(|state| holds_string(model, model.symbol(*state).ty.as_ref().expect("state type")))
        .collect()
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) fn string_start_note(model: &core::Model) -> Option<String> {
    if string_closure_states(model).is_empty() || model.string_literals.is_empty() {
        return None;
    }
    let literals = model
        .string_literals
        .iter()
        .map(|literal| format!("{literal:?}"))
        .collect::<Vec<_>>()
        .join(", ");
    Some(format!(
        "the step starts each String from the {} string literals of the model (scenario \
         values included), not from every string: {literals}",
        model.string_literals.len()
    ))
}
