use super::*;

pub(crate) fn type_contains_list(
    model: &Model,
    ty: &ValueType,
    seen: &mut BTreeSet<SymbolId>,
) -> bool {
    type_contains_list_memo(model, ty, seen, &mut std::collections::BTreeMap::new())
}

fn type_contains_list_memo(
    model: &Model,
    ty: &ValueType,
    seen: &mut BTreeSet<SymbolId>,
    memo: &mut std::collections::BTreeMap<(ValueType, BTreeSet<SymbolId>), bool>,
) -> bool {
    let key = (ty.clone(), seen.clone());
    if let Some(value) = memo.get(&key) {
        return *value;
    }
    let result = match ty {
        ValueType::List(_) => true,
        ValueType::Set(element) => type_contains_list_memo(model, element, seen, memo),
        ValueType::Map(key, value) => {
            type_contains_list_memo(model, key, seen, memo)
                || type_contains_list_memo(model, value, seen, memo)
        }
        ValueType::Tuple(values) => values
            .iter()
            .any(|value| type_contains_list_memo(model, value, seen, memo)),
        ValueType::Record(owner) if seen.insert(*owner) => model.records[owner]
            .constructors
            .values()
            .flatten()
            .any(|(_, value)| type_contains_list_memo(model, value, seen, memo)),
        ValueType::Function(arguments, result) => {
            arguments
                .iter()
                .any(|value| type_contains_list_memo(model, value, seen, memo))
                || type_contains_list_memo(model, result, seen, memo)
        }
        _ => false,
    };
    memo.insert(key, result);
    result
}

pub(crate) fn finite_type_size(
    model: &Model,
    ty: &ValueType,
    refinement: Option<&Refinement>,
) -> Option<usize> {
    finite_type_size_memo(
        model,
        ty,
        refinement,
        &mut std::collections::BTreeMap::new(),
    )
}

fn finite_type_size_memo(
    model: &Model,
    ty: &ValueType,
    refinement: Option<&Refinement>,
    memo: &mut std::collections::BTreeMap<(ValueType, Option<Refinement>), Option<usize>>,
) -> Option<usize> {
    let key = (ty.clone(), refinement.cloned());
    if let Some(value) = memo.get(&key) {
        return *value;
    }
    let result = (|| match (ty, refinement) {
        (ValueType::Int, Some(Refinement::Range { low, high, .. })) => {
            let low = literal_int(model, *low)?;
            let high = literal_int(model, *high)?;
            usize::try_from(high.checked_sub(low)?.checked_add(1)?).ok()
        }
        (ValueType::Bool, _) => Some(2),
        (ValueType::Enum(owner), _) => model.definitions.iter().find_map(|definition| {
            (definition.symbol == *owner)
                .then_some(&definition.kind)
                .and_then(|kind| match kind {
                    DefinitionKind::Enum(values) => Some(values.len()),
                    _ => None,
                })
        }),
        (ValueType::Tuple(values), Some(Refinement::Tuple(refinements))) => values
            .iter()
            .zip(refinements)
            .try_fold(1usize, |size, (value, refinement)| {
                size.checked_mul(finite_type_size_memo(model, value, Some(refinement), memo)?)
            }),
        (ValueType::Tuple(values), _) => values.iter().try_fold(1usize, |size, value| {
            size.checked_mul(finite_type_size_memo(model, value, None, memo)?)
        }),
        _ => None,
    })();
    memo.insert(key, result);
    result
}
