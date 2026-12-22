use super::*;

pub(super) fn finite_smt_values(
    ty: &ValueType,
    model: &core::Model,
    visiting: &mut Vec<SymbolId>,
    limit: usize,
) -> Option<Vec<String>> {
    finite_smt_values_memo(
        ty,
        model,
        visiting,
        limit,
        &mut std::collections::BTreeMap::new(),
    )
}

fn finite_smt_values_memo(
    ty: &ValueType,
    model: &core::Model,
    visiting: &mut Vec<SymbolId>,
    limit: usize,
    memo: &mut std::collections::BTreeMap<(ValueType, Vec<SymbolId>, usize), Option<Vec<String>>>,
) -> Option<Vec<String>> {
    let key = (ty.clone(), visiting.clone(), limit);
    if let Some(value) = memo.get(&key) {
        return value.clone();
    }
    let result = (|| {
        fn products(choices: &[Vec<String>], limit: usize) -> Option<Vec<Vec<String>>> {
            let mut output = vec![Vec::new()];
            for choices in choices {
                if output.len().checked_mul(choices.len())? > limit {
                    return None;
                }
                let mut next = Vec::with_capacity(output.len() * choices.len());
                for prefix in output {
                    for value in choices {
                        let mut row = prefix.clone();
                        row.push(value.clone());
                        next.push(row);
                    }
                }
                output = next;
            }
            Some(output)
        }

        match ty {
            ValueType::Bool => Some(vec!["false".into(), "true".into()]),
            ValueType::Enum(owner) => {
                let DefinitionKind::Enum(variants) = model
                    .definitions
                    .iter()
                    .find(|definition| definition.symbol == *owner)
                    .map(|definition| &definition.kind)?
                else {
                    return None;
                };
                (variants.len() <= limit).then(|| {
                    variants
                        .iter()
                        .map(|variant| enum_value(*owner, variant))
                        .collect()
                })
            }
            ValueType::Tuple(elements) => {
                let choices = elements
                    .iter()
                    .map(|element| finite_smt_values_memo(element, model, visiting, limit, memo))
                    .collect::<Option<Vec<_>>>()?;
                Some(
                    products(&choices, limit)?
                        .into_iter()
                        .map(|values| format!("({} {})", tuple_constructor(ty), values.join(" ")))
                        .collect(),
                )
            }
            ValueType::Record(owner) => {
                if visiting.contains(owner) {
                    return None;
                }
                visiting.push(*owner);
                let mut values = Vec::new();
                for (constructor, fields) in &model.records[owner].constructors {
                    let choices = fields
                        .iter()
                        .map(|(_, field)| {
                            finite_smt_values_memo(field, model, visiting, limit, memo)
                        })
                        .collect::<Option<Vec<_>>>()?;
                    for fields in products(&choices, limit.checked_sub(values.len())?)? {
                        let constructor = record_constructor(*owner, constructor);
                        values.push(if fields.is_empty() {
                            constructor
                        } else {
                            format!("({constructor} {})", fields.join(" "))
                        });
                    }
                }
                visiting.pop();
                Some(values)
            }
            _ => None,
        }
    })();
    memo.insert(key, result.clone());
    result
}
