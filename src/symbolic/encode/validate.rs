use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn validate_state_types(&self) -> Result<(), String> {
        validate_model_types(self.model)
    }
}

pub(crate) fn validate_model_types(model: &core::Model) -> Result<(), String> {
    for (owner, record) in &model.records {
        for fields in record.constructors.values() {
            if let Some((field, ty)) = fields
                .iter()
                .find(|(_, ty)| !supported_type(model, ty, &mut Vec::new()))
            {
                return Err(located(
                    &model.symbol(*owner).origin,
                    &format!(
                        "not supported on --engine symbolic yet: field {field} has type {ty:?}"
                    ),
                ));
            }
        }
    }
    for symbol in &model.symbols {
        if let Some(ty) = &symbol.ty
            && !(symbol.kind == SymbolKind::Local
                && (super::specialize::contains_variable(ty)
                    || matches!(ty, ValueType::Function(..))))
            && !supported_type(model, ty, &mut Vec::new())
        {
            return Err(located(
                &symbol.origin,
                &format!(
                    "not supported on --engine symbolic yet: {} has type {ty:?}",
                    symbol.source_name
                ),
            ));
        }
        if let Some(signature) = &symbol.signature
            && !super::specialize::contains_variable(&signature.result)
            && !supported_type(model, &signature.result, &mut Vec::new())
        {
            return Err(located(
                &symbol.origin,
                &format!(
                    "not supported on --engine symbolic yet: {} returns {:?}",
                    symbol.source_name, signature.result
                ),
            ));
        }
    }
    for parameter in &model.parameters {
        let symbol = model.symbol(*parameter);
        let ty = symbol.ty.as_ref().expect("parameter type");
        if !supported_type(model, ty, &mut Vec::new()) {
            return Err(located(
                &symbol.origin,
                &format!(
                    "not supported on --engine symbolic yet: parameter {} has type {ty:?}",
                    symbol.source_name
                ),
            ));
        }
    }
    for state in &model.states {
        let symbol = model.symbol(*state);
        let ty = symbol.ty.as_ref().expect("state has type");
        match ty {
            ValueType::Bool
            | ValueType::Int
            | ValueType::Enum(_)
            | ValueType::Record(_)
            | ValueType::Tuple(_)
            | ValueType::Set(_)
            | ValueType::List(_)
                if supported_type(model, ty, &mut Vec::new()) => {}
            ValueType::Map(key, value) if smt_value_type(key) && smt_value_type(value) => {}
            _ => {
                return Err(located(
                    &symbol.origin,
                    &format!(
                        "not supported on --engine symbolic yet: state {} has type {ty:?}",
                        symbol.source_name
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn supported_type(model: &core::Model, ty: &ValueType, visiting: &mut Vec<SymbolId>) -> bool {
    supported_type_memo(model, ty, visiting, &mut std::collections::BTreeMap::new())
}

fn supported_type_memo(
    model: &core::Model,
    ty: &ValueType,
    visiting: &mut Vec<SymbolId>,
    memo: &mut std::collections::BTreeMap<(ValueType, Vec<SymbolId>), bool>,
) -> bool {
    let key = (ty.clone(), visiting.clone());
    if let Some(value) = memo.get(&key) {
        return *value;
    }
    let result = (|| match ty {
        ValueType::Int | ValueType::Bool | ValueType::Enum(_) => true,
        ValueType::Record(owner) => {
            if visiting.contains(owner) {
                return true;
            }
            visiting.push(*owner);
            let supported = model.records[owner]
                .constructors
                .values()
                .flatten()
                .all(|(_, ty)| supported_type_memo(model, ty, visiting, memo));
            visiting.pop();
            supported
        }
        ValueType::Set(value) | ValueType::List(value) => {
            supported_type_memo(model, value, visiting, memo)
        }
        ValueType::Map(key, value) => {
            supported_type_memo(model, key, visiting, memo)
                && supported_type_memo(model, value, visiting, memo)
        }
        ValueType::Tuple(values) => values
            .iter()
            .all(|value| supported_type_memo(model, value, visiting, memo)),
        ValueType::Variable(_) | ValueType::String | ValueType::Function(..) => false,
    })();
    memo.insert(key, result);
    result
}
