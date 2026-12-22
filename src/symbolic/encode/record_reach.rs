use super::*;
use crate::backend::core;

pub(super) fn recursive_field_equal(
    model: &core::Model,
    owner: SymbolId,
    field_ty: &ValueType,
    left: &str,
    right: &str,
) -> Result<String, String> {
    if model.type_reaches(field_ty, |part| {
        matches!(part, ValueType::List(_) | ValueType::Map(..))
    }) {
        return Err(format!(
            "not supported on the symbolic engine (Z3) yet: equality of the record {}, which contains itself and holds a list or a map",
            model.symbol(owner).source_name
        ));
    }
    Ok(format!("(= {left} {right})"))
}
