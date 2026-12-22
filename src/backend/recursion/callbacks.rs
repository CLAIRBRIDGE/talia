use super::super::core::{ExprId, ExprKind, Model, SymbolId, ValueType};

pub const TLC_CANNOT_CHECK: &str = "TLC cannot check this model";

pub(crate) fn changed_function_argument(model: &Model, function: SymbolId) -> Option<ExprId> {
    if !model
        .function_contracts
        .get(&function)
        .is_some_and(|contract| contract.recursive)
    {
        return None;
    }
    let signature = model.symbol(function).signature.as_ref()?;
    let callbacks = signature
        .parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| {
            matches!(model.symbol(**parameter).ty, Some(ValueType::Function(..)))
        })
        .collect::<Vec<_>>();
    if callbacks.is_empty() {
        return None;
    }
    model
        .recursive_calls
        .iter()
        .filter(|(_, recursive)| recursive.function == function)
        .map(|(call, _)| *call)
        .find(|call| {
            let ExprKind::Call(_, arguments) = &model.expression(*call).kind else {
                return true;
            };
            callbacks.iter().any(|(position, parameter)| {
                !arguments.get(*position).is_some_and(|argument| {
                    matches!(model.expression(*argument).kind,
                        ExprKind::Name(actual) if actual == **parameter)
                })
            })
        })
}

pub fn tlc_refusal(model: &Model) -> Option<String> {
    model.function_contracts.keys().find_map(|function| {
        let call = changed_function_argument(model, *function)?;
        let origin = &model.expression(call).origin;
        Some(format!(
            "{TLC_CANNOT_CHECK}: the recursive call of '{}' at {}:{} passes another function; TLA+ allows only data parameters for a RECURSIVE operator. Use --engine native.",
            model.symbol(*function).source_name,
            origin.file,
            origin.line
        ))
    })
}
