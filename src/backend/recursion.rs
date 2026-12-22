use super::core::{
    Binary, Builtin, DefinitionKind, ExprId, ExprKind, Literal, Model, Refinement, StructuralKind,
    SymbolId, Unary, ValueType,
};
use std::collections::{BTreeMap, BTreeSet};

#[cfg(test)]
mod bound_tests;
mod callbacks;
mod evaluator;
pub(crate) use callbacks::changed_function_argument;
pub use callbacks::{TLC_CANNOT_CHECK, tlc_refusal};
use evaluator::Evaluator;

pub(super) fn apalache_bounds(
    model: &Model,
    list_bounds: &super::list_bounds::Bounds,
    heap_mb: usize,
) -> crate::ast::Result<BTreeMap<SymbolId, usize>> {
    let bounds = bounds(model, list_bounds).map_err(|(function, reason)| {
        model.function_contracts[&function]
            .declaration
            .error(format!(
                "recursive function '{}' is not supported on the Apalache engine yet: {reason}",
                model.symbol(function).source_name
            ))
    })?;
    let limit = if heap_mb < 1536 { 64 } else { 100 };
    if let Some((&function, &bound)) = bounds.iter().find(|(_, bound)| **bound > limit) {
        let name = &model.symbol(function).source_name;
        return Err(model.function_contracts[&function].declaration.error(format!(
            "Apalache recursion unroll depth for '{name}' is {bound}; the limit is {limit} with a {heap_mb} MiB Apalache heap. Use --engine native or reduce the starting bound."
        )));
    }
    Ok(bounds)
}

pub(crate) fn bounds(
    model: &Model,
    list_bounds: &super::list_bounds::Bounds,
) -> Result<BTreeMap<SymbolId, usize>, (SymbolId, String)> {
    let mut output = BTreeMap::new();
    let mut evaluator = Evaluator::new(model);
    for (function, contract) in &model.function_contracts {
        if !contract.recursive {
            continue;
        }
        if !evaluator.called.contains(function) {
            continue;
        }
        let recursive = model
            .recursive_calls
            .values()
            .find(|call| call.function == *function)
            .expect("recursive contract has a recursive call");
        let bound = if let Some(measure) = contract.decreases {
            evaluator.external_measure_bound(*function, measure).ok_or_else(|| {
                (
                    *function,
                    "the largest starting value of its decreases measure is not fixed by a range, constant, scenario value, or call-site value".into(),
                )
            })?
        } else {
            let parameter = recursive.parameter.expect("structural recursive parameter");
            match recursive.kind.expect("structural recursion kind") {
                StructuralKind::List => evaluator.external_list_bound(*function, parameter, list_bounds)
                    .ok_or_else(|| {
                        (
                            *function,
                            format!(
                                "the longest starting length of shrinking list parameter '{}' is not fixed by the model",
                                model.symbol(parameter).source_name
                            ),
                        )
                    })?,
                StructuralKind::Set => {
                    let ValueType::Set(element) = model.symbol(parameter).ty.as_ref().unwrap() else {
                        unreachable!("set structural parameter")
                    };
                    let refinement = match model.refinements.get(&parameter) {
                        Some(Refinement::Set(element)) => Some(element.as_ref()),
                        _ => None,
                    };
                    evaluator.finite_type_size(element, refinement).ok_or_else(|| {
                        (
                            *function,
                            format!(
                                "the shrinking set parameter '{}' has element type {}, whose size is not fixed by the model",
                                model.symbol(parameter).source_name,
                                model.show_type(element)
                            ),
                        )
                    })?
                }
                StructuralKind::Natural => evaluator.parameter_upper_bound(parameter).or_else(|| {
                    evaluator.external_parameter_bound(*function, parameter)
                }).ok_or_else(|| {
                    (
                        *function,
                        format!(
                            "the largest starting value of shrinking parameter '{}' is not fixed by a range, constant, scenario value, or call-site value",
                            model.symbol(parameter).source_name
                        ),
                    )
                })?,
            }
        };
        output.insert(*function, bound);
    }
    Ok(output)
}
