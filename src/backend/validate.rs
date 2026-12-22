use super::{core::*, tla};
use crate::ast;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

fn fits_type(
    template: &ValueType,
    concrete: &ValueType,
    variables: &mut BTreeMap<usize, ValueType>,
) -> bool {
    fits_type_memo(
        template,
        concrete,
        variables,
        &mut std::collections::BTreeMap::new(),
    )
}

fn fits_type_memo(
    template: &ValueType,
    concrete: &ValueType,
    variables: &mut BTreeMap<usize, ValueType>,
    memo: &mut std::collections::BTreeMap<(ValueType, ValueType), bool>,
) -> bool {
    let key = (template.clone(), concrete.clone());
    if let Some(value) = memo.get(&key) {
        return *value;
    }
    let result = match (template, concrete) {
        (ValueType::Variable(id), concrete) => {
            variables.entry(*id).or_insert_with(|| concrete.clone()) == concrete
        }
        (ValueType::Int, ValueType::Int)
        | (ValueType::Bool, ValueType::Bool)
        | (ValueType::String, ValueType::String) => true,
        (ValueType::Enum(left), ValueType::Enum(right))
        | (ValueType::Record(left), ValueType::Record(right)) => left == right,
        (ValueType::Set(left), ValueType::Set(right))
        | (ValueType::List(left), ValueType::List(right)) => {
            fits_type_memo(left, right, variables, memo)
        }
        (ValueType::Map(left_key, left_value), ValueType::Map(right_key, right_value)) => {
            fits_type_memo(left_key, right_key, variables, memo)
                && fits_type_memo(left_value, right_value, variables, memo)
        }
        (ValueType::Tuple(left), ValueType::Tuple(right)) if left.len() == right.len() => left
            .iter()
            .zip(right.iter())
            .all(|(left, right)| fits_type_memo(left, right, variables, memo)),
        (
            ValueType::Function(left_args, left_result),
            ValueType::Function(right_args, right_result),
        ) if left_args.len() == right_args.len() => {
            left_args
                .iter()
                .zip(right_args.iter())
                .all(|(left, right)| fits_type_memo(left, right, variables, memo))
                && fits_type_memo(left_result, right_result, variables, memo)
        }
        _ => false,
    };
    memo.insert(key, result);
    result
}

fn type_variables(ty: &ValueType, output: &mut BTreeSet<usize>) {
    ty.any(|node| {
        if let ValueType::Variable(id) = node {
            output.insert(*id);
        }
        false
    });
}

mod source;
pub use source::source;
mod writes;
use writes::writes;
mod incoming;
pub use incoming::incoming;
