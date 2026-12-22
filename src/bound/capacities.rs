use super::*;
use crate::explore::Value;
use std::collections::BTreeMap;
pub(super) fn for_scenario(
    model: &Model,
    explorer: &Explorer<'_>,
    scenario: &str,
) -> BTreeMap<SymbolId, usize> {
    if !model.states.iter().any(|state| {
        crate::backend::list_bounds::type_contains_list(
            model,
            model
                .symbol(*state)
                .ty
                .as_ref()
                .expect("checked state type"),
            &mut BTreeSet::new(),
        )
    }) {
        return BTreeMap::new();
    }
    let mut model = model.clone();
    model.scenario_integer_min.clear();
    model.scenario_integer_max.clear();
    model.scenario_list_max.clear();
    model.scenario_set_max.clear();
    model.scenario_nested_list_max.clear();
    model.scenario_list_capacity = 0;
    let Ok(bindings) = explorer.bound_bindings(scenario) else {
        return BTreeMap::new();
    };
    for (symbol, value) in bindings {
        match &value {
            Value::Int(n) => {
                model.scenario_integer_min.insert(symbol, *n as i128);
                model.scenario_integer_max.insert(symbol, *n as i128);
            }
            Value::List(values) => {
                model.scenario_list_max.insert(symbol, values.len());
            }
            Value::Set(values) => {
                model.scenario_set_max.insert(symbol, values.len());
            }
            _ => {}
        }
        let nested = nested_capacity(&value);
        model.scenario_nested_list_max.insert(symbol, nested);
        model.scenario_list_capacity = model.scenario_list_capacity.max(nested);
    }
    crate::backend::list_bounds::finite_capacities(&model).unwrap_or_default()
}
fn nested_capacity(value: &Value) -> usize {
    match value {
        Value::List(values) => values
            .iter()
            .map(nested_capacity)
            .max()
            .unwrap_or(0)
            .max(values.len()),
        Value::Record(_, values) | Value::Message(_, _, values) | Value::Tuple(values) => {
            values.iter().map(nested_capacity).max().unwrap_or(0)
        }
        Value::Set(values) => values.iter().map(nested_capacity).max().unwrap_or(0),
        Value::Map(values) => values
            .iter()
            .map(|(k, v)| nested_capacity(k).max(nested_capacity(v)))
            .max()
            .unwrap_or(0),
        _ => 0,
    }
}
