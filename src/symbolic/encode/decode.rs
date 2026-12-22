mod evaluate;
#[cfg(test)]
mod evaluate_tests;
mod finite_values;
#[cfg(test)]
mod key_tests;
mod model_tree;
mod model_values;
use super::*;
#[cfg(test)]
use evaluate::decode_term;
pub(super) use evaluate::{Evaluate, decode_trace_value};
use finite_values::*;
use model_tree::*;
use model_values::*;

pub(super) fn decode_value(
    value: &str,
    ty: &ValueType,
    model: &core::Model,
    list_bound: usize,
) -> Result<trace::Value, String> {
    decode_input(Input::Text(value), ty, model, list_bound)
}

fn decode_input(
    value: Input<'_>,
    ty: &ValueType,
    model: &core::Model,
    list_bound: usize,
) -> Result<trace::Value, String> {
    match ty {
        ValueType::Int => Ok(trace::Value::Int(smt_decimal(&value.text())?)),
        ValueType::Bool => match value.text().as_ref() {
            "true" => Ok(trace::Value::Bool(true)),
            "false" => Ok(trace::Value::Bool(false)),
            _ => Err(format!("invalid Boolean in Z3 model: {value}")),
        },
        ValueType::Enum(owner) => {
            let DefinitionKind::Enum(variants) = model
                .definitions
                .iter()
                .find(|definition| definition.symbol == *owner)
                .map(|definition| &definition.kind)
                .ok_or("enum definition is missing")?
            else {
                unreachable!()
            };
            variants
                .iter()
                .find(|variant| enum_value(*owner, variant) == value.text())
                .cloned()
                .map(trace::Value::Atom)
                .ok_or_else(|| format!("unknown enum constructor in Z3 model: {value}"))
        }
        ValueType::Record(owner) => {
            let (constructor, values) = datatype_parts(&value)?;
            let record = &model.records[owner];
            let (source_constructor, fields) = record
                .constructors
                .iter()
                .find(|(source, _)| record_constructor(*owner, source) == constructor)
                .ok_or_else(|| format!("unknown record constructor in Z3 model: {constructor}"))?;
            if fields.len() != values.len() {
                return Err(format!(
                    "record constructor {source_constructor} has {} fields in Z3 model, expected {}",
                    values.len(),
                    fields.len()
                ));
            }
            Ok(trace::Value::Record(
                source_constructor.clone(),
                fields
                    .iter()
                    .zip(values)
                    .map(|((field, ty), value)| {
                        Ok((
                            field.clone(),
                            decode_input(Input::Tree(&value), ty, model, list_bound)?,
                        ))
                    })
                    .collect::<Result<_, String>>()?,
            ))
        }
        ValueType::Tuple(elements) => {
            let (constructor, values) = datatype_parts(&value)?;
            if constructor != tuple_constructor(ty) || values.len() != elements.len() {
                return Err(format!("invalid tuple value from Z3: {value}"));
            }
            Ok(trace::Value::Tuple(
                elements
                    .iter()
                    .zip(values)
                    .map(|(ty, value)| decode_input(Input::Tree(&value), ty, model, list_bound))
                    .collect::<Result<_, _>>()?,
            ))
        }
        ValueType::Set(element) => {
            let array = value.expanded()?;
            let members = if let Some(universe) =
                finite_smt_values(element, model, &mut Vec::new(), MAX_FINITE_DOMAIN)
            {
                let lookup = ArrayLookup::new(&array);
                universe
                    .into_iter()
                    .filter_map(|value| match lookup.value(&value) {
                        Ok(present) if model_atom_is(&present, "true") => Some(Ok(value)),
                        Ok(present) if model_atom_is(&present, "false") => None,
                        Ok(present) => Some(Err(format!(
                            "non-Boolean set membership in Z3 model: {}",
                            render(&present)
                        ))),
                        Err(error) => Some(Err(error)),
                    })
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                let mut entries = BTreeMap::new();
                let default = collect_array(&array, &mut entries)?;
                if default {
                    return Err("cannot decode a co-finite symbolic set trace".into());
                }
                entries
                    .into_iter()
                    .filter_map(|(value, present)| present.then_some(value))
                    .collect()
            };
            let mut values = members
                .into_iter()
                .map(|value| decode_value(&value, element, model, list_bound))
                .collect::<Result<Vec<_>, _>>()?;
            values.sort();
            Ok(trace::Value::Set(values))
        }
        ValueType::Map(key_ty, value_ty) => {
            let (constructor, values) = datatype_parts(&value)?;
            if constructor != map_constructor(key_ty, value_ty) || values.len() != 3 {
                return Err(format!("invalid map value from Z3: {value}"));
            }
            let value_array = values[0].clone();
            let domain_array = values[1].clone();
            let finite_keys = finite_smt_values(key_ty, model, &mut Vec::new(), MAX_FINITE_DOMAIN);
            let keys = if let Some(keys) = finite_keys {
                let lookup = ArrayLookup::new(&domain_array);
                keys.into_iter()
                    .filter_map(|key| match lookup.value(&key) {
                        Ok(present) if model_atom_is(&present, "true") => Some(Ok(key)),
                        Ok(present) if model_atom_is(&present, "false") => None,
                        Ok(present) => Some(Err(format!(
                            "non-Boolean map membership in Z3 model: {}",
                            render(&present)
                        ))),
                        Err(error) => Some(Err(error)),
                    })
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                let (domain_default, domain_entries) = array_entries(&domain_array)?;
                if domain_default != "false" {
                    return Err("cannot decode a co-finite symbolic map trace".into());
                }
                domain_entries
                    .into_iter()
                    .filter_map(|(key, present)| (present == "true").then_some(key))
                    .collect()
            };
            let lookup = ArrayLookup::new(&value_array);
            let mut entries = keys
                .into_iter()
                .map(|key| {
                    let value = lookup.value(&key)?;
                    Ok((
                        decode_value(&key, key_ty, model, list_bound)?,
                        decode_input(Input::Tree(&value), value_ty, model, list_bound)?,
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            entries.sort();
            Ok(trace::Value::Map(entries))
        }
        ValueType::List(element) => {
            let (constructor, values) = datatype_parts(&value)?;
            if constructor != list_constructor(element) || values.len() != 2 {
                return Err(format!("invalid list value from Z3: {value}"));
            }
            let length = parse_integer(&render(&values[1]))?;
            let length = usize::try_from(length)
                .map_err(|_| format!("invalid list length from Z3: {}", render(&values[1])))?;
            if length > list_bound {
                return Err(format!(
                    "Z3 model list length {length} exceeds computed symbolic capacity {list_bound}"
                ));
            }
            let array = values[0].clone();
            let lookup = ArrayLookup::new(&array);
            Ok(trace::Value::List(
                (0..length)
                    .map(|index| {
                        decode_input(
                            Input::Tree(&lookup.value(&index.to_string())?),
                            element,
                            model,
                            list_bound,
                        )
                    })
                    .collect::<Result<_, _>>()?,
            ))
        }
        _ => Err(format!("cannot decode symbolic value of type {ty:?}")),
    }
}
