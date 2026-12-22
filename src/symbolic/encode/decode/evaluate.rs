use super::*;

pub(in crate::symbolic::encode) type Evaluate<'e> =
    dyn FnMut(&[String]) -> Result<Vec<String>, String> + 'e;

pub(in crate::symbolic::encode) fn holds_array(ty: &ValueType, model: &core::Model) -> bool {
    holds_array_in(ty, model, &mut Vec::new())
}

fn holds_array_in(ty: &ValueType, model: &core::Model, visiting: &mut Vec<SymbolId>) -> bool {
    match ty {
        ValueType::Set(_) | ValueType::Map(..) | ValueType::List(_) => true,
        ValueType::Tuple(elements) => elements
            .iter()
            .any(|element| holds_array_in(element, model, visiting)),
        ValueType::Record(owner) => {
            if visiting.contains(owner) {
                return false;
            }
            visiting.push(*owner);
            let holds = model.records[owner].constructors.iter().any(|(_, fields)| {
                fields
                    .iter()
                    .any(|(_, field)| holds_array_in(field, model, visiting))
            });
            visiting.pop();
            holds
        }
        _ => false,
    }
}

fn evaluate_terms(evaluate: &mut Evaluate<'_>, terms: &[String]) -> Result<Vec<String>, String> {
    if terms.is_empty() {
        return Ok(Vec::new());
    }
    let values = evaluate(terms)?;
    if values.len() != terms.len() {
        return Err(format!(
            "Z3 gave {} values for {} terms",
            values.len(),
            terms.len()
        ));
    }
    Ok(values)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::symbolic::encode) fn decode_trace_value(
    evaluate: &mut Evaluate<'_>,
    place: &str,
    term: &str,
    known: Option<&str>,
    ty: &ValueType,
    fixed_keys: Option<&[String]>,
    model: &core::Model,
    list_bound: usize,
) -> Result<trace::Value, String> {
    let mut solver_error = false;
    let value = if fixed_keys.is_some() || holds_array(ty, model) {
        let mut tracked = |terms: &[String]| evaluate(terms).inspect_err(|_| solver_error = true);
        decode_term(&mut tracked, term, known, ty, fixed_keys, model, list_bound)
    } else {
        known
            .ok_or_else(|| format!("Z3 model omitted value for {term}"))
            .and_then(|value| decode_value(value, ty, model, list_bound))
    };
    if solver_error {
        return value;
    }
    value.map_err(|error| format!("{place}: {error}"))
}

pub(in crate::symbolic::encode) fn decode_term(
    evaluate: &mut Evaluate<'_>,
    term: &str,
    known: Option<&str>,
    ty: &ValueType,
    fixed_keys: Option<&[String]>,
    model: &core::Model,
    list_bound: usize,
) -> Result<trace::Value, String> {
    let text = |evaluate: &mut Evaluate<'_>| -> Result<trace::Value, String> {
        if let Some(value) = known {
            return decode_value(value, ty, model, list_bound);
        }
        let [value] = <[String; 1]>::try_from(evaluate_terms(evaluate, &[term.to_owned()])?)
            .map_err(|_| "Z3 gave no value".to_owned())?;
        decode_value(&value, ty, model, list_bound)
    };
    match ty {
        ValueType::Set(element) => {
            let Some(universe) =
                finite_smt_values(element, model, &mut Vec::new(), MAX_FINITE_DOMAIN)
            else {
                return text(evaluate);
            };
            let present = memberships(evaluate, term, &universe, "set")?;
            let mut values = universe
                .iter()
                .zip(present)
                .filter(|(_, present)| *present)
                .map(|(value, _)| decode_value(value, element, model, list_bound))
                .collect::<Result<Vec<_>, _>>()?;
            values.sort();
            Ok(trace::Value::Set(values))
        }
        ValueType::Map(key_ty, value_ty) => {
            let keys = match fixed_keys {
                Some(keys) => keys.to_vec(),
                None => {
                    match finite_smt_values(key_ty, model, &mut Vec::new(), MAX_FINITE_DOMAIN) {
                        Some(keys) => keys,
                        None => return text(evaluate),
                    }
                }
            };
            let domain = format!("({} {term})", map_domain_selector(key_ty, value_ty));
            let present = memberships(evaluate, &domain, &keys, "map")?;
            let keys = keys
                .into_iter()
                .zip(present)
                .filter_map(|(key, present)| present.then_some(key))
                .collect::<Vec<_>>();
            let values_array = format!("({} {term})", map_values_selector(key_ty, value_ty));
            let items = keys
                .iter()
                .map(|key| (format!("(select {values_array} {key})"), value_ty.as_ref()))
                .collect::<Vec<_>>();
            let values = decode_terms(evaluate, &items, model, list_bound)?;
            let mut entries = keys
                .iter()
                .zip(values)
                .map(|(key, value)| Ok((decode_value(key, key_ty, model, list_bound)?, value)))
                .collect::<Result<Vec<_>, String>>()?;
            entries.sort();
            Ok(trace::Value::Map(entries))
        }
        ValueType::List(element) => {
            let length_term = format!("({} {term})", list_length_selector(element));
            let [length] = <[String; 1]>::try_from(evaluate_terms(evaluate, &[length_term])?)
                .map_err(|_| "Z3 gave no list length".to_owned())?;
            let length = usize::try_from(parse_integer(&length)?)
                .map_err(|_| format!("invalid list length from Z3: {length}"))?;
            if length > list_bound {
                return Err(format!(
                    "Z3 model list length {length} exceeds computed symbolic capacity {list_bound}"
                ));
            }
            let values_array = format!("({} {term})", list_values_selector(element));
            let items = (0..length)
                .map(|index| (format!("(select {values_array} {index})"), element.as_ref()))
                .collect::<Vec<_>>();
            Ok(trace::Value::List(decode_terms(
                evaluate, &items, model, list_bound,
            )?))
        }
        ValueType::Tuple(elements) if holds_array(ty, model) => {
            let items = elements
                .iter()
                .enumerate()
                .map(|(position, element)| {
                    (
                        format!("({} {term})", tuple_selector(ty, position)),
                        element,
                    )
                })
                .collect::<Vec<_>>();
            Ok(trace::Value::Tuple(decode_terms(
                evaluate, &items, model, list_bound,
            )?))
        }
        ValueType::Record(owner) if holds_array(ty, model) => {
            let record = &model.records[owner];
            let testers = record
                .constructors
                .keys()
                .map(|constructor| {
                    format!(
                        "((_ is {}) {term})",
                        record_constructor(*owner, constructor)
                    )
                })
                .collect::<Vec<_>>();
            let tested = evaluate_terms(evaluate, &testers)?;
            let mut chosen = record
                .constructors
                .iter()
                .zip(&tested)
                .filter(|(_, value)| value.as_str() == "true")
                .map(|(constructor, _)| constructor);
            let (Some((constructor, fields)), None) = (chosen.next(), chosen.next()) else {
                return Err(format!(
                    "Z3 model gives no one constructor of a record: {}",
                    tested.join(" ")
                ));
            };
            let items = fields
                .iter()
                .map(|(field, field_ty)| {
                    (
                        format!("({} {term})", record_selector(*owner, constructor, field)),
                        field_ty,
                    )
                })
                .collect::<Vec<_>>();
            let values = decode_terms(evaluate, &items, model, list_bound)?;
            Ok(trace::Value::Record(
                constructor.clone(),
                fields
                    .iter()
                    .map(|(field, _)| field.clone())
                    .zip(values)
                    .collect(),
            ))
        }
        _ => text(evaluate),
    }
}

fn memberships(
    evaluate: &mut Evaluate<'_>,
    array: &str,
    keys: &[String],
    kind: &str,
) -> Result<Vec<bool>, String> {
    let terms = keys
        .iter()
        .map(|key| format!("(select {array} {key})"))
        .collect::<Vec<_>>();
    evaluate_terms(evaluate, &terms)?
        .into_iter()
        .map(|value| match value.as_str() {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => Err(format!(
                "non-Boolean {kind} membership in Z3 model: {value}"
            )),
        })
        .collect()
}

fn decode_terms(
    evaluate: &mut Evaluate<'_>,
    items: &[(String, &ValueType)],
    model: &core::Model,
    list_bound: usize,
) -> Result<Vec<trace::Value>, String> {
    let plain = items
        .iter()
        .filter(|(_, ty)| !holds_array(ty, model))
        .map(|(term, _)| term.clone())
        .collect::<Vec<_>>();
    let mut plain = evaluate_terms(evaluate, &plain)?.into_iter();
    items
        .iter()
        .map(|(term, ty)| {
            if holds_array(ty, model) {
                decode_term(evaluate, term, None, ty, None, model, list_bound)
            } else {
                let value = plain.next().ok_or("Z3 gave too few values")?;
                decode_value(&value, ty, model, list_bound)
            }
        })
        .collect()
}
