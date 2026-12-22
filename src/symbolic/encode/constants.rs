use super::*;
use std::sync::Arc;

pub(super) fn canonical_constant_set(
    element: Arc<ValueType>,
    mut values: Vec<Constant>,
) -> Constant {
    values.sort();
    values.dedup();
    Constant::Set(element, values)
}

pub(super) fn canonical_constant_map(
    key: Arc<ValueType>,
    value: Arc<ValueType>,
    entries: Vec<(Constant, Constant)>,
) -> Constant {
    let entries = entries.into_iter().collect::<BTreeMap<_, _>>();
    Constant::Map(key, value, entries.into_iter().collect())
}

pub(super) fn constant_with_type(value: Constant, ty: &ValueType) -> Constant {
    match (value, ty) {
        (Constant::Set(_, values), ValueType::Set(element)) => canonical_constant_set(
            element.clone(),
            values
                .into_iter()
                .map(|value| constant_with_type(value, element))
                .collect(),
        ),
        (Constant::List(_, values), ValueType::List(element)) => Constant::List(
            element.clone(),
            values
                .into_iter()
                .map(|value| constant_with_type(value, element))
                .collect(),
        ),
        (Constant::Tuple(values), ValueType::Tuple(elements)) => Constant::Tuple(
            values
                .into_iter()
                .zip(elements.iter())
                .map(|(value, ty)| constant_with_type(value, ty))
                .collect(),
        ),
        (Constant::Map(_, _, entries), ValueType::Map(key, value)) => canonical_constant_map(
            key.clone(),
            value.clone(),
            entries
                .into_iter()
                .map(|(entry_key, entry_value)| {
                    (
                        constant_with_type(entry_key, key),
                        constant_with_type(entry_value, value),
                    )
                })
                .collect(),
        ),
        (value, _) => value,
    }
}

pub(super) fn constant_term(value: &Constant, model: &core::Model) -> Result<String, String> {
    Ok(match value {
        Constant::Int(value) => decimal_to_smt(value),
        Constant::Bool(value) => value.to_string(),
        Constant::Enum(owner, variant) => enum_value(*owner, variant),
        Constant::Record(owner, constructor, fields) => {
            let constructor = record_constructor(*owner, constructor);
            if fields.is_empty() {
                constructor
            } else {
                format!(
                    "({constructor} {})",
                    fields
                        .iter()
                        .map(|(_, value)| constant_term(value, model))
                        .collect::<Result<Vec<_>, _>>()?
                        .join(" ")
                )
            }
        }
        Constant::Tuple(values) => {
            let ty = constant_type(value);
            format!(
                "({} {})",
                tuple_constructor(&ty),
                values
                    .iter()
                    .map(|value| constant_term(value, model))
                    .collect::<Result<Vec<_>, _>>()?
                    .join(" ")
            )
        }
        Constant::Set(element, values) => {
            let mut set = format!(
                "((as const (Array {} Bool)) false)",
                sort(element).expect("validated symbolic set element type")
            );
            for value in values {
                set = format!("(store {set} {} true)", constant_term(value, model)?);
            }
            set
        }
        Constant::List(element, values) => list_term_from_text(
            element,
            &values
                .iter()
                .map(|value| constant_term(value, model))
                .collect::<Result<Vec<_>, _>>()?,
            &default_value(element, model)?,
        ),
        Constant::Map(key, value, entries) => {
            let fallback = default_value(value, model)?;
            let mut values_array = format!(
                "((as const (Array {} {})) {fallback})",
                sort(key).expect("validated map key"),
                sort(value).expect("validated map value")
            );
            let mut domain = format!(
                "((as const (Array {} Bool)) false)",
                sort(key).expect("validated map key")
            );
            let mut unique = BTreeSet::new();
            for (key, value) in entries {
                values_array = format!(
                    "(store {values_array} {} {})",
                    constant_term(key, model)?,
                    constant_term(value, model)?
                );
                domain = format!("(store {domain} {} true)", constant_term(key, model)?);
                unique.insert(key);
            }
            format!(
                "({} {values_array} {domain} {})",
                map_constructor(key, value),
                unique.len()
            )
        }
    })
}

pub(super) fn decimal_order(left: &str, right: &str) -> Ordering {
    let (left_negative, left_digits) = left
        .strip_prefix('-')
        .map_or((false, left), |digits| (true, digits));
    let (right_negative, right_digits) = right
        .strip_prefix('-')
        .map_or((false, right), |digits| (true, digits));
    match (left_negative, right_negative) {
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => left_digits
            .len()
            .cmp(&right_digits.len())
            .then_with(|| left_digits.cmp(right_digits)),
        (true, true) => right_digits
            .len()
            .cmp(&left_digits.len())
            .then_with(|| right_digits.cmp(left_digits)),
    }
}

#[cfg(test)]
pub(super) fn constant_sequence_order(
    left: &[Constant],
    right: &[Constant],
    model: &core::Model,
) -> Ordering {
    left.len().cmp(&right.len()).then_with(|| {
        left.iter()
            .zip(right)
            .map(|(left, right)| constant_pick_order(left, right, model))
            .find(|ordering| ordering.is_ne())
            .unwrap_or(Ordering::Equal)
    })
}

#[cfg(test)]
pub(super) fn constant_pick_order(
    left: &Constant,
    right: &Constant,
    model: &core::Model,
) -> Ordering {
    match (left, right) {
        (Constant::Int(left), Constant::Int(right)) => decimal_order(left, right),
        (Constant::Bool(left), Constant::Bool(right)) => left.cmp(right),
        (Constant::Enum(owner, left), Constant::Enum(other, right)) if owner == other => {
            let variants = model
                .definitions
                .iter()
                .find(|definition| definition.symbol == *owner)
                .and_then(|definition| match &definition.kind {
                    DefinitionKind::Enum(variants) => Some(variants),
                    _ => None,
                });
            variants.map_or_else(
                || left.cmp(right),
                |variants| {
                    variants
                        .iter()
                        .position(|variant| variant == left)
                        .cmp(&variants.iter().position(|variant| variant == right))
                },
            )
        }
        (Constant::Tuple(left), Constant::Tuple(right))
        | (Constant::List(_, left), Constant::List(_, right)) => {
            constant_sequence_order(left, right, model)
        }
        (Constant::Set(_, left), Constant::Set(_, right)) => {
            let mut left = left.clone();
            let mut right = right.clone();
            left.sort_by(|left, right| constant_pick_order(left, right, model));
            right.sort_by(|left, right| constant_pick_order(left, right, model));
            constant_sequence_order(&left, &right, model)
        }
        (
            Constant::Record(owner, left_constructor, left),
            Constant::Record(other, right_constructor, right),
        ) if owner == other => left_constructor.cmp(right_constructor).then_with(|| {
            let left = left
                .iter()
                .map(|(_, value)| value.clone())
                .collect::<Vec<_>>();
            let right = right
                .iter()
                .map(|(_, value)| value.clone())
                .collect::<Vec<_>>();
            constant_sequence_order(&left, &right, model)
        }),
        (Constant::Map(_, _, left), Constant::Map(_, _, right)) => {
            let mut left = left.clone();
            let mut right = right.clone();
            let entry_order =
                |(left_key, left_value): &(Constant, Constant),
                 (right_key, right_value): &(Constant, Constant)| {
                    constant_pick_order(left_key, right_key, model)
                        .then_with(|| constant_pick_order(left_value, right_value, model))
                };
            left.sort_by(entry_order);
            right.sort_by(entry_order);
            left.len().cmp(&right.len()).then_with(|| {
                left.iter()
                    .zip(&right)
                    .map(|(left, right)| entry_order(left, right))
                    .find(|ordering| ordering.is_ne())
                    .unwrap_or(Ordering::Equal)
            })
        }
        _ => Ordering::Equal,
    }
}

pub(super) fn constant_type(value: &Constant) -> ValueType {
    match value {
        Constant::Int(_) => ValueType::Int,
        Constant::Bool(_) => ValueType::Bool,
        Constant::Enum(owner, _) => ValueType::Enum(*owner),
        Constant::Record(owner, _, _) => ValueType::Record(*owner),
        Constant::Tuple(values) => ValueType::tuple(values.iter().map(constant_type).collect()),
        Constant::Set(element, _) => ValueType::Set(element.clone()),
        Constant::List(element, _) => ValueType::List(element.clone()),
        Constant::Map(key, value, _) => ValueType::Map(key.clone(), value.clone()),
    }
}
