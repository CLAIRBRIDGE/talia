use super::core::{self, Refinement as R, SymbolId, ValueType};
use crate::ast;

pub use crate::artifact::APALACHE_INDUCTIVE_REFUSAL as REFUSAL;

#[derive(Clone, Debug)]
pub(crate) enum Generator {
    Element(ValueSet, ValueType),
    Map {
        keys: ValueSet,
        values: ValueSet,
        ty: ValueType,
    },
    FixedMap {
        domain: core::ExprId,
        values: ValueSet,
    },
    Tuple(Vec<Generator>, ValueType),
    Record {
        fields: Vec<(String, Generator)>,
    },
    Variants {
        owner: SymbolId,
        constructors: Vec<(String, Vec<(String, Generator)>)>,
    },
}

#[derive(Clone, Debug)]
pub(crate) enum ValueSet {
    Int,
    Bool,
    Range {
        low: core::ExprId,
        high: core::ExprId,
    },
    Enum(SymbolId),
    Strings(Vec<String>),
    Subsets(Box<ValueSet>),
    Tuples(Vec<(ValueSet, ValueType)>, ValueType),
    Records {
        fields: Vec<(String, ValueSet)>,
    },
    Variants {
        owner: SymbolId,
        constructors: Vec<(String, Vec<(String, ValueSet, ValueType)>)>,
    },
}

pub(crate) fn state_generator(model: &core::Model, state: SymbolId) -> Result<Generator, String> {
    let symbol = model.symbol(state);
    let ty = symbol.ty.clone().expect("state type");
    let refinement = model.refinements.get(&state).cloned().unwrap_or_default();
    if let Some((_, domain)) = model.fixed_domains.iter().find(|(id, _)| *id == state) {
        let ValueType::Map(_, value) = &ty else {
            unreachable!("a fixed-domain state is a map")
        };
        let value_refinement = match &refinement {
            R::Map(_, value) => value.as_ref().clone(),
            _ => R::None,
        };
        let values = value_set(model, value, &value_refinement, true, &mut Vec::new())?;
        return Ok(Generator::FixedMap {
            domain: *domain,
            values,
        });
    }
    generator(model, &ty, &refinement, &mut Vec::new())
}

pub(crate) const UNRANGED_INT: &str = "an Int with no range inside a Set, a tuple, a record, a \
     message or a Map key is an infinite set that Apalache cannot range over";
pub(crate) const NESTED_MAP: &str = "a Map inside a Set, a tuple, a record or a message of a \
     set, or as a Map key or value, has no set of values that Apalache accepts (Apalache \
     refuses UNION {[D -> V] : D \\in SUBSET K})";
pub(crate) const NO_STRING_LITERAL: &str =
    "the model has no string literal, so a String has no value to start from";
pub(crate) const Z3_POINTER: &str = "; --engine symbolic --inductive refuses none of the \
     types of this model (it can still refuse an expression)";
pub(crate) const NO_POINTER: &str = "; this version of Talia has no inductive check of this model";

pub(crate) fn refusal(model: &core::Model) -> Option<ast::Diagnostic> {
    let refused = model
        .states
        .iter()
        .filter_map(|state| Some((*state, state_generator(model, *state).err()?)))
        .collect::<Vec<_>>();
    let (state, reason) = refused.first()?;
    let pointer = if whole_model::z3_checks(model, refused.iter().map(|(_, reason)| reason)) {
        Z3_POINTER
    } else {
        NO_POINTER
    };
    let symbol = model.symbol(*state);
    let ty = symbol.ty.as_ref().expect("state type");
    let refinement = model.refinements.get(state).cloned().unwrap_or_default();
    Some(symbol.origin.error(format!(
        "{REFUSAL}: the state {} has the type {}, and {reason}{pointer}",
        symbol.source_name,
        type_text(model, ty, &refinement)
    )))
}

mod whole_model;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) use whole_model::string_start_note;
pub(crate) use whole_model::{holds_string, string_closure_states};

fn generator(
    model: &core::Model,
    ty: &ValueType,
    refinement: &R,
    visiting: &mut Vec<SymbolId>,
) -> Result<Generator, String> {
    match ty {
        ValueType::Int
        | ValueType::Bool
        | ValueType::String
        | ValueType::Enum(_)
        | ValueType::Set(_) => Ok(Generator::Element(
            value_set(model, ty, refinement, true, visiting)?,
            ty.clone(),
        )),
        ValueType::Map(key, value) => {
            let (key_refinement, value_refinement) = match refinement {
                R::Map(key, value) => (key.as_ref().clone(), value.as_ref().clone()),
                _ => (R::None, R::None),
            };
            Ok(Generator::Map {
                keys: value_set(model, key, &key_refinement, false, visiting)?,
                values: value_set(model, value, &value_refinement, true, visiting)?,
                ty: ty.clone(),
            })
        }
        ValueType::Tuple(types) => {
            let refinements = tuple_refinements(refinement, types.len());
            let elements = types
                .iter()
                .zip(&refinements)
                .map(|(ty, refinement)| generator(model, ty, refinement, visiting))
                .collect::<Result<_, _>>()?;
            Ok(Generator::Tuple(elements, ty.clone()))
        }
        ValueType::Record(owner) => {
            if visiting.contains(owner) {
                return Err(format!(
                    "the type {} contains itself",
                    model.symbol(*owner).source_name
                ));
            }
            visiting.push(*owner);
            let result = constructors(model, *owner, refinement)
                .into_iter()
                .map(|(constructor, fields)| {
                    let fields = fields
                        .into_iter()
                        .map(|(field, ty, refinement)| {
                            Ok((field, generator(model, &ty, &refinement, visiting)?))
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    Ok((constructor, fields))
                })
                .collect::<Result<Vec<_>, String>>();
            visiting.pop();
            let mut constructors = result?;
            if model.records[owner].is_message() {
                Ok(Generator::Variants {
                    owner: *owner,
                    constructors,
                })
            } else {
                let (_, fields) = constructors.pop().expect("a record has one constructor");
                Ok(Generator::Record { fields })
            }
        }
        _ => Err(no_value_set(model, ty)),
    }
}

fn value_set(
    model: &core::Model,
    ty: &ValueType,
    refinement: &R,
    infinite: bool,
    visiting: &mut Vec<SymbolId>,
) -> Result<ValueSet, String> {
    match (ty, refinement) {
        (ValueType::Int, R::Range { low, high, .. }) => Ok(ValueSet::Range {
            low: *low,
            high: *high,
        }),
        (ValueType::Int, _) if infinite => Ok(ValueSet::Int),
        (ValueType::Int, _) => Err(UNRANGED_INT.into()),
        (ValueType::Bool, _) => Ok(ValueSet::Bool),
        (ValueType::String, _) if model.string_literals.is_empty() => Err(NO_STRING_LITERAL.into()),
        (ValueType::String, _) => Ok(ValueSet::Strings(
            model.string_literals.iter().cloned().collect(),
        )),
        (ValueType::Enum(owner), _) => Ok(ValueSet::Enum(*owner)),
        (ValueType::Set(element), _) => {
            let refinement = match refinement {
                R::Set(element) => element.as_ref().clone(),
                _ => R::None,
            };
            Ok(ValueSet::Subsets(Box::new(value_set(
                model,
                element,
                &refinement,
                false,
                visiting,
            )?)))
        }
        (ValueType::Tuple(types), _) => {
            let refinements = tuple_refinements(refinement, types.len());
            let elements = types
                .iter()
                .zip(&refinements)
                .map(|(ty, refinement)| {
                    Ok((
                        value_set(model, ty, refinement, false, visiting)?,
                        ty.clone(),
                    ))
                })
                .collect::<Result<_, String>>()?;
            Ok(ValueSet::Tuples(elements, ty.clone()))
        }
        (ValueType::Record(owner), _) => {
            if visiting.contains(owner) {
                return Err(format!(
                    "the type {} contains itself",
                    model.symbol(*owner).source_name
                ));
            }
            visiting.push(*owner);
            let result = constructors(model, *owner, refinement)
                .into_iter()
                .map(|(constructor, fields)| {
                    let fields = fields
                        .into_iter()
                        .map(|(field, ty, refinement)| {
                            let set = value_set(model, &ty, &refinement, false, visiting)?;
                            Ok((field, set, ty))
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    Ok((constructor, fields))
                })
                .collect::<Result<Vec<_>, String>>();
            visiting.pop();
            let mut constructors = result?;
            if model.records[owner].is_message() {
                Ok(ValueSet::Variants {
                    owner: *owner,
                    constructors,
                })
            } else {
                let (_, fields) = constructors.pop().expect("a record has one constructor");
                Ok(ValueSet::Records {
                    fields: fields
                        .into_iter()
                        .map(|(field, set, _)| (field, set))
                        .collect(),
                })
            }
        }
        (ValueType::Map(..), _) => Err(NESTED_MAP.into()),
        _ => Err(no_value_set(model, ty)),
    }
}

fn no_value_set(model: &core::Model, ty: &ValueType) -> String {
    match ty {
        ValueType::List(_) => {
            "a List has no declared longest length, so no start predicate gives every list".into()
        }
        _ => format!(
            "a value of {} has no start predicate",
            type_text(model, ty, &R::None)
        ),
    }
}

#[allow(clippy::type_complexity)]
fn constructors(
    model: &core::Model,
    owner: SymbolId,
    refinement: &R,
) -> Vec<(String, Vec<(String, ValueType, R)>)> {
    let record = &model.records[&owner];
    let refinements = match refinement {
        R::Constructors(constructors) => constructors,
        _ => &record.constructor_refinements,
    };
    let declared: Vec<(&String, &Vec<(String, ValueType)>)> = if record.is_message() {
        record.constructors.iter().collect()
    } else {
        vec![(&record.constructor, &record.fields)]
    };
    declared
        .into_iter()
        .map(|(constructor, fields)| {
            let ranges = refinements
                .get(constructor)
                .or((!record.is_message()).then_some(&record.field_refinements));
            let fields = fields
                .iter()
                .enumerate()
                .map(|(index, (field, ty))| {
                    let refinement = ranges
                        .and_then(|ranges| ranges.get(index))
                        .cloned()
                        .unwrap_or_default();
                    (field.clone(), ty.clone(), refinement)
                })
                .collect();
            (constructor.clone(), fields)
        })
        .collect()
}

fn tuple_refinements(refinement: &R, len: usize) -> Vec<R> {
    match refinement {
        R::Tuple(refinements) if refinements.len() == len => refinements.clone(),
        _ => vec![R::None; len],
    }
}

pub(crate) fn type_text(model: &core::Model, ty: &ValueType, refinement: &R) -> String {
    let bound = |expression: core::ExprId| match &model.expression(expression).kind {
        core::ExprKind::Literal(core::Literal::Int(value)) => value.clone(),
        core::ExprKind::Name(symbol) => model.symbol(*symbol).source_name.clone(),
        _ => "_".into(),
    };
    match (ty, refinement) {
        (ValueType::Int, R::Range { low, high, .. }) => {
            format!("{}..{}", bound(*low), bound(*high))
        }
        (ValueType::Int, _) => "Int".into(),
        (ValueType::Bool, _) => "Bool".into(),
        (ValueType::String, _) => "String".into(),
        (ValueType::Enum(owner) | ValueType::Record(owner), _) => {
            model.symbol(*owner).source_name.clone()
        }
        (ValueType::Set(element), R::Set(inner)) => {
            format!("Set({})", type_text(model, element, inner))
        }
        (ValueType::Set(element), _) => format!("Set({})", type_text(model, element, &R::None)),
        (ValueType::List(element), R::List(inner)) => {
            format!("List({})", type_text(model, element, inner))
        }
        (ValueType::List(element), _) => {
            format!("List({})", type_text(model, element, &R::None))
        }
        (ValueType::Map(key, value), _) => {
            let (key_refinement, value_refinement) = match refinement {
                R::Map(key, value) => (key.as_ref().clone(), value.as_ref().clone()),
                _ => (R::None, R::None),
            };
            format!(
                "Map({}, {})",
                type_text(model, key, &key_refinement),
                type_text(model, value, &value_refinement)
            )
        }
        (ValueType::Tuple(types), _) => format!(
            "({})",
            types
                .iter()
                .zip(tuple_refinements(refinement, types.len()))
                .map(|(ty, refinement)| type_text(model, ty, &refinement))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        (ValueType::Function(..), _) => "a function".into(),
        (ValueType::Variable(_), _) => "an inferred type".into(),
    }
}

#[cfg(test)]
mod tests;
