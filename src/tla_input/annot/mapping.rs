use super::super::Refusal;
use super::super::cfg::{Constant, Value};
use super::check::Scope;
use super::{AType, Ctor, Form, Mapping, Payload, TypeDecl, error};
use std::collections::BTreeSet;

type R<T> = Result<T, Refusal>;

#[derive(Clone, PartialEq)]
enum Kind {
    Plain(String),
    Models(String, BTreeSet<String>),
}

impl Kind {
    fn meets(&self, other: &Kind) -> bool {
        match (self, other) {
            (Kind::Plain(a), Kind::Plain(b)) => a == b,
            (Kind::Models(_, a), Kind::Models(_, b)) => !a.is_disjoint(b),
            _ => false,
        }
    }

    fn text(&self) -> String {
        match self {
            Kind::Plain(text) => text.clone(),
            Kind::Models(name, _) => format!("model values of {name}"),
        }
    }
}

pub(super) fn mapping(decl: &TypeDecl) -> R<Mapping> {
    if let Some(mapping) = &decl.mapping {
        return Ok(mapping.clone());
    }
    if decl
        .ctors
        .iter()
        .all(|ctor| matches!(ctor.payload, Payload::Fields(_)))
    {
        return Ok(Mapping::Tag("type".into()));
    }
    if decl
        .ctors
        .iter()
        .all(|ctor| !matches!(ctor.payload, Payload::Fields(_)))
    {
        return Ok(Mapping::Kind);
    }
    Err(error(
        &decl.at,
        format!(
            "the type {} has constructors with named fields and constructors without them. Write the mapping: by tag F, by fields, by position or by kind.",
            decl.name
        ),
    ))
}

pub(super) fn check(decl: &TypeDecl, scope: &Scope) -> R<()> {
    let ctors = &decl.ctors;
    for (index, ctor) in ctors.iter().enumerate() {
        let Payload::None = ctor.payload else {
            continue;
        };
        let value = fieldless_value(ctor);
        if let Some(first) = ctors[..index]
            .iter()
            .find(|known| matches!(known.payload, Payload::None) && fieldless_value(known) == value)
        {
            return Err(error(
                &ctor.at,
                format!(
                    "{} and {} both stand for the TLA+ value {value}.",
                    first.name, ctor.name
                ),
            ));
        }
    }
    let with_fields: Vec<(&Ctor, &Vec<(String, AType)>)> = ctors
        .iter()
        .filter_map(|ctor| match &ctor.payload {
            Payload::Fields(fields) => Some((ctor, fields)),
            _ => None,
        })
        .collect();
    match mapping(decl)? {
        Mapping::Tag(field) => {
            let tags: Vec<(&Ctor, String)> = with_fields
                .iter()
                .map(|(ctor, _)| {
                    let tag = ctor
                        .value
                        .clone()
                        .unwrap_or_else(|| format!("\"{}\"", ctor.name));
                    (*ctor, tag)
                })
                .collect();
            claim(&tags, |a, b, tag| {
                format!("{a} and {b} both have the tag {tag} in the field {field}.")
            })
        }
        Mapping::Fields => {
            let sets: Vec<(&Ctor, String)> = with_fields
                .iter()
                .map(|(ctor, fields)| {
                    let names: BTreeSet<&str> =
                        fields.iter().map(|(name, _)| name.as_str()).collect();
                    (*ctor, names.into_iter().collect::<Vec<_>>().join(", "))
                })
                .collect();
            claim(&sets, |a, b, names| {
                format!(
                    "{a} and {b} both have the fields {names}. \"by fields\" needs a different field set for each constructor."
                )
            })
        }
        Mapping::Position => {
            let lengths: Vec<(&Ctor, String)> = ctors
                .iter()
                .filter_map(|ctor| match &ctor.payload {
                    Payload::Fields(fields) => Some((ctor, fields.len().to_string())),
                    Payload::One(AType {
                        form: Form::Tuple(items),
                        ..
                    }) => Some((ctor, items.len().to_string())),
                    _ => None,
                })
                .collect();
            claim(&lengths, |a, b, length| {
                format!(
                    "{a} and {b} both have {length} positions. \"by position\" needs a different length for each constructor."
                )
            })
        }
        Mapping::Kind => {
            let mut kinds: Vec<(&Ctor, &AType, Kind)> = Vec::new();
            for ctor in ctors {
                let Payload::One(ty) = &ctor.payload else {
                    continue;
                };
                let Some(kind) = kind_of(ty, scope) else {
                    continue;
                };
                if let Some((first, first_ty, known)) =
                    kinds.iter().find(|(_, _, known)| known.meets(&kind))
                {
                    return Err(error(
                        &ctor.at,
                        format!(
                            "{}({first_ty}) and {}({ty}) both hold {}. \"by kind\" needs one constructor for each kind.",
                            first.name,
                            ctor.name,
                            known.text()
                        ),
                    ));
                }
                kinds.push((ctor, ty, kind));
            }
            Ok(())
        }
    }
}

fn claim(items: &[(&Ctor, String)], text: impl Fn(&str, &str, &str) -> String) -> R<()> {
    for (index, (ctor, key)) in items.iter().enumerate() {
        if let Some((first, _)) = items[..index].iter().find(|(_, known)| known == key) {
            return Err(error(&ctor.at, text(&first.name, &ctor.name, key)));
        }
    }
    Ok(())
}

fn fieldless_value(ctor: &Ctor) -> String {
    ctor.value.clone().unwrap_or_else(|| ctor.name.clone())
}

fn kind_of(ty: &AType, scope: &Scope) -> Option<Kind> {
    let plain = |text: &str| Some(Kind::Plain(text.into()));
    match &ty.form {
        Form::Int | Form::Range(..) => plain("integers"),
        Form::Bool => plain("Booleans"),
        Form::Str => plain("strings"),
        Form::Set(_) => plain("sets"),
        Form::Map(..) | Form::Fn(..) => plain("functions"),
        Form::List(_) => plain("sequences"),
        Form::Tuple(items) => plain(&format!("tuples of length {}", items.len())),
        Form::Record(fields) => {
            let names: BTreeSet<&str> = fields.iter().map(|(name, _)| name.as_str()).collect();
            plain(&format!(
                "records with the fields {}",
                names.into_iter().collect::<Vec<_>>().join(", ")
            ))
        }
        Form::Option(_) => None,
        Form::Name(name, args) if args.is_empty() => {
            let value = scope
                .model
                .cfg
                .constants
                .iter()
                .find_map(|constant| match constant {
                    Constant::Value(known, value, _) if known == name => Some(value),
                    _ => None,
                })?;
            let Value::Set(items) = value else {
                return None;
            };
            if items.is_empty() {
                return None;
            }
            if items.iter().all(|item| matches!(item, Value::Int(_))) {
                return plain("integers");
            }
            if items.iter().all(|item| matches!(item, Value::Str(_))) {
                return plain("strings");
            }
            let models: Option<BTreeSet<String>> = items
                .iter()
                .map(|item| match item {
                    Value::Model(model) => Some(model.clone()),
                    _ => None,
                })
                .collect();
            models.map(|models| Kind::Models(name.clone(), models))
        }
        Form::Name(..) => None,
    }
}
