use super::super::Place;
use super::super::ast::{DefBody, Expr, Kind, PathStep};
use super::super::names::snake;
use super::super::scope::Global;
use super::super::types::{SHAPE, Ty};
use super::expr::string_literal;
use super::stmt::children;
use super::{Emitter, R};
use std::collections::{BTreeMap, BTreeSet};

pub fn shape<'a>(fields: impl Iterator<Item = &'a String>) -> String {
    let mut names: Vec<&str> = fields.map(String::as_str).collect();
    names.sort_unstable();
    string_literal(&names.join(","))
}

impl<'m> Emitter<'m> {
    pub(super) fn record_value(
        &self,
        ty: &Ty,
        given: Vec<(String, String)>,
        at: &Place,
    ) -> R<String> {
        let name = self.record_name(ty, at)?;
        let Ty::Record(fields) = ty else {
            return Ok(name);
        };
        if !fields.contains_key(SHAPE) {
            let parts: Vec<String> = given
                .into_iter()
                .map(|(field, text)| format!("{}: {text}", snake(&field)))
                .collect();
            return Ok(format!("{name}({})", parts.join(", ")));
        }
        let mut parts = Vec::new();
        for (field, field_ty) in fields {
            let text = if field == SHAPE {
                shape(given.iter().map(|(given, _)| given))
            } else if let Some((_, text)) = given.iter().find(|(given, _)| given == field) {
                text.clone()
            } else {
                self.default_value(field_ty, at)?
            };
            parts.push(format!("{}: {text}", snake(field)));
        }
        Ok(format!("{name}({})", parts.join(", ")))
    }

    pub(super) fn field_read(&self, ty: &Ty, field: &str, at: &Place) -> R<Option<String>> {
        let Ty::Record(fields) = self.inf.u.resolve(ty) else {
            return Ok(None);
        };
        if !fields.contains_key(SHAPE) {
            return Ok(None);
        }
        let resolved = Ty::Record(fields);
        let shapes: Vec<_> = self
            .inf
            .shapes
            .iter()
            .filter(|(shape_ty, _)| self.inf.u.resolve(shape_ty) == resolved)
            .map(|(_, names)| names)
            .collect();
        if shapes.iter().all(|names| names.contains(field)) {
            return Ok(None);
        }
        let mut having: Vec<String> = shapes
            .iter()
            .filter(|names| names.contains(field))
            .map(|names| shape(names.iter()))
            .collect();
        having.sort();
        having.dedup();
        if having.is_empty() {
            return Err(super::super::Refusal::unsupported(
                at.clone(),
                &format!("a read of the field {field}, which no record of this value has"),
            ));
        }
        Ok(Some(format!("{{{}}}", having.join(", "))))
    }

    pub(super) fn default_value(&self, ty: &Ty, at: &Place) -> R<String> {
        let ty = self.inf.u.resolve(ty);
        Ok(match &ty {
            Ty::Int => "0".into(),
            Ty::Bool => "False".into(),
            Ty::Str => "\"\"".into(),
            Ty::Enum(index) => {
                let member = self.inf.enums[*index].members.first().ok_or_else(|| {
                    super::super::Refusal::unsupported(at.clone(), "an enum without members")
                })?;
                let ctor = self.ctor[member].clone();
                let mut fillers = self.out.fillers.borrow_mut();
                if !fillers.iter().any(|(known, _)| *known == ctor) {
                    fillers.push((ctor.clone(), at.clone()));
                }
                ctor
            }
            Ty::Set(_) => "{}".into(),
            Ty::Opt(_) => "None".into(),
            Ty::Sum(index) => {
                let (ctor, payload) = self.inf.sums[*index].ctors[0].clone();
                match (&self.inf.sums[*index].tag, &payload) {
                    (_, Ty::Record(fields)) if fields.is_empty() => ctor,
                    (Some(_), Ty::Record(fields)) => {
                        let mut parts = Vec::new();
                        for (field, ty) in fields {
                            let value = self.default_value(ty, at)?;
                            parts.push(format!("{}: {value}", snake(field)));
                        }
                        format!("{ctor}({})", parts.join(", "))
                    }
                    _ => format!("{ctor}({})", self.default_value(&payload, at)?),
                }
            }
            Ty::Map(..) => "{:}".into(),
            Ty::Seq(_) => "[]".into(),
            Ty::Tuple(items) => {
                let items: R<Vec<String>> = items
                    .iter()
                    .map(|item| self.default_value(item, at))
                    .collect();
                format!("({})", items?.join(", "))
            }
            Ty::Record(fields) => {
                let mut given = Vec::new();
                for (field, field_ty) in fields {
                    if field != SHAPE {
                        given.push((field.clone(), self.default_value(field_ty, at)?));
                    }
                }
                self.record_value(&ty, given, at)?
            }
            Ty::Var(_) => {
                return Err(super::super::Refusal::unsupported(
                    at.clone(),
                    "a record field whose type inference cannot tell",
                ));
            }
        })
    }
}

pub(super) struct Literals {
    pub(super) shapes: Vec<BTreeMap<String, Option<BTreeSet<String>>>>,
    pub(super) changed: BTreeSet<String>,
}

impl Emitter<'_> {
    pub(super) fn record_literals(&self) -> Literals {
        let mut out = Literals {
            shapes: Vec::new(),
            changed: BTreeSet::new(),
        };
        let mut stack: Vec<&Expr> = Vec::new();
        for def in self.model.defs.values() {
            match &def.body {
                DefBody::Expr(body) | DefBody::Function(_, body) => stack.push(body),
                DefBody::Instance(_) => {}
            }
        }
        stack.extend(self.model.assumes.iter().map(|(_, e)| e));
        while let Some(e) = stack.pop() {
            match &e.kind {
                Kind::Record(fields) => out.shapes.push(
                    fields
                        .iter()
                        .map(|(field, value)| {
                            let tag = self.str_const(value, 0).map(|text| BTreeSet::from([text]));
                            (field.clone(), tag)
                        })
                        .collect(),
                ),
                Kind::RecordSet(fields) => out.shapes.push(
                    fields
                        .iter()
                        .map(|(field, set)| {
                            let tags = match &set.kind {
                                Kind::SetEnum(items) => items
                                    .iter()
                                    .map(|item| self.str_const(item, 0))
                                    .collect::<Option<BTreeSet<String>>>(),
                                _ => None,
                            };
                            (field.clone(), tags)
                        })
                        .collect(),
                ),
                Kind::Except(_, updates) => {
                    for (path, _) in updates {
                        for step in path {
                            match step {
                                PathStep::Field(field) => {
                                    out.changed.insert(field.clone());
                                }
                                PathStep::Index(keys) => {
                                    for key in keys {
                                        if let Some(text) = self.str_const(key, 0) {
                                            out.changed.insert(text);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            stack.extend(children(e));
        }
        out
    }
}

#[derive(Clone)]
pub(super) struct Fact {
    pub(super) name: String,
    pub(super) field: String,
    pub(super) tags: Vec<String>,
}

impl Emitter<'_> {
    pub(super) fn str_const(&self, e: &Expr, depth: usize) -> Option<String> {
        match &e.kind {
            Kind::Str(text) => Some(text.clone()),
            Kind::Name(name, args) if args.is_empty() && depth < 16 => {
                match self.model.global(name, &e.at) {
                    Ok(Global::Def(def)) if def.params.is_empty() => match &def.body {
                        DefBody::Expr(body) => self.str_const(body, depth + 1),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn facts_of(&self, e: &Expr) -> Vec<Fact> {
        match &e.kind {
            Kind::Junction(true, items) => {
                items.iter().flat_map(|item| self.facts_of(item)).collect()
            }
            Kind::Binary(op, a, b) if op == "=" => {
                match (
                    tag_read(a),
                    self.str_const(b, 0),
                    tag_read(b),
                    self.str_const(a, 0),
                ) {
                    (Some((name, field)), Some(text), _, _)
                    | (_, _, Some((name, field)), Some(text)) => {
                        vec![Fact {
                            name,
                            field,
                            tags: vec![text],
                        }]
                    }
                    _ => Vec::new(),
                }
            }
            Kind::Binary(op, a, b) if op == "\\in" => match (tag_read(a), &b.kind) {
                (Some((name, field)), Kind::SetEnum(items)) => {
                    let tags: Option<Vec<String>> =
                        items.iter().map(|item| self.str_const(item, 0)).collect();
                    tags.map(|tags| vec![Fact { name, field, tags }])
                        .unwrap_or_default()
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }
}

fn tag_read(e: &Expr) -> Option<(String, String)> {
    match &e.kind {
        Kind::Field(record, field) => match &record.kind {
            Kind::Name(name, args) if args.is_empty() => Some((name.clone(), field.clone())),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn collect_records(ty: &Ty, found: &mut Vec<Ty>) {
    match ty {
        Ty::Record(fields) => {
            for inner in fields.values() {
                collect_records(inner, found);
            }
            found.push(ty.clone());
        }
        Ty::Set(inner) | Ty::Seq(inner) | Ty::Opt(inner) => collect_records(inner, found),
        Ty::Map(key, value) => {
            collect_records(key, found);
            collect_records(value, found);
        }
        Ty::Tuple(items) => items.iter().for_each(|item| collect_records(item, found)),
        _ => {}
    }
}
