use super::super::annot::{Annotation, Payload as APayload, Target};
use super::super::ast::{DefBody, Kind};
use super::super::cfg::{Constant, Value};
use super::super::load::Model;
use super::super::{Place, Refusal};
use super::ty::STy;
use std::collections::BTreeMap;

type R<T> = Result<T, Refusal>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mapping {
    Kind,
    Tag(Option<String>),
    Position,
}

#[derive(Clone, Debug)]
pub enum Payload {
    Nil(usize),
    One(STy),
    Fields(Vec<(String, STy)>),
}

#[derive(Clone, Debug)]
pub struct CtorDecl {
    pub name: String,
    pub payload: Payload,
    pub tag: Option<String>,
}

#[derive(Clone, Debug)]
pub struct SumDecl {
    pub name: String,
    pub mapping: Mapping,
    pub ctors: Vec<CtorDecl>,
    pub at: Place,
}

impl SumDecl {
    pub fn value_ty(&self, ctor: usize) -> STy {
        match (&self.ctors[ctor].payload, &self.mapping) {
            (Payload::Nil(atom), _) => STy::Atom(*atom),
            (Payload::One(ty), _) => ty.clone(),
            (Payload::Fields(items), Mapping::Position) => {
                STy::Tuple(items.iter().map(|(_, ty)| ty.clone()).collect())
            }
            (Payload::Fields(fields), mapping) => {
                let mut record: BTreeMap<String, STy> = fields.iter().cloned().collect();
                if let Mapping::Tag(Some(tag)) = mapping {
                    record.insert(tag.clone(), STy::Str);
                }
                STy::Record(record)
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AtomValue {
    Model(String),
    EmptyTuple,
    Str(String),
    Other(String),
}

#[derive(Clone, Debug)]
pub struct AtomDecl {
    pub name: String,
    pub value: AtomValue,
    pub at: Place,
}

#[derive(Clone, Debug, Default)]
pub struct Tables {
    pub enums: Vec<(String, Vec<String>)>,
    pub lones: Vec<(String, String)>,
    pub atoms: Vec<AtomDecl>,
    pub sums: Vec<SumDecl>,
    pub consts: BTreeMap<String, STy>,
    pub vars: Vec<Option<(STy, Place)>>,
    pub sigs: BTreeMap<String, (Vec<Option<STy>>, Option<STy>, Place)>,
    pub none: Option<usize>,
    pub subst_refused: BTreeMap<String, String>,
}

pub fn tables(model: &Model) -> R<Tables> {
    let mut t = Tables {
        vars: vec![None; model.variables.len()],
        ..Tables::default()
    };
    t.read_enums(model);
    t.read_atoms(model)?;
    t.read_subst_enums(model);
    t.read_lones(model);
    t.read_consts(model);
    t.read_sums(model)?;
    for item in &model.declared {
        match (&item.target, &item.annotation) {
            (Target::Variable(name), Annotation::Type(aty)) => {
                let index = model
                    .variables
                    .iter()
                    .position(|(known, _)| known == name)
                    .expect("an annotated VARIABLE of the model");
                t.vars[index] = Some((t.aty(aty)?, item.at.clone()));
            }
            (Target::Operator(name), Annotation::Signature(sig)) => {
                let params = sig
                    .params
                    .iter()
                    .map(|(_, aty)| t.aty(aty).map(Some))
                    .collect::<R<Vec<_>>>()?;
                let result = sig.result.as_ref().map(|aty| t.aty(aty)).transpose()?;
                t.sigs
                    .insert(name.clone(), (params, result, item.at.clone()));
            }
            _ => {}
        }
    }
    Ok(t)
}

fn model_values(items: &[Value]) -> Option<Vec<String>> {
    (!items.is_empty())
        .then(|| {
            items
                .iter()
                .map(|item| match item {
                    Value::Model(name) => Some(name.clone()),
                    _ => None,
                })
                .collect::<Option<Vec<String>>>()
        })
        .flatten()
}

pub(super) use super::super::cfg::typed_model_value;

impl Tables {
    fn read_enums(&mut self, model: &Model) {
        for entry in &model.cfg.constants {
            let Constant::Value(name, Value::Set(items), _) = entry else {
                continue;
            };
            let Some(members) = model_values(items) else {
                continue;
            };
            match self
                .enums
                .iter()
                .position(|(_, known)| members.iter().any(|member| known.contains(member)))
            {
                Some(index) => {
                    for member in members {
                        if !self.enums[index].1.contains(&member) {
                            self.enums[index].1.push(member);
                        }
                    }
                }
                None => self.enums.push((name.clone(), members)),
            }
        }
    }

    fn read_subst_enums(&mut self, model: &Model) {
        for entry in &model.cfg.constants {
            let Constant::Replace(name, target, _) = entry else {
                continue;
            };
            match self.subst_members(model, target) {
                Ok(members) => {
                    let index = self.enums.len();
                    self.enums.push((name.clone(), members));
                    self.consts
                        .insert(name.clone(), STy::Set(Box::new(STy::Enum(index))));
                }
                Err(why) => {
                    self.subst_refused.insert(name.clone(), why);
                }
            }
        }
    }

    fn subst_members(&self, model: &Model, target: &str) -> Result<Vec<String>, String> {
        let body = match model.defs.get(target).map(|def| (&def.params, &def.body)) {
            Some((params, DefBody::Expr(body))) if params.is_empty() => body,
            _ => return Err(format!("{target} is not a definition with no parameter")),
        };
        let Kind::SetEnum(items) = &body.kind else {
            return Err(format!(
                "the body of {target} is not a set literal {{c1, ..}}"
            ));
        };
        if items.is_empty() {
            return Err(format!("the body of {target} is the empty set"));
        }
        let mut members = Vec::new();
        for item in items {
            let Kind::Name(constant, args) = &item.kind else {
                return Err(format!("{target} holds a value that is not a constant"));
            };
            let bound = model.cfg.constants.iter().find_map(|entry| match entry {
                Constant::Value(known, value, _) if known == constant && args.is_empty() => {
                    Some(value)
                }
                _ => None,
            });
            match bound {
                Some(Value::Model(value)) if value == constant => {}
                _ => {
                    return Err(format!(
                        "{target} holds {constant}, which the cfg does not bind to the model value {constant}"
                    ));
                }
            }
            if self
                .atoms
                .iter()
                .any(|atom| atom.value == AtomValue::Model(constant.clone()))
            {
                return Err(format!(
                    "{target} holds {constant}, the value of a `none` or of a fieldless constructor"
                ));
            }
            if self.enums.iter().any(|(_, known)| known.contains(constant)) {
                return Err(format!(
                    "{target} holds {constant}, which is also in a cfg set or in another such definition (not supported yet for a model that declares a sum)"
                ));
            }
            if !members.contains(constant) {
                members.push(constant.clone());
            }
        }
        Ok(members)
    }

    fn named_atoms(model: &Model) -> Vec<(String, Place)> {
        let mut names: Vec<(String, Place)> = Vec::new();
        let mut add = |name: &str, at: &Place| {
            if !names.iter().any(|(known, _)| known == name) {
                names.push((name.to_string(), at.clone()));
            }
        };
        for item in &model.declared {
            match (&item.target, &item.annotation) {
                (Target::Constant(name), Annotation::None(None)) => add(name, &item.at),
                (_, Annotation::None(Some(name))) => add(name, &item.at),
                (_, Annotation::TypeDecl(decl))
                    if !matches!(decl.mapping, Some(super::super::annot::Mapping::Tag(_))) =>
                {
                    for ctor in &decl.ctors {
                        if let (APayload::None, Some(value)) = (&ctor.payload, &ctor.value) {
                            add(value, &ctor.at);
                        }
                    }
                }
                _ => {}
            }
        }
        names
    }

    fn read_atoms(&mut self, model: &Model) -> R<()> {
        for (name, at) in Self::named_atoms(model) {
            let bound = model.cfg.constants.iter().find_map(|entry| match entry {
                Constant::Value(constant, value, _) if *constant == name => Some(value),
                _ => None,
            });
            let value = match (bound, model.defs.get(&name)) {
                (Some(Value::Model(value)), _) => {
                    if typed_model_value(value) {
                        return Err(Refusal::unsupported(
                            at,
                            &format!(
                                "none {name}: the model value {value} is a typed model value of TLC"
                            ),
                        ));
                    }
                    AtomValue::Model(value.clone())
                }
                (_, Some(def)) if def.params.is_empty() => match &def.body {
                    DefBody::Expr(body) => match &body.kind {
                        Kind::Tuple(items) if items.is_empty() => AtomValue::EmptyTuple,
                        Kind::Str(text) => AtomValue::Str(text.clone()),
                        _ => AtomValue::Other(name.clone()),
                    },
                    _ => AtomValue::Other(name.clone()),
                },
                _ if name == "<<>>" => AtomValue::EmptyTuple,
                _ if name.starts_with('"') => AtomValue::Str(name.trim_matches('"').to_string()),
                _ => AtomValue::Other(name.clone()),
            };
            self.atoms.push(AtomDecl { name, value, at });
        }
        let declared_nones: Vec<usize> = model
            .declared
            .iter()
            .filter_map(|item| match (&item.target, &item.annotation) {
                (Target::Constant(name), Annotation::None(None)) => Some(name.clone()),
                (_, Annotation::None(Some(name))) => Some(name.clone()),
                _ => None,
            })
            .filter_map(|name| self.atoms.iter().position(|atom| atom.name == name))
            .collect();
        self.none = match declared_nones.as_slice() {
            [] => None,
            [one, rest @ ..] if rest.iter().all(|other| other == one) => Some(*one),
            _ => {
                return Err(Refusal::unsupported(
                    self.atoms[declared_nones[1]].at.clone(),
                    "two none declarations in one model: the solver of declared sums takes one none for every Option type",
                ));
            }
        };
        Ok(())
    }

    fn read_lones(&mut self, model: &Model) {
        for entry in &model.cfg.constants {
            let Constant::Value(name, Value::Model(value), _) = entry else {
                continue;
            };
            let in_set = self
                .enums
                .iter()
                .any(|(_, members)| members.contains(value));
            let atom = self.atoms.iter().any(|atom| atom.name == *name);
            if !in_set && !atom {
                self.lones.push((name.clone(), value.clone()));
            }
        }
    }

    fn read_consts(&mut self, model: &Model) {
        for entry in &model.cfg.constants {
            let Constant::Value(name, value, _) = entry else {
                continue;
            };
            if let Some(ty) = self.value_ty(name, value) {
                self.consts.insert(name.clone(), ty);
            }
        }
    }

    fn value_ty(&self, name: &str, value: &Value) -> Option<STy> {
        Some(match value {
            Value::Int(_) => STy::Int,
            Value::Str(_) => STy::Str,
            Value::Bool(_) => STy::Bool,
            Value::Model(model_value) => {
                if let Some(atom) = self.atoms.iter().position(|atom| atom.name == name) {
                    return Some(STy::Atom(atom));
                }
                if let Some(lone) = self.lones.iter().position(|(constant, _)| constant == name) {
                    return Some(STy::Lone(lone));
                }
                return self
                    .enums
                    .iter()
                    .position(|(_, members)| members.contains(model_value))
                    .map(STy::Enum);
            }
            Value::Set(items) => {
                if let Some(members) = model_values(items) {
                    let index = self
                        .enums
                        .iter()
                        .position(|(_, known)| known.contains(&members[0]))?;
                    return Some(STy::Set(Box::new(STy::Enum(index))));
                }
                let element = match items.first() {
                    Some(first) => self.value_ty(name, first)?,
                    None => STy::Unknown,
                };
                STy::Set(Box::new(element))
            }
            Value::Tuple(items) => STy::Tuple(
                items
                    .iter()
                    .map(|item| self.value_ty(name, item))
                    .collect::<Option<_>>()?,
            ),
        })
    }
}
