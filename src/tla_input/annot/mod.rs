mod apply;
mod check;
mod collect;
mod decl;
mod lex;
mod mapping;
mod measure;
mod parse;
#[cfg(test)]
mod tests;

pub(super) use measure::measures;
pub use parse::{parse_comment, parse_entry};

use super::ast::Module;
use super::lexer::Token;
use super::load::Model;
use super::{Place, Refusal};
use std::{fmt, path::Path};

pub(super) fn module_annotations(
    file: &str,
    tokens: &[Token],
    module: &Module,
    folder: &Path,
) -> Result<Vec<Declared>, Refusal> {
    let comments = collect::collect_comments(file, tokens, module)?;
    let entries = collect::read_types_file(folder, module)?;
    collect::merge(comments, entries)
}

pub(super) fn check_model(model: &Model) -> Result<(), Refusal> {
    let mut types = Vec::new();
    let mut enums = Vec::new();
    for item in &model.declared {
        match (&item.target, &item.annotation) {
            (_, Annotation::TypeDecl(decl)) => types.push(decl.name.clone()),
            (Target::Constant(_), Annotation::Type(ty)) => {
                if let Form::Set(inner) = &ty.form
                    && let Form::Name(name, args) = &inner.form
                {
                    let known = model.defs.contains_key(name)
                        || model.constants.iter().any(|(c, _, _)| c == name);
                    if args.is_empty() && !known {
                        enums.push(name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    let scope = check::Scope {
        model,
        types,
        enums,
    };
    check::check(&model.declared, &scope)?;
    super::cast::check_types(model, |ty| check::ty_names(ty, &scope, &[]))
}

#[derive(Clone, Debug)]
pub struct AType {
    pub form: Form,
    pub at: Place,
}

#[derive(Clone, Debug)]
pub enum Form {
    Int,
    Bool,
    Str,
    Set(Box<AType>),
    List(Box<AType>),
    Map(Box<AType>, Box<AType>),
    Option(Box<AType>),
    Fn(Vec<AType>, Box<AType>),
    Tuple(Vec<AType>),
    Record(Vec<(String, AType)>),
    Range(Bound, Bound),
    Name(String, Vec<AType>),
}

#[derive(Clone, Debug)]
pub enum Bound {
    Int(i64),
    Name(String, Place),
    Op(char, Box<Bound>, Box<Bound>),
}

#[derive(Clone, Debug)]
pub struct Signature {
    pub params: Vec<(Option<String>, AType)>,
    pub result: Option<AType>,
}

#[derive(Clone, Debug)]
pub enum Payload {
    None,
    Fields(Vec<(String, AType)>),
    One(AType),
}

#[derive(Clone, Debug)]
pub struct Ctor {
    pub name: String,
    pub payload: Payload,
    pub value: Option<String>,
    pub at: Place,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mapping {
    Tag(String),
    Fields,
    Position,
    Kind,
}

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: String,
    pub params: Vec<String>,
    pub ctors: Vec<Ctor>,
    pub mapping: Option<Mapping>,
    pub at: Place,
}

#[derive(Clone, Debug)]
pub enum Annotation {
    Type(AType),
    Signature(Signature),
    TypeDecl(TypeDecl),
    None(Option<String>),
    Decreases(String, Place),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    Variable(String),
    Constant(String),
    Operator(String),
    Module,
}

#[derive(Clone, Debug)]
pub struct Declared {
    pub target: Target,
    pub annotation: Annotation,
    pub at: Place,
}

pub(super) fn error(at: &Place, message: impl Into<String>) -> Refusal {
    Refusal::annotation(at.clone(), &message.into())
}

impl fmt::Display for AType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |items: &[AType]| {
            items
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        };
        match &self.form {
            Form::Int => write!(f, "Int"),
            Form::Bool => write!(f, "Bool"),
            Form::Str => write!(f, "String"),
            Form::Set(inner) => write!(f, "Set({inner})"),
            Form::List(inner) => write!(f, "List({inner})"),
            Form::Map(key, value) => write!(f, "Map({key}, {value})"),
            Form::Option(inner) => write!(f, "Option({inner})"),
            Form::Fn(params, result) => write!(f, "fn({}) -> {result}", list(params)),
            Form::Tuple(items) => write!(f, "({})", list(items)),
            Form::Record(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(name, ty)| format!("{name}: {ty}"))
                    .collect();
                write!(f, "[{}]", fields.join(", "))
            }
            Form::Range(low, high) => write!(f, "{low}..{high}"),
            Form::Name(name, args) if args.is_empty() => write!(f, "{name}"),
            Form::Name(name, args) => write!(f, "{name}({})", list(args)),
        }
    }
}

impl fmt::Display for Bound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Bound::Int(value) => write!(f, "{value}"),
            Bound::Name(name, _) => write!(f, "{name}"),
            Bound::Op(op, left, right) => {
                let side = |bound: &Bound| match bound {
                    Bound::Op(..) => format!("({bound})"),
                    _ => bound.to_string(),
                };
                write!(f, "{}{op}{}", side(left), side(right))
            }
        }
    }
}

impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let params: Vec<String> = self
            .params
            .iter()
            .map(|(name, ty)| match name {
                Some(name) => format!("{name}: {ty}"),
                None => ty.to_string(),
            })
            .collect();
        write!(f, "({})", params.join(", "))?;
        match &self.result {
            Some(result) => write!(f, " -> {result}"),
            None => Ok(()),
        }
    }
}

impl fmt::Display for TypeDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "type {}", self.name)?;
        if !self.params.is_empty() {
            write!(f, "({})", self.params.join(", "))?;
        }
        let ctors: Vec<String> = self
            .ctors
            .iter()
            .map(|ctor| {
                let payload = match &ctor.payload {
                    Payload::None => String::new(),
                    Payload::One(ty) => format!("({ty})"),
                    Payload::Fields(fields) => format!(
                        "({})",
                        fields
                            .iter()
                            .map(|(name, ty)| format!("{name}: {ty}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                };
                let value = ctor
                    .value
                    .as_ref()
                    .map(|value| format!(" as {value}"))
                    .unwrap_or_default();
                format!("{}{payload}{value}", ctor.name)
            })
            .collect();
        write!(f, " = {}", ctors.join(" | "))?;
        match &self.mapping {
            None => Ok(()),
            Some(Mapping::Tag(field)) => write!(f, " by tag {field}"),
            Some(Mapping::Fields) => write!(f, " by fields"),
            Some(Mapping::Position) => write!(f, " by position"),
            Some(Mapping::Kind) => write!(f, " by kind"),
        }
    }
}

impl fmt::Display for Annotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Annotation::Type(ty) => write!(f, "{ty}"),
            Annotation::Signature(signature) => write!(f, "{signature}"),
            Annotation::TypeDecl(decl) => write!(f, "{decl}"),
            Annotation::None(Some(name)) => write!(f, "none {name}"),
            Annotation::None(None) => write!(f, "none"),
            Annotation::Decreases(text, _) => write!(f, "decreases {text}"),
        }
    }
}
