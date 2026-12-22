use super::super::Refusal;
use super::super::ast::Def;
use super::super::load::Model;
use super::{AType, Annotation, Bound, Declared, Form, Payload, Target, TypeDecl, error};

type R<T> = Result<T, Refusal>;

const BUILT_IN: &[&str] = &[
    "Int", "Bool", "String", "Set", "List", "Map", "Option", "fn",
];

pub(super) struct Scope<'a> {
    pub model: &'a Model,
    pub types: Vec<String>,
    pub enums: Vec<String>,
}

impl Scope<'_> {
    fn is_constant(&self, name: &str) -> bool {
        self.model
            .constants
            .iter()
            .any(|(known, _, _)| known == name)
    }
    fn is_variable(&self, name: &str) -> bool {
        self.model.variables.iter().any(|(known, _)| known == name)
    }
    fn is_operator(&self, name: &str) -> bool {
        self.model.defs.contains_key(name)
    }
}

pub(super) fn closest<'a>(name: &str, names: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    let distance = |a: &str, b: &str| {
        let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
        let mut row: Vec<usize> = (0..=b.len()).collect();
        for i in 1..=a.len() {
            let mut previous = row[0];
            row[0] = i;
            for j in 1..=b.len() {
                let current = row[j];
                let cost = usize::from(a[i - 1] != b[j - 1]);
                row[j] = (row[j] + 1).min(row[j - 1] + 1).min(previous + cost);
                previous = current;
            }
        }
        row[b.len()]
    };
    names
        .map(|known| (distance(name, known), known))
        .filter(|(edits, known)| *edits <= 2 && *known != name)
        .min()
        .map(|(_, known)| known)
}

pub(super) fn check(declared: &[Declared], scope: &Scope) -> R<()> {
    for item in declared {
        match &item.annotation {
            Annotation::Type(ty) => ty_names(ty, scope, &[])?,
            Annotation::Signature(signature) => {
                for (_, ty) in &signature.params {
                    ty_names(ty, scope, &[])?;
                }
                if let Some(result) = &signature.result {
                    ty_names(result, scope, &[])?;
                }
            }
            Annotation::TypeDecl(decl) => decl_names(decl, scope)?,
            Annotation::None(_) | Annotation::Decreases(..) => {}
        }
    }
    Ok(())
}

fn decl_names(decl: &TypeDecl, scope: &Scope) -> R<()> {
    let name = &decl.name;
    if scope.is_constant(name) {
        return Err(error(
            &decl.at,
            format!("{name} is the CONSTANT {name}; a type declaration cannot have that name."),
        ));
    }
    if BUILT_IN.contains(&name.as_str()) {
        return Err(error(
            &decl.at,
            format!("{name} is a built-in type; a type declaration cannot have that name."),
        ));
    }
    for (index, ctor) in decl.ctors.iter().enumerate() {
        if decl.ctors[..index]
            .iter()
            .any(|known| known.name == ctor.name)
        {
            return Err(error(
                &ctor.at,
                format!(
                    "the type {name} has two constructors {}. Keep one.",
                    ctor.name
                ),
            ));
        }
        match &ctor.payload {
            Payload::None => {}
            Payload::One(ty) => ty_names(ty, scope, &decl.params)?,
            Payload::Fields(fields) => {
                for (_, ty) in fields {
                    ty_names(ty, scope, &decl.params)?;
                }
            }
        }
    }
    super::mapping::check(decl, scope)
}

pub(super) fn ty_names(ty: &AType, scope: &Scope, params: &[String]) -> R<()> {
    match &ty.form {
        Form::Int | Form::Bool | Form::Str => Ok(()),
        Form::Set(inner) | Form::List(inner) | Form::Option(inner) => {
            ty_names(inner, scope, params)
        }
        Form::Map(key, value) => {
            ty_names(key, scope, params)?;
            ty_names(value, scope, params)
        }
        Form::Fn(items, result) => {
            for item in items {
                ty_names(item, scope, params)?;
            }
            ty_names(result, scope, params)
        }
        Form::Tuple(items) => items
            .iter()
            .try_for_each(|item| ty_names(item, scope, params)),
        Form::Record(fields) => fields
            .iter()
            .try_for_each(|(_, item)| ty_names(item, scope, params)),
        Form::Range(low, high) => {
            bound_names(low, ty, scope)?;
            bound_names(high, ty, scope)
        }
        Form::Name(name, args) => {
            for arg in args {
                ty_names(arg, scope, params)?;
            }
            let known = params.contains(name)
                || scope.types.contains(name)
                || scope.enums.contains(name)
                || scope.is_constant(name)
                || scope.is_operator(name);
            if known {
                return Ok(());
            }
            if scope.is_variable(name) {
                return Err(error(
                    &ty.at,
                    format!(
                        "{name} is a VARIABLE. A type names a CONSTANT set, an operator or a declared type."
                    ),
                ));
            }
            let module = &scope.model.module;
            let hint = match closest(
                name,
                scope
                    .model
                    .constants
                    .iter()
                    .map(|(known, _, _)| known.as_str()),
            ) {
                Some(constant) => format!("{module}.tla has the CONSTANT {constant}."),
                None => format!("{module}.tla has no CONSTANT, operator or type {name}."),
            };
            Err(error(&ty.at, format!("unknown type {name}. {hint}")))
        }
    }
}

fn bound_names(bound: &Bound, range: &AType, scope: &Scope) -> R<()> {
    match bound {
        Bound::Int(_) => Ok(()),
        Bound::Op(_, left, right) => {
            bound_names(left, range, scope)?;
            bound_names(right, range, scope)
        }
        Bound::Name(name, _) if scope.is_constant(name) => Ok(()),
        Bound::Name(name, at) => {
            let what = if scope.is_variable(name) {
                format!("the VARIABLE {name}")
            } else if scope.is_operator(name) {
                format!("the operator {name}")
            } else {
                format!("{name}, which is not a CONSTANT")
            };
            Err(error(
                at,
                format!(
                    "the range {range} reads {what}. A range bound may read CONSTANTs and integers only."
                ),
            ))
        }
    }
}

pub(super) fn fits(item: &Declared, def: Option<&Def>) -> R<()> {
    let name = match &item.target {
        Target::Variable(name) | Target::Constant(name) | Target::Operator(name) => name,
        Target::Module => return Ok(()),
    };
    let kind = match &item.target {
        Target::Variable(_) => "a VARIABLE",
        Target::Constant(_) => "a CONSTANT",
        _ => "an operator",
    };
    let params: Vec<&str> = def
        .map(|def| def.params.iter().map(|(param, _)| param.as_str()).collect())
        .unwrap_or_default();
    match &item.annotation {
        Annotation::Signature(signature) => {
            if def.is_none() {
                return Err(error(
                    &item.at,
                    format!("{name} is {kind}; a signature types an operator with parameters."),
                ));
            }
            let given: Vec<String> = signature
                .params
                .iter()
                .enumerate()
                .map(|(index, (param, _))| match param {
                    Some(param) => param.clone(),
                    None => params.get(index).unwrap_or(&"_").to_string(),
                })
                .collect();
            if given != params {
                return Err(error(
                    &item.at,
                    format!(
                        "{name} has the parameters ({}). The annotation names ({}).",
                        params.join(", "),
                        given.join(", ")
                    ),
                ));
            }
            Ok(())
        }
        Annotation::Type(_) if !params.is_empty() => Err(error(
            &item.at,
            format!(
                "{name} has the parameters ({}); give it a signature such as ({}) -> T.",
                params.join(", "),
                params
                    .iter()
                    .map(|param| format!("{param}: T"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )),
        Annotation::Decreases(..) if params.is_empty() => Err(error(
            &item.at,
            format!(
                "{name} is {kind} with no parameters; \"decreases\" belongs above a recursive operator."
            ),
        )),
        Annotation::None(None) if !params.is_empty() || kind == "a VARIABLE" => Err(error(
            &item.at,
            format!(
                "{name} is {kind}; \"none\" names a CONSTANT or an operator with no parameters."
            ),
        )),
        _ => Ok(()),
    }
}
