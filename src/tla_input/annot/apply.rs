use super::super::Refusal;
use super::super::infer::{IResult, Infer};
use super::super::scope::Global;
use super::super::types::Ty;
use super::{AType, Annotation, Declared, Form, Target, error};
use std::collections::BTreeMap;

fn not_built(ty: &AType, what: &str) -> Refusal {
    Refusal::unsupported(ty.at.clone(), &format!("the annotation type {ty}: {what}"))
}

impl<'m> Infer<'m> {
    pub fn apply_annotations(&mut self) -> IResult<()> {
        let model: &'m super::super::load::Model = self.model;
        for def in model.defs.values() {
            if super::super::cast::has_cast_def(def) {
                if def.params.iter().any(|(_, arity)| *arity > 0) {
                    super::super::cast::check_expanded_def(model, def)?;
                } else {
                    self.def_ty(def)?;
                }
            }
        }
        let declared: &'m [Declared] = &model.declared;
        let mut enums: BTreeMap<String, Ty> = BTreeMap::new();
        for item in declared {
            let (Target::Constant(name), Annotation::Type(ty)) = (&item.target, &item.annotation)
            else {
                continue;
            };
            let Form::Set(inner) = &ty.form else { continue };
            let Form::Name(enum_name, args) = &inner.form else {
                continue;
            };
            if !args.is_empty() || self.is_model_name(enum_name) {
                continue;
            }
            let element = self.u.fresh();
            let inferred = self.target_ty(name, item)?;
            self.join(name, item, &inferred, &Ty::Set(Box::new(element.clone())))?;
            if let Some(known) = enums.get(enum_name).cloned() {
                self.join(name, item, &known, &element)?;
            } else {
                enums.insert(enum_name.clone(), element.clone());
            }
            if let Ty::Enum(index) = self.u.head(&element) {
                let root = self.u.enum_root(index);
                self.enums[root].name = enum_name.clone();
            }
        }
        for item in declared {
            match (&item.target, &item.annotation) {
                (_, Annotation::TypeDecl(_)) => {}
                (Target::Module, _) | (_, Annotation::Decreases(..) | Annotation::None(_)) => {}
                (
                    Target::Variable(name) | Target::Constant(name) | Target::Operator(name),
                    Annotation::Type(ty),
                ) => {
                    let declared_ty = self.declared_ty(ty, &enums)?;
                    let inferred = self.target_ty(name, item)?;
                    self.join(name, item, &inferred, &declared_ty)?;
                }
                (
                    Target::Variable(name) | Target::Constant(name) | Target::Operator(name),
                    Annotation::Signature(signature),
                ) => {
                    let Ok(Global::Def(def)) = self.model.global(name, &item.at) else {
                        return Err(error(
                            &item.at,
                            format!("{name} is not an operator with parameters in this model."),
                        ));
                    };
                    let def_ty = self.def_ty(def)?;
                    for ((_, ty), param) in signature.params.iter().zip(&def_ty.params) {
                        let declared_ty = self.declared_ty(ty, &enums)?;
                        self.join(name, item, param, &declared_ty)?;
                    }
                    if let Some(result) = &signature.result {
                        let declared_ty = self.declared_ty(result, &enums)?;
                        self.join(name, item, &def_ty.result, &declared_ty)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn is_model_name(&self, name: &str) -> bool {
        self.model.defs.contains_key(name)
            || self
                .model
                .constants
                .iter()
                .any(|(known, _, _)| known == name)
    }

    fn target_ty(&mut self, name: &str, item: &Declared) -> IResult<Ty> {
        if let Target::Variable(_) = item.target {
            let index = self
                .model
                .variables
                .iter()
                .position(|(known, _)| known == name)
                .expect("an annotated VARIABLE of the model");
            return Ok(self.vars[index].clone());
        }
        match self.model.global(name, &item.at)? {
            Global::Const(index, value) => self.const_ty(index, value, &item.at),
            Global::Def(def) => Ok(self.def_ty(def)?.result),
            Global::Var(index) => Ok(self.vars[index].clone()),
            Global::Builtin(_) => Err(error(&item.at, format!("{name} is a standard operator."))),
        }
    }

    fn join(&mut self, name: &str, item: &Declared, inferred: &Ty, declared: &Ty) -> IResult<()> {
        let shown = self.u.describe(inferred);
        let casts = self.model.defs.get(name).map(|def| match &def.body {
            super::super::ast::DefBody::Expr(body)
            | super::super::ast::DefBody::Function(_, body) => body
                .casts
                .iter()
                .map(|ty| format!(" The result has a cast {ty} at {}.", ty.at))
                .collect::<String>(),
            _ => String::new(),
        });
        let casts = casts.unwrap_or_default();
        self.u.unify(inferred, declared).map_err(|why| {
            error(
                &item.at,
                format!(
                    "{name} has the declared type {}, and the spec gives it {shown}: {why}.{casts}",
                    item.annotation
                ),
            )
        })
    }

    pub(in crate::tla_input) fn declared_ty(
        &mut self,
        ty: &AType,
        enums: &BTreeMap<String, Ty>,
    ) -> IResult<Ty> {
        let inner = |me: &mut Self, item: &AType| me.declared_ty(item, enums).map(Box::new);
        Ok(match &ty.form {
            Form::Int => Ty::Int,
            Form::Bool => Ty::Bool,
            Form::Str => Ty::Str,
            Form::Set(item) => Ty::Set(inner(self, item)?),
            Form::List(item) => Ty::Seq(inner(self, item)?),
            Form::Map(key, value) => Ty::Map(inner(self, key)?, inner(self, value)?),
            Form::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|item| self.declared_ty(item, enums))
                    .collect::<IResult<_>>()?,
            ),
            Form::Record(fields) => {
                let mut map = BTreeMap::new();
                for (field, item) in fields {
                    map.insert(field.clone(), self.declared_ty(item, enums)?);
                }
                Ty::Record(map)
            }
            Form::Option(item) => Ty::Opt(inner(self, item)?),
            Form::Fn(..) => return Err(not_built(ty, "an operator-valued parameter (census OP3)")),
            Form::Range(..) => return Err(not_built(ty, "a range needs a checked range type")),
            Form::Name(name, args) if !args.is_empty() => {
                return Err(not_built(
                    ty,
                    &format!("the type {name} has type arguments"),
                ));
            }
            Form::Name(name, _) => {
                if let Some(sum) = self.sum_named(name) {
                    return Ok(Ty::Sum(sum));
                }
                if let Some(element) = enums.get(name) {
                    return Ok(element.clone());
                }
                let set = match self.model.global(name, &ty.at) {
                    Ok(Global::Const(index, value)) => self.const_ty(index, value, &ty.at)?,
                    Ok(Global::Def(def)) if def.params.is_empty() => self.def_ty(def)?.result,
                    _ => return Err(not_built(ty, "a declared type is a sum type")),
                };
                let element = self.u.fresh();
                self.u
                    .unify(&set, &Ty::Set(Box::new(element.clone())))
                    .map_err(|_| {
                        error(&ty.at, format!("{name} is not a set; a type names a set."))
                    })?;
                element
            }
        })
    }
}
