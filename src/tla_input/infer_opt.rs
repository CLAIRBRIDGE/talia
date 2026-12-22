use super::annot::{Annotation, Form, Target};
use super::ast::{Expr, Kind};
use super::cfg::Value;
use super::infer::{IResult, Infer};
use super::scope::Global;
use super::types::Ty;
use super::{Place, Refusal};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coerce {
    None,
    Some,
    SomeSet,
    Unwrap(&'static str),
    KeyOrSkip,
    Ctor(usize, usize),
    CtorSet(usize, usize),
    SumRead(usize, usize),
    TagRecord(usize, usize),
    TagField(usize, bool),
    Plan,
}

fn has_option(form: &Form) -> bool {
    match form {
        Form::Option(_) => true,
        Form::Set(inner) | Form::List(inner) => has_option(&inner.form),
        Form::Map(key, value) => has_option(&key.form) || has_option(&value.form),
        Form::Tuple(items) => items.iter().any(|item| has_option(&item.form)),
        Form::Record(fields) => fields.iter().any(|(_, item)| has_option(&item.form)),
        _ => false,
    }
}

impl<'m> Infer<'m> {
    pub fn pre_options(&mut self) -> IResult<()> {
        if super::sumty::declares_sum(self.model) && !self.model.variables.is_empty() {
            return Ok(());
        }
        self.pre_sums()?;
        let model: &'m super::load::Model = self.model;
        for item in &model.declared {
            let name = match (&item.target, &item.annotation) {
                (Target::Constant(name), Annotation::None(None)) => name,
                (_, Annotation::None(Some(name))) => name,
                _ => continue,
            };
            self.none_constant(name, &item.at)?;
        }
        for item in &model.declared {
            let (Target::Variable(name), Annotation::Type(ty)) = (&item.target, &item.annotation)
            else {
                continue;
            };
            let sum = matches!(&ty.form, Form::Name(name, args) if args.is_empty() && self.sum_named(name).is_some());
            if !has_option(&ty.form) && !sum {
                continue;
            }
            let index = model
                .variables
                .iter()
                .position(|(known, _)| known == name)
                .expect("an annotated VARIABLE of the model");
            let declared = self.declared_ty(ty, &BTreeMap::new())?;
            let var = self.vars[index].clone();
            self.unify(&var, &declared, &item.at)?;
        }
        for item in &model.tr1 {
            self.none_constant(&item.none, &item.at)?;
            let index = model
                .variables
                .iter()
                .position(|(known, _)| *known == item.var)
                .expect("a VARIABLE of the model");
            let option = Ty::Opt(Box::new(self.u.fresh()));
            let ty = if item.map {
                Ty::Map(Box::new(self.u.fresh()), Box::new(option))
            } else {
                option
            };
            let var = self.vars[index].clone();
            self.unify(&var, &ty, &item.at)?;
        }
        Ok(())
    }

    pub fn key_of(&mut self, node: *const Expr, except: bool, key: &Ty, arg: &Ty) -> Ty {
        if self.plan.is_some() {
            return arg.clone();
        }
        let (Ty::Opt(payload), false) = (
            self.u.head(arg),
            matches!(self.u.head(key), Ty::Opt(_) | Ty::Var(_)),
        ) else {
            return arg.clone();
        };
        let coerce = if except {
            Coerce::KeyOrSkip
        } else {
            Coerce::Unwrap("a key of a function")
        };
        self.coerce.entry(node).or_insert(coerce);
        *payload
    }

    pub fn coerce_branches(
        &mut self,
        a: &'m Expr,
        a_ty: &Ty,
        b: &'m Expr,
        b_ty: &Ty,
    ) -> Option<Ty> {
        if self.plan.is_some() {
            return None;
        }
        if self.nones.is_empty() {
            return None;
        }
        for (value, value_ty, none) in [(a, a_ty, b), (b, b_ty, a)] {
            if !self.is_none(none) || self.is_none(value) {
                continue;
            }
            if matches!(self.u.head(value_ty), Ty::Opt(_) | Ty::Var(_)) {
                continue;
            }
            self.coerce.insert(none as *const Expr, Coerce::None);
            self.coerce.insert(value as *const Expr, Coerce::Some);
            return Some(Ty::Opt(Box::new(value_ty.clone())));
        }
        None
    }

    pub fn coerce_union(
        &mut self,
        a: &'m Expr,
        a_ty: &Ty,
        b: &'m Expr,
        b_ty: &Ty,
    ) -> IResult<Option<Ty>> {
        if self.plan.is_some() {
            return Ok(None);
        }
        for (set, set_ty, single) in [(a, a_ty, b), (b, b_ty, a)] {
            let Kind::SetEnum(items) = &single.kind else {
                continue;
            };
            if items.is_empty() || !items.iter().all(|item| self.is_none(item)) {
                continue;
            }
            let Ty::Set(element) = self.u.head(set_ty) else {
                continue;
            };
            if matches!(self.u.head(&element), Ty::Opt(_) | Ty::Var(_)) {
                continue;
            }
            for item in items {
                self.coerce.insert(item as *const Expr, Coerce::None);
            }
            self.coerce.insert(set as *const Expr, Coerce::SomeSet);
            return Ok(Some(Ty::Set(Box::new(Ty::Opt(element)))));
        }
        Ok(None)
    }

    fn none_constant(&mut self, name: &str, at: &Place) -> IResult<()> {
        let bound = match self.model.global(name, at) {
            Ok(Global::Const(_, Value::Model(value))) => value.clone(),
            _ => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    &format!(
                        "none {name}: the none value must be a CONSTANT that the cfg binds to a model value"
                    ),
                ));
            }
        };
        if super::cfg::typed_model_value(&bound) {
            return Err(Refusal::unsupported(
                at.clone(),
                &format!("none {name}: the model value {bound} is a typed model value of TLC"),
            ));
        }
        self.nones.insert(name.to_string());
        Ok(())
    }

    pub fn settle(&mut self) -> IResult<()> {
        if self.plan.is_some() {
            return Ok(());
        }
        if self.nones.is_empty() {
            return Ok(());
        }
        self.solve_known()
    }

    pub fn written_value(&mut self, e: &'m Expr, ty: Ty, target: Option<&Ty>) -> IResult<Ty> {
        if self.plan.is_some() {
            return Ok(ty);
        }
        if self.is_none(e) {
            self.coerce.insert(e as *const Expr, Coerce::None);
            return Ok(Ty::Opt(Box::new(self.u.fresh())));
        }
        let Some(target) = target else {
            return Ok(ty);
        };
        self.settle()?;
        let Ty::Opt(payload) = self.u.head(target) else {
            return Ok(ty);
        };
        if self.coerce.contains_key(&(e as *const Expr)) {
            return Ok(ty);
        }
        if matches!(self.u.head(&ty), Ty::Var(_)) {
            self.pending.push(super::infer::Pending::Flow {
                node: e as *const Expr,
                value: ty,
                field: target.clone(),
                set: false,
                at: e.at.clone(),
            });
            return Ok(target.clone());
        }
        if matches!(self.u.head(&ty), Ty::Opt(_)) {
            return Ok(ty);
        }
        self.unify(&payload, &ty, &e.at)?;
        self.coerce.insert(e as *const Expr, Coerce::Some);
        Ok(target.clone())
    }

    pub(super) fn is_none(&self, e: &Expr) -> bool {
        let Kind::Name(name, args) = &e.kind else {
            return false;
        };
        args.is_empty()
            && self.nones.contains(name)
            && !self.locals.iter().any(|(local, _, _)| local == name)
    }

    pub fn coerce_eq(&mut self, a: &'m Expr, a_ty: &Ty, b: &'m Expr, b_ty: &Ty) -> IResult<bool> {
        if self.plan.is_some() {
            return Ok(false);
        }
        let (a_head, b_head) = (self.u.head(a_ty), self.u.head(b_ty));
        for (head, other) in [(&a_head, b), (&b_head, a)] {
            if matches!(head, Ty::Opt(_)) && self.is_none(other) {
                self.coerce.insert(other as *const Expr, Coerce::None);
                return Ok(true);
            }
        }
        let (payload, value, value_ty) = match (&a_head, &b_head) {
            (Ty::Opt(payload), other) if !matches!(other, Ty::Opt(_)) => (payload.clone(), b, b_ty),
            (other, Ty::Opt(payload)) if !matches!(other, Ty::Opt(_)) => (payload.clone(), a, a_ty),
            _ => return Ok(false),
        };
        self.unify(&payload, value_ty, &value.at)?;
        self.coerce.insert(value as *const Expr, Coerce::Some);
        Ok(true)
    }

    pub fn expect_int(&mut self, e: &'m Expr, ty: &Ty) -> IResult<()> {
        if self.plan.is_some() {
            return self.unify(ty, &Ty::Int, &e.at);
        }
        if self.read_sum_as_int(e, ty).is_some() {
            return Ok(());
        }
        let ty = self.read_as(e, ty, "an integer");
        self.unify(&ty, &Ty::Int, &e.at)
    }

    pub fn read_as(&mut self, e: &'m Expr, ty: &Ty, what: &'static str) -> Ty {
        if self.plan.is_some() {
            return ty.clone();
        }
        match self.u.head(ty) {
            Ty::Opt(payload) => {
                self.coerce.insert(e as *const Expr, Coerce::Unwrap(what));
                *payload
            }
            _ => ty.clone(),
        }
    }

    pub fn coerce_in(&mut self, a_ty: &Ty, set: &'m Expr, set_ty: &Ty) -> IResult<bool> {
        if self.plan.is_some() {
            return Ok(false);
        }
        let Ty::Opt(payload) = self.u.head(a_ty) else {
            return Ok(false);
        };
        let Ty::Set(element) = self.u.head(set_ty) else {
            return Ok(false);
        };
        if matches!(self.u.head(&element), Ty::Opt(_) | Ty::Var(_)) {
            return Ok(false);
        }
        self.unify(&payload, &element, &set.at)?;
        self.coerce.insert(set as *const Expr, Coerce::SomeSet);
        Ok(true)
    }

    pub fn coerce_in_deep(&mut self, a_ty: &Ty, set: &'m Expr) -> IResult<bool> {
        if self.plan.is_some() {
            return Ok(false);
        }
        if self.nones.is_empty() || !has_opt(&self.u.resolve(a_ty)) || !self.structural(set, 0) {
            return Ok(false);
        }
        self.member_part(a_ty, set, 0)?;
        Ok(true)
    }

    fn structural(&self, set: &Expr, depth: usize) -> bool {
        depth < 16
            && match &set.kind {
                Kind::FnSet(..) | Kind::RecordSet(_) => true,
                Kind::Name(name, args) => self.builtin_seq(name, args, &set.at),
                Kind::Binary(op, a, b) if op == "\\cup" => {
                    self.structural(a, depth + 1) || self.structural(b, depth + 1)
                }
                Kind::Unary(op, inner) if op == "UNION" => {
                    matches!(&inner.kind, Kind::SetEnum(items) if items.len() == 1)
                }
                _ => false,
            }
    }

    fn builtin_seq(&self, name: &str, args: &[Expr], at: &Place) -> bool {
        args.len() == 1 && self.model.table_op(name, at) == Some("Seq")
    }

    fn member_part(&mut self, part: &Ty, set: &'m Expr, depth: usize) -> IResult<()> {
        let at = set.at.clone();
        let set_ty = self
            .node
            .get(&(set as *const Expr))
            .cloned()
            .unwrap_or_else(|| self.u.fresh());
        if depth >= 16 || !has_opt(&self.u.resolve(part)) {
            return self.unify(&set_ty, &Ty::Set(Box::new(part.clone())), &at);
        }
        match (&set.kind, self.u.head(part)) {
            (Kind::FnSet(domain, range), Ty::Map(key, value)) => {
                let domain_ty = self
                    .node
                    .get(&(&**domain as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| self.u.fresh());
                self.unify(&domain_ty, &Ty::Set(key), &domain.at)?;
                self.member_part(&value, range, depth + 1)
            }
            (Kind::Name(name, args), Ty::Seq(item)) if self.builtin_seq(name, args, &at) => {
                self.member_part(&item, &args[0], depth + 1)
            }
            (Kind::RecordSet(fields), Ty::Record(types)) if fields.len() == types.len() => {
                for (field, value) in fields {
                    let Some(ty) = types.get(field) else {
                        return self.unify(&set_ty, &Ty::Set(Box::new(part.clone())), &at);
                    };
                    self.member_part(ty, value, depth + 1)?;
                }
                Ok(())
            }
            (Kind::Binary(op, a, b), _) if op == "\\cup" => {
                self.member_part(part, a, depth + 1)?;
                self.member_part(part, b, depth + 1)
            }
            (Kind::Unary(op, inner), _) if op == "UNION" => match &inner.kind {
                Kind::SetEnum(items) if items.len() == 1 => {
                    self.member_part(part, &items[0], depth + 1)
                }
                _ => self.unify(&set_ty, &Ty::Set(Box::new(part.clone())), &at),
            },
            (Kind::SetEnum(items), Ty::Opt(_)) if items.iter().all(|item| self.is_none(item)) => {
                for item in items {
                    self.coerce.insert(item as *const Expr, Coerce::None);
                }
                Ok(())
            }
            _ => {
                if !self.coerce_in(part, set, &set_ty)? {
                    self.unify(&set_ty, &Ty::Set(Box::new(part.clone())), &at)?;
                }
                Ok(())
            }
        }
    }
}

fn has_opt(ty: &Ty) -> bool {
    match ty {
        Ty::Opt(_) => true,
        Ty::Set(inner) | Ty::Seq(inner) => has_opt(inner),
        Ty::Map(key, value) => has_opt(key) || has_opt(value),
        Ty::Tuple(items) => items.iter().any(has_opt),
        Ty::Record(fields) => fields.values().any(has_opt),
        _ => false,
    }
}
