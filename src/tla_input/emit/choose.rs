use super::super::ast::{Binder, Expr, Kind, Pattern};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::expr::{ATOM, Mode, Text, string_literal, unblock, unreachable_at, wrap};
use super::{Emitter, Env, R};
use std::collections::BTreeSet;

const TWO: &str = "two or more elements meet the condition of this CHOOSE; TLC takes the first in its order of values, which the import does not follow here";
const SYMMETRIC: &str =
    "CHOOSE over values of a set that SYMMETRY permutes (census CH3 under SYMMETRY)";
const NONE: &str = "no element meets the condition of this CHOOSE";

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

pub(super) fn by_value(ty: &Ty) -> bool {
    match ty {
        Ty::Int | Ty::Bool => true,
        Ty::Set(inner) => by_value(inner),
        Ty::Tuple(items) => items.iter().all(by_value),
        _ => false,
    }
}

impl<'m> Emitter<'m> {
    fn cfg_order(&self) -> Vec<String> {
        super::super::intern::cfg_values(&self.model.cfg)
    }

    pub(super) fn enum_in_tlc_order(&self, index: usize) -> bool {
        let members = &self.inf.enums[self.inf.u.enum_root(index)].members;
        let order: Vec<&String> = self
            .cfg_order()
            .iter()
            .filter_map(|name| members.iter().find(|member| *member == name))
            .collect();
        order.len() == members.len() && order.iter().zip(members).all(|(a, b)| *a == b)
    }

    fn ordered_by_value(&self, ty: &Ty, inside: bool) -> bool {
        match self.inf.u.resolve(ty) {
            Ty::Int | Ty::Bool => true,
            Ty::Enum(index) => {
                inside && self.model.cfg.symmetry.is_none() && self.enum_in_tlc_order(index)
            }
            Ty::Set(item) | Ty::Seq(item) => self.ordered_by_value(&item, true),
            Ty::Map(key, value) => {
                self.ordered_by_value(&key, true) && self.ordered_by_value(&value, true)
            }
            Ty::Tuple(items) => items.iter().all(|item| self.ordered_by_value(item, true)),
            _ => false,
        }
    }

    fn holds_values_of(&self, ty: &Ty, values: &BTreeSet<String>, depth: usize) -> bool {
        if depth > 32 {
            return true;
        }
        let holds = |ty: &Ty| self.holds_values_of(ty, values, depth + 1);
        match self.inf.u.resolve(ty) {
            Ty::Enum(index) => {
                let root = self.inf.u.enum_root(index);
                (0..self.inf.enums.len())
                    .filter(|known| self.inf.u.enum_root(*known) == root)
                    .any(|known| {
                        self.inf.enums[known]
                            .members
                            .iter()
                            .any(|m| values.contains(m))
                    })
            }
            Ty::Set(item) | Ty::Seq(item) | Ty::Opt(item) => holds(item.as_ref()),
            Ty::Map(key, value) => holds(key.as_ref()) || holds(value.as_ref()),
            Ty::Tuple(items) => items.iter().any(holds),
            Ty::Record(fields) => fields.values().any(holds),
            Ty::Sum(index) => self.inf.sums[index].ctors.iter().any(|(_, ty)| holds(ty)),
            Ty::Int | Ty::Bool | Ty::Str | Ty::Var(_) => false,
        }
    }

    pub(super) fn choose_value(
        &mut self,
        e: &'m Expr,
        binder: &'m Binder,
        body: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let ty = self.ty_of(e);
        if !(matches!(ty, Ty::Int | Ty::Bool) || by_value(&ty) || self.ordered_by_value(&ty, false))
        {
            if let Some(text) = self.choose_in_tlc_order(e, binder, body, env, mode)? {
                return Ok(text);
            }
            let symmetric = self.symmetric_values();
            if !symmetric.is_empty() && self.holds_values_of(&ty, &symmetric, 0) {
                return refuse(&e.at, SYMMETRIC);
            }
            return self.choose_the_one(e, binder, body, env, mode);
        }
        if matches!(body.kind, Kind::Bool(true)) {
            let Some(domain) = &binder.domain else {
                return refuse(&e.at, "an unbounded CHOOSE (census CH5)");
            };
            let domain = self.ex(domain, env, mode)?;
            return Ok((format!("pick {}", wrap(domain, ATOM)), 10));
        }
        let (binders, inner, pushed) = self.binders(std::slice::from_ref(binder), env, mode)?;
        let body = self.ex(body, &inner, mode);
        self.scope.truncate(self.scope.len() - pushed);
        Ok((format!("pick {{{binders} | {}}}", unblock(body?.0)), 10))
    }

    fn choose_the_one(
        &mut self,
        e: &'m Expr,
        binder: &'m Binder,
        body: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let Some(domain) = &binder.domain else {
            return refuse(&e.at, "an unbounded CHOOSE (census CH5)");
        };
        let all = self.ex(domain, env, mode)?;
        let witnesses = if matches!(body.kind, Kind::Bool(true)) {
            unblock(all.0.clone())
        } else {
            let (binders, inner, pushed) = self.binders(std::slice::from_ref(binder), env, mode)?;
            let body = self.ex(body, &inner, mode);
            self.scope.truncate(self.scope.len() - pushed);
            format!("{{{binders} | {}}}", unblock(body?.0))
        };
        let name = self.names.value("w", &self.scope);
        let (two, none) = (unreachable_at(&e.at, TWO), unreachable_at(&e.at, NONE));
        Ok((
            format!(
                "if True {{\nlet {name} = {witnesses}\nif {name}.size == 1 {{ pick {name} }} else {{ if {name}.size > 1 {{ {two} }} else {{ {none} }} }}\n}} else {{ pick {} }}",
                wrap(all, ATOM)
            ),
            0,
        ))
    }

    pub(super) fn choose_in_tlc_order(
        &mut self,
        e: &'m Expr,
        binder: &'m Binder,
        body: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Option<Text>> {
        let Pattern::Name(_) = &binder.pattern else {
            return Ok(None);
        };
        let order: Vec<Value> = match self.ty_of(e) {
            Ty::Enum(index) => {
                if self.model.cfg.symmetry.is_some() {
                    return Ok(None);
                }
                let members: Vec<String> = (0..self.inf.enums.len())
                    .filter(|known| self.inf.u.enum_root(*known) == index)
                    .flat_map(|known| self.inf.enums[known].members.clone())
                    .collect();
                let order: Vec<Value> = self
                    .cfg_order()
                    .into_iter()
                    .filter(|name| members.contains(name))
                    .map(Value::Model)
                    .collect();
                if order.len() != members.len() {
                    return Ok(None);
                }
                order
            }
            Ty::Str => {
                let set = binder
                    .domain
                    .as_ref()
                    .and_then(|domain| match &domain.kind {
                        super::super::ast::Kind::Name(name, args) if args.is_empty() => {
                            match self.model.global(name, &domain.at) {
                                Ok(Global::Const(_, Value::Set(items))) => Some(items.clone()),
                                _ => None,
                            }
                        }
                        _ => None,
                    });
                let Some(set) = set else {
                    return Ok(None);
                };
                self.cfg_order()
                    .into_iter()
                    .map(Value::Str)
                    .filter(|value| set.contains(value))
                    .collect()
            }
            _ => return Ok(None),
        };
        let mut items = Vec::new();
        for value in &order {
            let (Value::Model(name) | Value::Str(name)) = value else {
                unreachable!("model values and strings")
            };
            items.push(match value {
                Value::Model(name) => self.ctor[name].clone(),
                _ => string_literal(name),
            });
        }
        if items.is_empty() {
            return Ok(None);
        }
        let list = format!("[{}]", items.join(", "));
        let index = self.names.value("i", &self.scope);
        self.scope.push(index.clone());
        let bound = self.binders(std::slice::from_ref(binder), env, mode);
        let (binders, inner, pushed) = match bound {
            Ok(bound) => bound,
            Err(refusal) => {
                self.scope.pop();
                return Err(refusal);
            }
        };
        let name = binders.split(" in ").next().unwrap_or_default().to_string();
        let test = self.ex(body, &inner, mode);
        self.scope.truncate(self.scope.len() - pushed - 1);
        let test = test?;
        Ok(Some((
            format!(
                "({list})[pick {{{index} in 0 .. {} | any {binders} {{ {name} == ({list})[{index}] && ({}) }}}}]",
                items.len() - 1,
                unblock(test.0)
            ),
            ATOM,
        )))
    }
}
