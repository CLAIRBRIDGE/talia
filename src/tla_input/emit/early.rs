use super::super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::stops::Walk;
use super::{Emitter, Env, R, lookup};

const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops (TLC tests the elements in its order and stops at the first that decides; Talia would test them in another order)";
const QUANT_MANY: &str = "\\A or \\E with two or more bound names and a body that can reach a place where TLC stops (TLC varies the first name fastest; Talia varies the last name fastest)";
const CHOOSE: &str = "CHOOSE with a condition that can reach a place where TLC stops (TLC tests the elements in order and stops at the first that holds; Talia's pick tests every element)";
const GUARD: &str = "a \\/ or \\E in a condition of an action that TLC reads before every primed variable has a value, where a part after the first can reach a place where TLC stops (TLC tries every part there; Talia stops at the first part that holds)";
const INIT_WRITE: &str = "a value written to a variable in Init before a later condition of Init, where the value can reach a place where TLC stops (TLC computes the value first and stops; the import tests the later condition first)";
const WRITE: &str = "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops (TLC computes the value first and stops; the import tests the later condition first)";

impl<'m> Emitter<'m> {
    pub(super) fn check_quantifier_order(
        &mut self,
        binders: &'m [Binder],
        body: &'m Expr,
        at: &Place,
        env: &Env<'m>,
    ) -> R<usize> {
        let mark = self.proven.len();
        let names = binders.len();
        let ordered = binders.iter().all(|binder| {
            binder
                .domain
                .as_ref()
                .is_some_and(|domain| match self.ty_of(domain) {
                    Ty::Set(element) => self.ordered_like_tlc(&element),
                    _ => false,
                })
        });
        if (names > 1 || !ordered) && !self.proven.contains(&(body as *const Expr)) {
            if self.body_may_stop(binders, body, env) {
                return Err(Refusal::unsupported(
                    at.clone(),
                    if names > 1 { QUANT_MANY } else { QUANT },
                ));
            }
            self.prove_inside(body);
        }
        Ok(mark)
    }

    pub(super) fn proving<T>(&mut self, mark: usize, emit: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let result = emit(self);
        self.proven.truncate(mark);
        result
    }

    fn prove_inside(&mut self, body: &'m Expr) {
        let mut stack = vec![body];
        while let Some(e) = stack.pop() {
            match &e.kind {
                Kind::Quant(_, _, inner) | Kind::Choose(_, inner) => {
                    self.proven.push(&**inner as *const Expr);
                }
                _ => {}
            }
            stack.extend(super::stmt::children(e));
        }
    }

    pub(super) fn check_choose_condition(
        &mut self,
        binder: &'m Binder,
        body: &'m Expr,
        at: &Place,
        env: &Env<'m>,
    ) -> R<usize> {
        let mark = self.proven.len();
        if self.proven.contains(&(body as *const Expr)) {
            return Ok(mark);
        }
        if self.body_may_stop(std::slice::from_ref(binder), body, env) {
            return Err(Refusal::unsupported(at.clone(), CHOOSE));
        }
        self.prove_inside(body);
        Ok(mark)
    }

    pub(super) fn check_write_order(
        &self,
        value: &'m Expr,
        env: &Env<'m>,
        text: &str,
        later: &[super::action::Item<'m>],
        written: &[bool],
        at: &Place,
    ) -> R<()> {
        let mut written = written.to_vec();
        if later
            .iter()
            .any(|(item, env)| self.can_disable(item, env, &mut written, 0))
            && (text.contains("unreachable(") || self.may_stop_in(value, env))
        {
            return Err(Refusal::unsupported(at.clone(), WRITE));
        }
        Ok(())
    }

    pub(super) fn check_init_write_order(
        &self,
        value: &'m Expr,
        env: &Env<'m>,
        text: &str,
        later: &[super::action::Item<'m>],
        written: &[bool],
        at: &Place,
    ) -> R<()> {
        let mut written = written.to_vec();
        if later
            .iter()
            .any(|(item, env)| self.init_can_disable(item, env, &mut written, 0))
            && (text.contains("unreachable(") || self.may_stop_in(value, env))
        {
            return Err(Refusal::unsupported(at.clone(), INIT_WRITE));
        }
        Ok(())
    }

    fn init_can_disable(
        &self,
        item: &'m Expr,
        env: &Env<'m>,
        written: &mut [bool],
        depth: usize,
    ) -> bool {
        match &item.kind {
            Kind::Junction(true, items) => items
                .iter()
                .any(|item| self.init_can_disable(item, env, written, depth)),
            Kind::Binary(op, lhs, _) if op == "=" => match self.var_of(lhs, env) {
                Some(variable) => std::mem::replace(&mut written[variable], true),
                None => true,
            },
            Kind::Name(name, args)
                if depth < 8 && args.is_empty() && lookup(env, name).is_none() =>
            {
                match self.model.def_named(name) {
                    Some(Def {
                        body: DefBody::Expr(body),
                        params,
                        ..
                    }) if params.is_empty() => {
                        self.init_can_disable(body, &None, written, depth + 1)
                    }
                    _ => true,
                }
            }
            _ => true,
        }
    }

    fn can_disable(
        &self,
        item: &'m Expr,
        env: &Env<'m>,
        written: &mut [bool],
        depth: usize,
    ) -> bool {
        match &item.kind {
            Kind::Junction(true, items) => items
                .iter()
                .any(|item| self.can_disable(item, env, written, depth)),
            Kind::Binary(op, lhs, _) if op == "=" => match self.primed_var(lhs, env) {
                Some(variable) => std::mem::replace(&mut written[variable], true),
                None => true,
            },
            Kind::Binary(op, lhs, set) if op == "\\in" => match self.primed_var(lhs, env) {
                Some(variable) if self.nonempty_value(set) => {
                    std::mem::replace(&mut written[variable], true)
                }
                _ => true,
            },
            Kind::Junction(false, items) => {
                let mut after = written.to_vec();
                let mut all = true;
                for item in items {
                    let mut branch = written.to_vec();
                    all &= self.can_disable(item, env, &mut branch, depth);
                    for (known, set) in after.iter_mut().zip(branch) {
                        *known |= set;
                    }
                }
                written.copy_from_slice(&after);
                all
            }
            Kind::Unchanged(inner) => {
                let mut variables = Vec::new();
                if self.unchanged_vars(inner, env, &mut variables).is_err() {
                    return true;
                }
                let mut test = false;
                for variable in variables {
                    test |= std::mem::replace(&mut written[variable], true);
                }
                test
            }
            Kind::Name(name, _) if depth < 8 && lookup(env, name).is_none() => {
                match self.model.def_named(name) {
                    Some(Def {
                        body: DefBody::Expr(body),
                        ..
                    }) => self.can_disable(body, &None, written, depth + 1),
                    _ => true,
                }
            }
            _ => true,
        }
    }

    pub(super) fn check_guard_branches(&self, e: &'m Expr, env: &Env<'m>) -> R<()> {
        match self.branch_that_stops(e, env, 0) {
            Some(at) => Err(Refusal::unsupported(at, GUARD)),
            None => Ok(()),
        }
    }

    fn branch_that_stops(&self, e: &'m Expr, env: &Env<'m>, depth: usize) -> Option<Place> {
        if depth > 16 {
            return None;
        }
        match &e.kind {
            Kind::Junction(false, items) => {
                if items[1..].iter().any(|item| self.may_stop_in(item, env)) {
                    return Some(e.at.clone());
                }
                items
                    .iter()
                    .find_map(|item| self.branch_that_stops(item, env, depth + 1))
            }
            Kind::Quant(false, _, body) => self.may_stop_in(body, env).then(|| e.at.clone()),
            Kind::Junction(true, items) => items
                .iter()
                .find_map(|item| self.branch_that_stops(item, env, depth + 1)),
            Kind::Let(_, body) => self.branch_that_stops(body, env, depth + 1),
            Kind::If(_, a, b) => self
                .branch_that_stops(a, env, depth + 1)
                .or_else(|| self.branch_that_stops(b, env, depth + 1)),
            Kind::Case(arms, other) => arms
                .iter()
                .map(|(_, value)| value)
                .chain(other.as_deref())
                .find_map(|value| self.branch_that_stops(value, env, depth + 1)),
            Kind::Name(name, _) => match lookup(env, name) {
                Some(super::Bind::Macro(value, defined)) => {
                    self.branch_that_stops(value, defined, depth + 1)
                }
                Some(_) => None,
                None => match self.model.def_named(name) {
                    Some(Def {
                        body: DefBody::Expr(body),
                        ..
                    }) => self.branch_that_stops(body, &None, depth + 1),
                    _ => None,
                },
            },
            _ => None,
        }
    }

    fn ordered_like_tlc(&self, ty: &Ty) -> bool {
        match self.inf.u.resolve(ty) {
            Ty::Int | Ty::Bool => true,
            Ty::Tuple(items) => items.iter().all(|item| self.ordered_like_tlc(item)),
            Ty::Enum(index) => self.enum_in_tlc_order(index),
            _ => false,
        }
    }
}

impl<'m> Emitter<'m> {
    pub(super) fn may_stop_in(&self, e: &'m Expr, env: &Env<'m>) -> bool {
        let mut walk = Walk {
            seen: Vec::new(),
            literals: None,
            lets: Vec::new(),
            env: env.clone(),
            def: None,
            guards: Vec::new(),
            falses: Vec::new(),
        };
        self.stops(e, &[], &mut walk)
    }

    pub(super) fn body_may_stop(
        &self,
        binders: &'m [Binder],
        body: &'m Expr,
        env: &Env<'m>,
    ) -> bool {
        self.body_stops(binders, body, env, false)
    }

    pub(super) fn body_stops(
        &self,
        binders: &'m [Binder],
        body: &'m Expr,
        env: &Env<'m>,
        past: bool,
    ) -> bool {
        let mut walk = Walk {
            seen: Vec::new(),
            literals: None,
            lets: Vec::new(),
            env: env.clone(),
            def: None,
            guards: Vec::new(),
            falses: Vec::new(),
        };
        let (facts, _) = self.bound_facts(binders, &[], &mut walk);
        walk.seen.clear();
        for binder in binders {
            if let Pattern::Name(name) = &binder.pattern {
                let sets = match &binder.domain {
                    Some(set) => self.walk_sets(set, &walk, 0),
                    None => Vec::new(),
                };
                walk.lets
                    .push((name.as_str(), None, binder.domain.as_ref(), sets));
            }
        }
        match &body.kind {
            Kind::Choose(binder, condition) if past => {
                let binder = std::slice::from_ref(&**binder);
                self.checked_read(body) || self.in_scope(binder, condition, &facts, &mut walk)
            }
            _ if past => true,
            _ => self.stops(body, &facts, &mut walk),
        }
    }
}
