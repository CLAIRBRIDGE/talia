use super::super::ast::{DefBody, Expr, Kind};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::{Bind, Emitter, Env, bind, lookup};

const MIN: i64 = -(1 << 31);
const MAX: i64 = (1 << 31) - 1;

#[derive(Default)]
pub(super) struct Scan<'m> {
    pub prime: bool,
    pub primed: Vec<(usize, &'m Expr)>,
    pub choose: Option<&'m Expr>,
    pub let_in: Option<&'m Expr>,
    pub odd_prime: Option<&'m Expr>,
}

impl<'m> Emitter<'m> {
    pub(super) fn slot(&self, name: &str, env: &Env<'m>) -> Option<usize> {
        if lookup(env, name).is_some() {
            return None;
        }
        self.pfair
            .slots
            .iter()
            .position(|slot| slot.reference == name)
    }

    pub(super) fn fair_reach(
        &self,
        e: &'m Expr,
        env: &Env<'m>,
        under: bool,
        leaves: bool,
        depth: usize,
        f: &mut dyn FnMut(&'m Expr, &Env<'m>, bool) -> bool,
    ) {
        if depth > 48 || !f(e, env, under) {
            return;
        }
        match &e.kind {
            Kind::Prime(inner) => self.fair_reach(inner, env, true, leaves, depth, f),
            Kind::Name(name, args) => {
                if let Some(local) = lookup(env, name) {
                    if let Bind::Macro(value, defined) = local {
                        let (value, defined) = (*value, defined.clone());
                        self.fair_reach(value, &defined, under, leaves, depth + 1, f);
                    }
                    for arg in args {
                        self.fair_reach(arg, env, under, leaves, depth, f);
                    }
                    return;
                }
                if under && leaves && args.is_empty() && self.slot(name, env).is_some() {
                    return;
                }
                match self.model.global(name, &e.at) {
                    Ok(Global::Def(def)) => match &def.body {
                        DefBody::Expr(body) => {
                            let mut inner: Env<'m> = None;
                            for ((param, _), arg) in def.params.iter().zip(args) {
                                inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                            }
                            self.fair_reach(body, &inner, under, leaves, depth + 1, f);
                        }
                        DefBody::Function(binders, body) => {
                            for domain in binders.iter().filter_map(|b| b.domain.as_ref()) {
                                self.fair_reach(domain, &None, under, leaves, depth + 1, f);
                            }
                            self.fair_reach(body, &None, under, leaves, depth + 1, f);
                            for arg in args {
                                self.fair_reach(arg, env, under, leaves, depth, f);
                            }
                        }
                        DefBody::Instance(_) => {}
                    },
                    _ => {
                        for arg in args {
                            self.fair_reach(arg, env, under, leaves, depth, f);
                        }
                    }
                }
            }
            Kind::Let(defs, body) => {
                for def in defs {
                    if let DefBody::Expr(value) | DefBody::Function(_, value) = &def.body {
                        self.fair_reach(value, env, under, leaves, depth + 1, f);
                    }
                }
                self.fair_reach(body, env, under, leaves, depth, f);
            }
            _ => {
                for child in super::stmt::children(e) {
                    self.fair_reach(child, env, under, leaves, depth, f);
                }
            }
        }
    }

    pub(super) fn fair_scan(&self, e: &'m Expr, env: &Env<'m>) -> Scan<'m> {
        let mut scan = Scan::default();
        self.fair_reach(e, env, false, true, 0, &mut |node, env, under| {
            match &node.kind {
                Kind::Prime(inner) => {
                    scan.prime = true;
                    let direct = matches!(&inner.kind,
                        Kind::Name(name, args) if args.is_empty() && self.slot(name, env).is_some());
                    if !direct && scan.odd_prime.is_none() {
                        scan.odd_prime = Some(node);
                    }
                }
                Kind::Unchanged(_) => scan.prime = true,
                Kind::Name(name, args) if under && args.is_empty() => {
                    if let Some(index) = self.slot(name, env) {
                        scan.primed.push((index, node));
                    }
                }
                Kind::Choose(..) if scan.choose.is_none() => scan.choose = Some(node),
                Kind::Let(..) if scan.let_in.is_none() => scan.let_in = Some(node),
                _ => {}
            }
            true
        });
        scan
    }

    pub(super) fn partial_read(&self, e: &'m Expr, env: &Env<'m>, next: bool) -> Option<&'m Expr> {
        let mut found = None;
        self.fair_reach(e, env, next, true, 0, &mut |node, env, _| {
            let partial = match &node.kind {
                Kind::Apply(..) | Kind::Field(..) | Kind::Choose(..) | Kind::Case(_, None) => true,
                Kind::Binary(op, ..) => op == "\\div" || op == "%",
                Kind::Name(name, args) => {
                    args.len() == 1
                        && lookup(env, name).is_none()
                        && matches!(self.model.table_op(name, &node.at), Some("Head" | "Tail"))
                }
                _ => false,
            };
            if partial && found.is_none() {
                found = Some(node);
            }
            found.is_none()
        });
        found
    }

    pub(super) fn range_fault(&self, e: &'m Expr, env: &Env<'m>, leaves: bool) -> Option<&'m Expr> {
        let mut found = None;
        self.fair_reach(e, env, false, leaves, 0, &mut |node, env, _| {
            let arithmetic = match &node.kind {
                Kind::Binary(op, ..) => {
                    matches!(op.as_str(), "+" | "-" | "*" | "\\div" | "%" | "^")
                }
                Kind::Unary(op, _) => op == "-",
                _ => false,
            };
            if arithmetic
                && found.is_none()
                && self.fair_int(node, env, 0).is_none()
                && !self.wide_arith(node, env)
            {
                found = Some(node);
            }
            found.is_none()
        });
        found
    }

    pub(super) fn fair_int(&self, e: &'m Expr, env: &Env<'m>, depth: usize) -> Option<i64> {
        if depth > 32 {
            return None;
        }
        let value = match &e.kind {
            Kind::Num(value) => *value,
            Kind::Name(name, args) if args.is_empty() => match lookup(env, name) {
                Some(Bind::Macro(value, defined)) => self.fair_int(value, defined, depth + 1)?,
                Some(_) => return None,
                None => match self.model.global(name, &e.at).ok()? {
                    Global::Const(_, Value::Int(value)) => *value,
                    Global::Def(def) if def.params.is_empty() => match &def.body {
                        DefBody::Expr(body) => self.fair_int(body, &None, depth + 1)?,
                        _ => return None,
                    },
                    _ => return None,
                },
            },
            Kind::Unary(op, a) if op == "-" => -self.fair_int(a, env, depth + 1)?,
            Kind::Binary(op, a, b) => {
                let a = self.fair_int(a, env, depth + 1)?;
                let b = self.fair_int(b, env, depth + 1)?;
                match op.as_str() {
                    "+" => a.checked_add(b)?,
                    "-" => a.checked_sub(b)?,
                    "*" => a.checked_mul(b)?,
                    "\\div" if b > 0 => a.div_euclid(b),
                    "%" if b > 0 => a.rem_euclid(b),
                    "^" if b >= 0 => a.checked_pow(u32::try_from(b).ok()?)?,
                    _ => return None,
                }
            }
            _ => return None,
        };
        (MIN..=MAX).contains(&value).then_some(value)
    }

    pub(super) fn fair_finite(&self, e: &'m Expr, env: &Env<'m>, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match &e.kind {
            Kind::SetEnum(_) => true,
            Kind::Binary(op, a, b) => match op.as_str() {
                ".." => true,
                "\\cup" => {
                    self.fair_finite(a, env, depth + 1) && self.fair_finite(b, env, depth + 1)
                }
                "\\cap" | "\\" => self.fair_finite(a, env, depth + 1),
                _ => false,
            },
            Kind::FnSet(a, b) => {
                self.fair_finite(a, env, depth + 1) && self.fair_finite(b, env, depth + 1)
            }
            Kind::Unary(op, a) if op == "SUBSET" => self.fair_finite(a, env, depth + 1),
            Kind::SetFilter(binder, _) => binder
                .domain
                .as_ref()
                .is_some_and(|domain| self.fair_finite(domain, env, depth + 1)),
            Kind::SetMap(_, binders) => binders.iter().all(|binder| {
                binder
                    .domain
                    .as_ref()
                    .is_some_and(|domain| self.fair_finite(domain, env, depth + 1))
            }),
            Kind::Name(name, args) => match lookup(env, name) {
                Some(Bind::Macro(value, defined)) => self.fair_finite(value, defined, depth + 1),
                Some(_) => false,
                None if name == "\\X" => args.iter().all(|a| self.fair_finite(a, env, depth + 1)),
                None if !args.is_empty() => false,
                None => match self.model.global(name, &e.at) {
                    Ok(Global::Const(_, Value::Set(_))) | Ok(Global::Var(_)) => true,
                    Ok(Global::Builtin(builtin)) => builtin == "BOOLEAN",
                    Ok(Global::Def(def)) => match &def.body {
                        DefBody::Expr(body) => self.fair_finite(body, &None, depth + 1),
                        _ => false,
                    },
                    _ => false,
                },
            },
            _ => false,
        }
    }
}
