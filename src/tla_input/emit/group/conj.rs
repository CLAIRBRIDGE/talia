use super::super::super::ast::{DefBody, Expr, Kind};
use super::super::{Bind, Emitter, Env, lookup};
use super::arg::Binders;
use std::collections::BTreeMap;

type Body<'m> = (&'m Expr, Env<'m>, Vec<usize>);

impl<'m> Emitter<'m> {
    pub(super) fn conj_covered(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        table: &mut Binders<'m>,
        parts: &mut Vec<String>,
    ) -> bool {
        let (Some(step), Kind::Junction(true, items)) = (self.step_formula, &e.kind) else {
            return false;
        };
        let mut bodies = Vec::new();
        self.next_bodies(step, &None, table, &mut Vec::new(), &mut bodies, 0);
        for (body, defined, binders) in &bodies {
            let Kind::Junction(true, wanted) = &body.kind else {
                continue;
            };
            if wanted.len() != items.len() {
                continue;
            }
            let mut map = BTreeMap::new();
            let ok = items.iter().zip(wanted).all(|(c, d)| {
                self.same_action(c, env, d, defined, table, &mut map)
                    || self.sub_disjunction(c, env, d, defined, table, &mut map)
            });
            let free = binders
                .iter()
                .all(|binder| map.contains_key(binder) || table.nonempty[*binder]);
            if ok && free {
                for item in items {
                    self.called(item, env, parts);
                }
                return true;
            }
        }
        false
    }

    fn next_bodies(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        table: &mut Binders<'m>,
        bound: &mut Vec<usize>,
        out: &mut Vec<Body<'m>>,
        depth: usize,
    ) {
        if depth > 64 {
            return;
        }
        match &e.kind {
            Kind::Junction(false, items) => {
                for item in items {
                    self.next_bodies(item, env, table, bound, out, depth + 1);
                }
            }
            Kind::Junction(true, items) if items.len() == 1 => {
                self.next_bodies(&items[0], env, table, bound, out, depth + 1)
            }
            Kind::Quant(false, binders, body) => {
                let saved = bound.len();
                if let Some(inner) = self.bind_all(binders, env, table, bound) {
                    self.next_bodies(body, &inner, table, bound, out, depth + 1);
                }
                bound.truncate(saved);
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(env, name).cloned() {
                    if args.is_empty() {
                        self.next_bodies(value, &defined, table, bound, out, depth + 1);
                    }
                    return;
                }
                let Some(def) = self.action_def(e, env) else {
                    return;
                };
                let DefBody::Expr(body) = &def.body else {
                    return;
                };
                let inner = Self::params(def, args, env);
                out.push((body, inner.clone(), bound.clone()));
                self.next_bodies(body, &inner, table, bound, out, depth + 1);
            }
            _ => {}
        }
    }

    fn sub_disjunction(
        &self,
        c: &'m Expr,
        c_env: &Env<'m>,
        d: &'m Expr,
        d_env: &Env<'m>,
        table: &Binders<'m>,
        map: &mut BTreeMap<usize, usize>,
    ) -> bool {
        let Kind::Junction(false, wanted) = &d.kind else {
            return false;
        };
        let given: Vec<&'m Expr> = match &c.kind {
            Kind::Junction(false, items) => items.iter().collect(),
            _ => vec![c],
        };
        let mut at = 0;
        for part in given {
            let mut found = false;
            while at < wanted.len() {
                let mut trial = map.clone();
                at += 1;
                if self.same_action(part, c_env, &wanted[at - 1], d_env, table, &mut trial) {
                    *map = trial;
                    found = true;
                    break;
                }
            }
            if !found {
                return false;
            }
        }
        true
    }

    fn same_action(
        &self,
        c: &'m Expr,
        c_env: &Env<'m>,
        d: &'m Expr,
        d_env: &Env<'m>,
        table: &Binders<'m>,
        map: &mut BTreeMap<usize, usize>,
    ) -> bool {
        if let Kind::Name(name, args) = &c.kind
            && args.is_empty()
            && let Some(bind) = lookup(c_env, name)
        {
            return match bind {
                Bind::Macro(value, defined) => {
                    let defined = defined.clone();
                    self.same_action(value, &defined, d, d_env, table, map)
                }
                Bind::Name(text, _) => match (bound_id(text), self.next_id(d, d_env)) {
                    (Some(f), Some(n)) => {
                        let same_set = matches!((&table.domains[n], &table.domains[f]),
                            (Some(a), Some(b)) if a == b);
                        same_set && *map.entry(n).or_insert(f) == f
                    }
                    _ => false,
                },
                _ => false,
            };
        }
        if let Kind::Name(name, args) = &d.kind
            && args.is_empty()
            && let Some(bind) = lookup(d_env, name)
        {
            return match bind {
                Bind::Macro(value, defined) => {
                    let defined = defined.clone();
                    self.same_action(c, c_env, value, &defined, table, map)
                }
                _ => false,
            };
        }
        let same_node = match (&c.kind, &d.kind) {
            (Kind::Name(a, _), Kind::Name(b, _)) => a == b,
            (Kind::Num(a), Kind::Num(b)) => a == b,
            (Kind::Str(a), Kind::Str(b)) => a == b,
            (Kind::Bool(a), Kind::Bool(b)) => a == b,
            (Kind::Unary(a, _), Kind::Unary(b, _))
            | (Kind::Binary(a, _, _), Kind::Binary(b, _, _)) => a == b,
            (Kind::Junction(a, _), Kind::Junction(b, _)) => a == b,
            (Kind::Field(_, a), Kind::Field(_, b)) => a == b,
            (Kind::Quant(a, xs, _), Kind::Quant(b, ys, _)) => a == b && same_binders(xs, ys),
            (Kind::Record(xs), Kind::Record(ys)) | (Kind::RecordSet(xs), Kind::RecordSet(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|((a, _), (b, _))| a == b)
            }
            (Kind::Prime(_), Kind::Prime(_))
            | (Kind::Unchanged(_), Kind::Unchanged(_))
            | (Kind::Apply(..), Kind::Apply(..))
            | (Kind::Tuple(_), Kind::Tuple(_))
            | (Kind::SetEnum(_), Kind::SetEnum(_))
            | (Kind::If(..), Kind::If(..))
            | (Kind::FnSet(..), Kind::FnSet(..)) => true,
            (Kind::Except(_, xs), Kind::Except(_, ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|((p, _), (q, _))| same_steps(p, q))
            }
            _ => false,
        };
        let (xs, ys) = (
            super::super::stmt::children(c),
            super::super::stmt::children(d),
        );
        same_node
            && xs.len() == ys.len()
            && xs
                .iter()
                .zip(&ys)
                .all(|(x, y)| self.same_action(x, c_env, y, d_env, table, map))
    }

    fn next_id(&self, d: &'m Expr, env: &Env<'m>) -> Option<usize> {
        let Kind::Name(name, args) = &d.kind else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        match lookup(env, name)? {
            Bind::Name(text, _) => bound_id(text),
            Bind::Macro(value, defined) => {
                let defined = defined.clone();
                self.next_id(value, &defined)
            }
            _ => None,
        }
    }

    fn called(&self, e: &'m Expr, env: &Env<'m>, parts: &mut Vec<String>) {
        if let Some(def) = self.action_def(e, env) {
            if !parts.contains(&def.name) {
                parts.push(def.name.clone());
            }
            return;
        }
        if let Kind::Junction(_, items) = &e.kind {
            for item in items {
                self.called(item, env, parts);
            }
        }
    }
}

fn bound_id(text: &str) -> Option<usize> {
    text.strip_prefix('#')?.parse().ok()
}

fn same_binders(
    xs: &[super::super::super::ast::Binder],
    ys: &[super::super::super::ast::Binder],
) -> bool {
    xs.len() == ys.len()
        && xs
            .iter()
            .zip(ys)
            .all(|(x, y)| format!("{:?}", x.pattern) == format!("{:?}", y.pattern))
}

fn same_steps(
    p: &[super::super::super::ast::PathStep],
    q: &[super::super::super::ast::PathStep],
) -> bool {
    use super::super::super::ast::PathStep;
    p.len() == q.len()
        && p.iter().zip(q).all(|(a, b)| match (a, b) {
            (PathStep::Field(x), PathStep::Field(y)) => x == y,
            (PathStep::Index(x), PathStep::Index(y)) => x.len() == y.len(),
            _ => false,
        })
}
