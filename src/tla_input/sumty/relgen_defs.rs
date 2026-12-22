use super::super::ast::{Binder, Def, DefBody, Expr, Kind, PathStep};
use super::super::load::Model;
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::decl::Tables;
use super::graph::{Cls, Compare, CompareKind, React, Step};
use super::relgen::{DefCls, Gen, R, id, refuse};
use super::ty::Head;
use std::collections::BTreeSet;

impl<'m> Gen<'m> {
    pub(super) fn record(&mut self, fields: &'m [(String, Expr)], at: &Place, set: bool) -> R<Cls> {
        let mut sorted: Vec<&(String, Expr)> = fields.iter().collect();
        sorted.sort_by(|a, b| a.0.cmp(&b.0));
        let names: BTreeSet<String> = sorted.iter().map(|(name, _)| name.clone()).collect();
        if names.len() != sorted.len() {
            return Err(Refusal::syntax(at.clone(), "a field twice"));
        }
        let mut comps = Vec::new();
        for (_, value) in sorted {
            let vc = self.expr(value)?;
            let comp = self.g.fresh();
            if set {
                self.lazy_reads.insert(id(value), "a field set of [f : S]");
                let elem = self.need(value, vc, Head::Set)[0];
                self.g.flow(elem, comp, &value.at, None);
            } else {
                self.g.flow(vc, comp, &value.at, Some(id(value)));
            }
            comps.push(comp);
        }
        Ok(self.g.with_head(Head::Record(names), comps, at))
    }

    pub fn function(&mut self, binders: &'m [Binder], body: &'m Expr, at: &Place) -> R<Cls> {
        let mark = self.read_domains.len();
        let mut keys = Vec::new();
        let mut bound = 0;
        for binder in binders {
            keys.push(self.bind(binder)?);
            bound += Self::names(binder);
        }
        let result = self.expr(body);
        self.locals.truncate(self.locals.len() - bound);
        self.read_domains.truncate(mark);
        let bc = result?;
        let key = if keys.len() == 1 {
            keys[0]
        } else {
            self.g.with_head(Head::Tuple(keys.len()), keys, at)
        };
        let value = self.g.fresh();
        self.g.flow(bc, value, &body.at, Some(id(body)));
        Ok(self.g.with_head(Head::Map, vec![key, value], at))
    }

    pub(super) fn except(
        &mut self,
        f: &'m Expr,
        updates: &'m [(Vec<PathStep>, Expr)],
        at: &Place,
    ) -> R<Cls> {
        let fc = self.expr(f)?;
        let result = self.g.fresh();
        self.g.flow(fc, result, &f.at, Some(id(f)));
        for (path, value) in updates {
            let mut current = result;
            for step in path {
                let child = self.g.fresh();
                let step = match step {
                    PathStep::Index(args) => {
                        let mut classes = Vec::new();
                        for arg in args {
                            classes.push((self.expr(arg)?, id(arg)));
                        }
                        Step::Index(classes)
                    }
                    PathStep::Field(name) => Step::Field(name.clone()),
                };
                self.g.reacts.push(React::Sub {
                    parent: current,
                    step,
                    child,
                    at: at.clone(),
                });
                current = child;
            }
            self.locals.push(("@".into(), current));
            let vc = self.expr(value);
            self.locals.pop();
            let vc = vc?;
            self.g.flow(vc, current, &value.at, Some(id(value)));
        }
        Ok(result)
    }

    pub(super) fn let_in(&mut self, defs: &'m [Def], body: &'m Expr) -> R<Cls> {
        let mark = self.locals.len();
        for def in defs {
            if !def.params.is_empty() || def.symbol {
                self.locals.truncate(mark);
                return refuse(&def.at, "a LET definition with parameters (census OP10)");
            }
            let class = match &def.body {
                DefBody::Expr(value) => match self.shifted(value) {
                    Ok(class) => class,
                    Err(refusal) => {
                        self.locals.truncate(mark);
                        return Err(refusal);
                    }
                },
                DefBody::Function(..) => {
                    self.locals.truncate(mark);
                    return refuse(
                        &def.at,
                        "a LET function (not supported yet for a model that declares a sum)",
                    );
                }
                DefBody::Instance(_) => {
                    self.locals.truncate(mark);
                    return refuse(
                        &def.at,
                        "a LET INSTANCE (not supported yet for a model that declares a sum)",
                    );
                }
            };
            if let DefBody::Expr(value) = &def.body {
                self.let_values.push((self.locals.len(), value));
            }
            self.locals.push((def.name.clone(), class));
            self.lets.push((def.name.clone(), def.at.clone(), class));
        }
        let result = self.expr(body);
        self.locals.truncate(mark);
        self.let_values.retain(|(index, _)| *index < mark);
        result
    }

    pub(super) fn name(&mut self, e: &'m Expr, name: &str, args: &'m [Expr]) -> R<Cls> {
        if args.is_empty()
            && let Some(c) = self.local(name)
        {
            let index = self.locals.iter().rposition(|(known, _)| known == name);
            if let Some((_, value)) = self.let_values.iter().find(|(i, _)| Some(*i) == index) {
                self.let_uses.insert(id(e), value);
            } else if let Some((def, at)) = self.param_index(name)
                && index == Some(at)
            {
                self.param_uses.insert(id(e), (def, at));
            }
            return Ok(c);
        }
        let model: &'m Model = self.model;
        let tables: &'m Tables = self.tables;
        match model.global(name, &e.at)? {
            Global::Var(index) => Ok(self.vars[index]),
            Global::Const(..) => match tables.consts.get(name) {
                Some(ty) => Ok(self.seed(ty, &e.at)),
                None => refuse(
                    &e.at,
                    &format!(
                        "the cfg value of {name} (not supported yet for a model that declares a sum)"
                    ),
                ),
            },
            Global::Def(def) => self.call(e, def, args),
            Global::Builtin(builtin) => self.builtin(e, builtin, args),
        }
    }

    pub(super) fn param_index(&self, name: &str) -> Option<(String, usize)> {
        let def = self.current.last()?;
        let index = self
            .model
            .defs
            .get(def)?
            .params
            .iter()
            .position(|(param, _)| param == name)?;
        Some((def.clone(), index))
    }

    fn call(&mut self, e: &'m Expr, def: &'m Def, args: &'m [Expr]) -> R<Cls> {
        if def.params.len() != args.len() {
            return refuse(
                &e.at,
                &format!("{} called with {} arguments", def.name, args.len()),
            );
        }
        let classes = self.def(def)?;
        self.call_args
            .entry(def.name.clone())
            .or_default()
            .push(args);
        for (index, arg) in args.iter().enumerate() {
            let ac = self.shifted(arg)?;
            let primed_var = matches!(&arg.kind, Kind::Prime(inner) if matches!(&inner.kind, Kind::Name(n, a) if a.is_empty() && self.model.variables.iter().any(|(v, _)| v == n)));
            if primed_var {
                self.g.eq(classes.params[index], ac, &arg.at);
            } else {
                self.g
                    .flow(ac, classes.params[index], &arg.at, Some(id(arg)));
            }
        }
        if args.is_empty() {
            self.uses.insert(id(e), def.name.clone());
        }
        Ok(classes.result)
    }

    pub fn def(&mut self, def: &'m Def) -> R<DefCls> {
        if let Some(known) = self.defs.get(&def.name) {
            return Ok(known.clone());
        }
        if let Some(provisional) = self.started.get(&def.name) {
            return Ok(provisional.clone());
        }
        let sig = self.tables.sigs.get(&def.name).cloned();
        let params: Vec<Cls> = (0..def.params.len())
            .map(|index| {
                match sig.as_ref().and_then(|(params, _, at)| {
                    params
                        .get(index)
                        .cloned()
                        .flatten()
                        .map(|ty| (ty, at.clone()))
                }) {
                    Some((ty, at)) => self.g.freeze(&ty, &at),
                    None => self.g.fresh(),
                }
            })
            .collect();
        let provisional = DefCls {
            params,
            result: self.g.fresh(),
        };
        self.started.insert(def.name.clone(), provisional.clone());
        let saved = std::mem::replace(
            &mut self.locals,
            def.params
                .iter()
                .map(|(name, _)| name.clone())
                .zip(provisional.params.iter().copied())
                .collect(),
        );
        self.current.push(def.name.clone());
        let domains = std::mem::take(&mut self.read_domains);
        let lets = std::mem::take(&mut self.let_values);
        let primes = std::mem::replace(&mut self.prime_depth, 0);
        let body = match &def.body {
            DefBody::Expr(body) => self.expr(body),
            DefBody::Function(binders, body) => self.function(binders, body, &def.at),
            DefBody::Instance(_) => refuse(&def.at, "a named INSTANCE (census INST2)"),
        };
        self.current.pop();
        self.read_domains = domains;
        self.let_values = lets;
        self.prime_depth = primes;
        self.locals = saved;
        self.started.remove(&def.name);
        let body = body?;
        self.g.eq(provisional.result, body, &def.at);
        if let Some((_, Some(result), at)) = &sig {
            let frozen = self.g.freeze(result, at);
            self.g.eq(provisional.result, frozen, at);
        }
        self.defs.insert(def.name.clone(), provisional.clone());
        Ok(provisional)
    }

    pub fn compare(
        &mut self,
        a: (&'m Expr, Cls),
        b: (&'m Expr, Cls),
        kind: CompareKind,
        at: &Place,
    ) {
        self.g.compares.push(Compare {
            a: (a.1, id(a.0)),
            b: (b.1, id(b.0)),
            kind,
            at: at.clone(),
        });
    }
}
