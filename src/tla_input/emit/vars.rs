use super::super::ast::{DefBody, Expr, Kind};
use super::super::scope::Global;
use super::stmt::{Path, children};
use super::{Bind, Emitter, Env, R, bind, lookup};

fn refuse<T>(at: &super::super::Place, what: &str) -> R<T> {
    Err(super::super::Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub fn var_of(&self, e: &Expr, env: &Env<'m>) -> Option<usize> {
        let Kind::Name(name, args) = &e.kind else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        if let Some(local) = lookup(env, name) {
            return match local {
                Bind::Macro(value, defined) => self.var_of(value, defined),
                _ => None,
            };
        }
        match self.model.global(name, &e.at).ok()? {
            Global::Var(index) => Some(index),
            Global::Def(def) if def.params.is_empty() => match &def.body {
                DefBody::Expr(body) => self.var_of(body, &None),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn primed_var(&self, e: &Expr, env: &Env<'m>) -> Option<usize> {
        match &e.kind {
            Kind::Prime(inner) => self.var_of(inner, env),
            Kind::Name(name, args) if args.is_empty() => match lookup(env, name) {
                Some(Bind::Macro(value, defined)) => self.primed_var(value, defined),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn unchanged(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        path: &Path,
    ) -> R<(Path, Vec<String>)> {
        let mut variables = Vec::new();
        self.unchanged_vars(e, env, &mut variables)?;
        let mut next = path.clone();
        let mut guards = Vec::new();
        for variable in variables {
            let name = self.global[&self.model.variables[variable].0].clone();
            match &next.values[variable] {
                Some(value) => guards.push(format!("{value} == {name}")),
                None => next = next.set(variable, name, false),
            }
        }
        Ok((next, guards))
    }

    pub fn unchanged_vars(&self, e: &'m Expr, env: &Env<'m>, out: &mut Vec<usize>) -> R<()> {
        if let Some(variable) = self.var_of(e, env) {
            out.push(variable);
            return Ok(());
        }
        match &e.kind {
            Kind::Tuple(items) => {
                for item in items {
                    self.unchanged_vars(item, env, out)?;
                }
                Ok(())
            }
            Kind::Name(name, args) if args.is_empty() => match lookup(env, name).cloned() {
                Some(Bind::Macro(value, defined)) => self.unchanged_vars(value, &defined, out),
                Some(_) => refuse(&e.at, "UNCHANGED of a bound name"),
                None => match self.model.global(name, &e.at)? {
                    Global::Def(def) => match &def.body {
                        DefBody::Expr(body) if def.params.is_empty() => {
                            self.unchanged_vars(body, &None, out)
                        }
                        _ => refuse(&e.at, "UNCHANGED of this definition"),
                    },
                    _ => refuse(&e.at, "UNCHANGED of a constant"),
                },
            },
            _ => refuse(
                &e.at,
                "UNCHANGED of an expression that is not a tuple of variables",
            ),
        }
    }

    pub(super) fn writes(&self, e: &'m Expr, env: &Env<'m>, path: &Path) -> bool {
        match &e.kind {
            Kind::Prime(inner) | Kind::Unchanged(inner) => {
                let mut found = Vec::new();
                self.vars_in(inner, env, &mut found, 0);
                found.iter().any(|variable| !path.determined(*variable))
            }
            Kind::Name(name, args) => {
                if args.iter().any(|arg| self.writes(arg, env, path)) {
                    return true;
                }
                match lookup(env, name).cloned() {
                    Some(Bind::Macro(value, defined)) => self.writes(value, &defined, path),
                    Some(_) => false,
                    None => match self.model.global(name, &e.at) {
                        Ok(Global::Def(def)) => {
                            let level = self.inf.defs.get(&def.name).map_or(0, |ty| ty.level);
                            let DefBody::Expr(body) = &def.body else {
                                return false;
                            };
                            if level < 2 {
                                return false;
                            }
                            let mut inner: Env<'m> = None;
                            for ((param, _), arg) in def.params.iter().zip(args) {
                                inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                            }
                            self.writes(body, &inner, path)
                        }
                        _ => false,
                    },
                }
            }
            Kind::Let(defs, body) => {
                let mut inner = env.clone();
                for def in defs {
                    if let DefBody::Expr(value) = &def.body {
                        inner = bind(&inner, &def.name, Bind::Macro(value, inner.clone()));
                    }
                }
                self.writes(body, &inner, path)
            }
            Kind::Enabled(_) => false,
            _ => children(e)
                .into_iter()
                .any(|child| self.writes(child, env, path)),
        }
    }

    pub(super) fn vars_in(&self, e: &'m Expr, env: &Env<'m>, out: &mut Vec<usize>, depth: usize) {
        if depth > 200 {
            return;
        }
        if let Kind::Name(name, args) = &e.kind {
            for arg in args {
                self.vars_in(arg, env, out, depth + 1);
            }
            match lookup(env, name).cloned() {
                Some(Bind::Macro(value, defined)) => self.vars_in(value, &defined, out, depth + 1),
                Some(_) => {}
                None => match self.model.global(name, &e.at) {
                    Ok(Global::Var(index)) => out.push(index),
                    Ok(Global::Def(def)) => {
                        let mut inner: Env<'m> = None;
                        for ((param, _), arg) in def.params.iter().zip(args) {
                            inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                        }
                        let body = match &def.body {
                            DefBody::Expr(body) | DefBody::Function(_, body) => body,
                            DefBody::Instance(_) => return,
                        };
                        self.vars_in(body, &inner, out, depth + 1);
                    }
                    _ => {}
                },
            }
            return;
        }
        for child in children(e) {
            self.vars_in(child, env, out, depth + 1);
        }
    }
}
