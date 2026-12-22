use super::super::ast::{Def, DefBody, Expr, Kind};
use super::super::scope::Global;
use super::Emitter;
use super::dom_sets::mentions;
use super::domains::{Locals, Shape};

type Visiting = Vec<(String, usize)>;

impl<'m> Emitter<'m> {
    pub(super) fn param_read(&self, def: &'m Def, f: usize, set: usize) -> bool {
        match self.param_domain(def, f, &mut Vec::new()) {
            Ok(Some(domain)) => self.param_within(def, set, domain, &mut Vec::new()),
            _ => false,
        }
    }

    pub(super) fn param_fn(
        &self,
        f: &'m Expr,
        def: Option<&'m Def>,
        lets: &[super::stops::Let<'m>],
        env: &super::Env<'m>,
    ) -> Option<&'m Expr> {
        let Kind::Name(name, args) = &f.kind else {
            return None;
        };
        if !args.is_empty() || lets.iter().any(|known| known.0 == name) {
            return None;
        }
        if let Some(bind) = super::lookup(env, name) {
            return match bind {
                super::Bind::Name(_, sets) => sets.iter().find_map(|set| self.fn_domain(set, 0)),
                _ => None,
            };
        }
        let def = def?;
        let index = def.params.iter().position(|(param, _)| param == name)?;
        match self.param_domain(def, index, &mut Vec::new()) {
            Ok(Some(domain)) => Some(domain),
            _ => None,
        }
    }

    pub(super) fn param_bound(&self, def: &'m Def, index: usize, depth: usize) -> bool {
        let Some(calls) = self.live_calls(def) else {
            return false;
        };
        depth < 16
            && !calls.is_empty()
            && calls.iter().all(
                |(args, locals, caller)| match args.get(index).map(|a| &a.kind) {
                    Some(Kind::Name(name, none)) if none.is_empty() => {
                        locals.iter().any(|(known, _)| *known == name)
                            || caller.is_some_and(|caller| {
                                caller
                                    .params
                                    .iter()
                                    .position(|(p, _)| p == name)
                                    .is_some_and(|at| {
                                        caller.name != def.name
                                            && self.param_bound(caller, at, depth + 1)
                                    })
                            })
                            || matches!(self.model.global(name, &def.at), Ok(Global::Const(..)))
                    }
                    _ => false,
                },
            )
    }

    fn live_calls(&self, def: &'m Def) -> Option<Vec<(&'m [Expr], Locals<'m>, Option<&'m Def>)>> {
        let mut out = Vec::new();
        for call in self.domains().args.get(&def.name).into_iter().flatten() {
            let (args, locals, caller) = call.clone()?;
            if caller.is_some_and(|caller| self.dead_def(&caller.name)) {
                continue;
            }
            out.push((args, locals, caller));
        }
        Some(out)
    }

    fn param_domain(
        &self,
        def: &'m Def,
        index: usize,
        visiting: &mut Visiting,
    ) -> Result<Option<&'m Expr>, ()> {
        let key = (def.name.clone(), index);
        if visiting.contains(&key) {
            return Ok(None);
        }
        let calls = self.live_calls(def).ok_or(())?;
        visiting.push(key);
        let mut found: Option<&'m Expr> = None;
        let mut result = Ok(());
        for (args, locals, caller) in &calls {
            match self.arg_domain(&args[index], locals, *caller, visiting) {
                Ok(None) => {}
                Ok(Some(domain)) => match found {
                    Some(known) if !self.same(known, domain) => result = Err(()),
                    _ => found = Some(domain),
                },
                Err(()) => result = Err(()),
            }
        }
        visiting.pop();
        result.map(|()| found)
    }

    fn arg_domain(
        &self,
        arg: &'m Expr,
        locals: &Locals<'m>,
        caller: Option<&'m Def>,
        visiting: &mut Visiting,
    ) -> Result<Option<&'m Expr>, ()> {
        let Kind::Name(name, args) = &arg.kind else {
            return Err(());
        };
        if !args.is_empty() {
            return Err(());
        }
        if let Some((_, sets)) = locals.iter().rev().find(|(known, _)| *known == name) {
            let mut found: Option<&'m Expr> = None;
            for set in sets {
                let domain = self.fn_domain(set, 0).ok_or(())?;
                match found {
                    Some(known) if !self.same(known, domain) => return Err(()),
                    _ => found = Some(domain),
                }
            }
            return found.map(Some).ok_or(());
        }
        if let Some(caller) = caller
            && let Some(index) = caller.params.iter().position(|(param, _)| param == name)
        {
            return self.param_domain(caller, index, visiting);
        }
        match self.model.global(name, &arg.at) {
            Ok(Global::Def(def)) if matches!(def.body, DefBody::Function(..)) => {
                match self.function_domain(def) {
                    Some(domain) => Ok(Some(domain)),
                    None => Err(()),
                }
            }
            Ok(Global::Var(variable)) => match self.var_shape(variable) {
                Shape::Fn(sets, _) if sets.len() == 1 => Ok(Some(sets[0])),
                _ => Err(()),
            },
            _ => Err(()),
        }
    }

    fn function_domain(&self, def: &'m Def) -> Option<&'m Expr> {
        let DefBody::Function(binders, _) = &def.body else {
            return None;
        };
        match binders.as_slice() {
            [binder] => binder.domain.as_ref().filter(|set| self.closed(set)),
            _ => None,
        }
    }

    fn fn_domain(&self, set: &'m Expr, depth: usize) -> Option<&'m Expr> {
        if depth > 16 {
            return None;
        }
        match &set.kind {
            Kind::FnSet(domain, _) if self.closed(domain) => Some(domain),
            Kind::SetFilter(binder, _) => self.fn_domain(binder.domain.as_ref()?, depth + 1),
            Kind::Name(..) => self.fn_domain(self.zero_def(set)?, depth + 1),
            _ => None,
        }
    }

    fn param_within(
        &self,
        def: &'m Def,
        index: usize,
        domain: &'m Expr,
        visiting: &mut Visiting,
    ) -> bool {
        let key = (def.name.clone(), index);
        if visiting.contains(&key) {
            return true;
        }
        let Some(calls) = self.live_calls(def) else {
            return false;
        };
        visiting.push(key);
        let all = calls.iter().all(|(args, locals, caller)| {
            self.elems_within(&args[index], locals, *caller, domain, visiting, 0)
        });
        visiting.pop();
        all
    }

    fn elems_within(
        &self,
        arg: &'m Expr,
        locals: &Locals<'m>,
        caller: Option<&'m Def>,
        domain: &'m Expr,
        visiting: &mut Visiting,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        let local = |name: &str| {
            locals.iter().any(|(known, _)| *known == name)
                || caller.is_some_and(|def| def.params.iter().any(|(param, _)| param == name))
        };
        if !mentions(arg, &local) && self.closed(arg) {
            return self.within(arg, domain, 0);
        }
        match &arg.kind {
            Kind::Name(name, args) if args.is_empty() => {
                if let Some((_, sets)) = locals.iter().rev().find(|(known, _)| *known == name) {
                    return !sets.is_empty()
                        && sets.iter().all(|set| match &set.kind {
                            Kind::Unary(op, inner) if op == "SUBSET" => {
                                self.within(inner, domain, 0)
                            }
                            _ => false,
                        });
                }
                match caller.and_then(|def| {
                    def.params
                        .iter()
                        .position(|(param, _)| param == name)
                        .map(|index| (def, index))
                }) {
                    Some((def, index)) => self.param_within(def, index, domain, visiting),
                    None => false,
                }
            }
            Kind::Binary(op, a, _) if op == "\\" => {
                self.elems_within(a, locals, caller, domain, visiting, depth + 1)
            }
            Kind::Binary(op, a, b) if op == "\\cap" => {
                self.elems_within(a, locals, caller, domain, visiting, depth + 1)
                    || self.elems_within(b, locals, caller, domain, visiting, depth + 1)
            }
            Kind::SetFilter(binder, _) => binder.domain.as_ref().is_some_and(|set| {
                self.elems_within(set, locals, caller, domain, visiting, depth + 1)
            }),
            _ => false,
        }
    }

    pub(super) fn dead_def(&self, name: &str) -> bool {
        let cfg = std::fs::read_to_string(&self.model.cfg.file).unwrap_or_else(|_| name.into());
        if cfg
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '!'))
            .any(|word| word == name)
        {
            return false;
        }
        let named = |e: &Expr| mentions(e, &|known| known == name);
        let in_defs = self.model.defs.values().any(|def| {
            def.name != name
                && match &def.body {
                    DefBody::Expr(body) => named(body),
                    DefBody::Function(binders, body) => {
                        named(body)
                            || binders
                                .iter()
                                .any(|binder| binder.domain.as_ref().is_some_and(named))
                    }
                    DefBody::Instance(instance) => instance.with.iter().any(|(_, e)| named(e)),
                }
        });
        !in_defs
            && !self.model.assumes.iter().any(|(_, e)| named(e))
            && !self.model.measures.values().any(named)
    }
}
