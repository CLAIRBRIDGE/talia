use super::super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::super::scope::Global;
use super::Emitter;
use super::domains::{Locals, Pass, Scan, Source, Write};
use super::stmt::children;
use std::collections::HashMap;

impl<'m> Emitter<'m> {
    pub(super) fn init_sites(
        &self,
        e: &'m Expr,
        params: &[(&'m str, Option<usize>)],
        out: &mut Vec<(usize, Write<'m>)>,
        scan: &mut Scan<'m>,
        depth: usize,
    ) {
        if depth > 64 {
            scan.lost_all = true;
            return;
        }
        let param = |name: &str| {
            params
                .iter()
                .find(|(known, _)| *known == name)
                .map(|(_, variable)| *variable)
        };
        match &e.kind {
            Kind::Binary(op, lhs, rhs) if op == "=" || op == "\\in" => {
                let variable = match &lhs.kind {
                    Kind::Name(name, args) if args.is_empty() && param(name).is_some() => {
                        param(name).flatten()
                    }
                    _ => self.var_of(lhs, &None),
                };
                if let Some(variable) = variable {
                    let site = if op == "=" {
                        Write::Assign(rhs, Vec::new(), None)
                    } else {
                        Write::Member(rhs, Vec::new(), None)
                    };
                    out.push((variable, site));
                }
                self.init_sites(rhs, params, out, scan, depth + 1);
            }
            Kind::Name(name, args) if param(name).is_none() => {
                if let Ok(Global::Def(def)) = self.model.global(name, &e.at)
                    && let DefBody::Expr(body) = &def.body
                {
                    let inner: Vec<(&'m str, Option<usize>)> = def
                        .params
                        .iter()
                        .zip(args.iter().map(Some).chain(std::iter::repeat(None)))
                        .map(|((name, _), arg)| {
                            let variable = arg.and_then(|arg| match &arg.kind {
                                Kind::Name(outer, none)
                                    if none.is_empty() && param(outer).is_some() =>
                                {
                                    param(outer).flatten()
                                }
                                _ => self.var_of(arg, &None),
                            });
                            (name.as_str(), variable)
                        })
                        .collect();
                    let key = (
                        def.name.clone(),
                        inner.iter().map(|(_, variable)| *variable).collect(),
                    );
                    if !scan.init_seen.contains(&key) {
                        scan.init_seen.push(key);
                        self.init_sites(body, &inner, out, scan, depth + 1);
                    }
                }
                for arg in args {
                    self.init_sites(arg, params, out, scan, depth + 1);
                }
            }
            _ => {
                for child in children(e) {
                    self.init_sites(child, params, out, scan, depth + 1);
                }
            }
        }
    }

    pub(super) fn bind_names(
        &self,
        binder: &'m Binder,
        locals: &mut Locals<'m>,
        def: Option<&'m Def>,
    ) {
        match &binder.pattern {
            Pattern::Name(name) => {
                let sets = match &binder.domain {
                    Some(set) => self.supersets(set, &|name| is_local(locals, def, name), 0),
                    None => Vec::new(),
                };
                locals.push((name.as_str(), sets));
            }
            Pattern::Tuple(names) => {
                locals.extend(names.iter().map(|name| (name.as_str(), Vec::new())));
            }
        }
    }

    pub(super) fn scan(
        &self,
        e: &'m Expr,
        locals: &mut Locals<'m>,
        def: Option<&'m Def>,
        out: &mut Scan<'m>,
        depth: usize,
    ) {
        if depth > 200 {
            out.lost_all = true;
            return;
        }
        let local = |locals: &Locals<'m>, name: &str| is_local(locals, def, name);
        match &e.kind {
            Kind::Binary(op, lhs, rhs)
                if (op == "=" || op == "\\in") && matches!(lhs.kind, Kind::Prime(_)) =>
            {
                let Kind::Prime(inner) = &lhs.kind else {
                    unreachable!("a prime")
                };
                match self.prime_target(inner, &|name| local(locals, name)) {
                    Some(variable) => out.writes.push((
                        variable,
                        if op == "=" {
                            Write::Assign(rhs, locals.clone(), def)
                        } else {
                            Write::Member(rhs, locals.clone(), def)
                        },
                    )),
                    None => self.lose(inner, locals, def, out),
                }
                self.scan(inner, locals, def, out, depth + 1);
                self.scan(rhs, locals, def, out, depth + 1);
                return;
            }
            Kind::Prime(inner) => {
                if self
                    .prime_target(inner, &|name| local(locals, name))
                    .is_none()
                {
                    self.lose(inner, locals, def, out);
                }
            }
            Kind::Unchanged(_) => return,
            Kind::Name(name, args) if !local(locals, name) => {
                if let Ok(Global::Def(callee)) = self.model.global(name, &e.at)
                    && !callee.params.is_empty()
                {
                    out.args.entry(callee.name.clone()).or_default().push(
                        (args.len() == callee.params.len())
                            .then(|| (args.as_slice(), locals.clone(), def)),
                    );
                    for index in 0..callee.params.len() {
                        let source = match args.get(index) {
                            Some(arg) if args.len() == callee.params.len() => {
                                source_of(arg, locals, def)
                            }
                            _ => Source::Unknown,
                        };
                        out.calls
                            .entry((callee.name.clone(), index))
                            .or_default()
                            .push(source);
                        let Some(arg) = args.get(index) else { continue };
                        let key = (callee.name.clone(), index);
                        match &arg.kind {
                            Kind::Prime(inner) => {
                                match self.prime_target(inner, &|name| local(locals, name)) {
                                    Some(variable) => out.lost.push(variable),
                                    None => self.lose(inner, locals, def, out),
                                }
                            }
                            Kind::Name(name, none) if none.is_empty() => {
                                let outer = def.and_then(|def| {
                                    def.params
                                        .iter()
                                        .position(|(param, _)| param == name)
                                        .map(|at| (def.name.clone(), at))
                                });
                                match (outer, self.var_of(arg, &None)) {
                                    (Some(outer), _)
                                        if !locals.iter().any(|(known, _)| *known == name) =>
                                    {
                                        out.passes.push((key, Pass::Param(outer)));
                                    }
                                    (_, Some(variable)) if !local(locals, name) => {
                                        out.passes.push((key, Pass::Var(variable)));
                                    }
                                    _ => {}
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            Kind::Quant(_, binders, body) | Kind::FnCons(binders, body) => {
                let depth_before = locals.len();
                for binder in binders {
                    if let Some(set) = &binder.domain {
                        self.scan(set, locals, def, out, depth + 1);
                    }
                    self.bind_names(binder, locals, def);
                }
                self.scan(body, locals, def, out, depth + 1);
                locals.truncate(depth_before);
                return;
            }
            Kind::SetMap(body, binders) => {
                let depth_before = locals.len();
                for binder in binders {
                    if let Some(set) = &binder.domain {
                        self.scan(set, locals, def, out, depth + 1);
                    }
                    self.bind_names(binder, locals, def);
                }
                self.scan(body, locals, def, out, depth + 1);
                locals.truncate(depth_before);
                return;
            }
            Kind::Choose(binder, body) | Kind::SetFilter(binder, body) => {
                let depth_before = locals.len();
                if let Some(set) = &binder.domain {
                    self.scan(set, locals, def, out, depth + 1);
                }
                self.bind_names(binder, locals, def);
                self.scan(body, locals, def, out, depth + 1);
                locals.truncate(depth_before);
                return;
            }
            Kind::Let(defs, body) => {
                let depth_before = locals.len();
                for inner in defs {
                    let value = match &inner.body {
                        DefBody::Expr(value) | DefBody::Function(_, value) => value,
                        DefBody::Instance(_) => continue,
                    };
                    let before = locals.len();
                    locals.extend(
                        inner
                            .params
                            .iter()
                            .map(|(param, _)| (param.as_str(), Vec::new())),
                    );
                    if let DefBody::Function(binders, _) = &inner.body {
                        for binder in binders {
                            self.bind_names(binder, locals, def);
                        }
                    }
                    self.scan(value, locals, def, out, depth + 1);
                    locals.truncate(before);
                    locals.push((inner.name.as_str(), Vec::new()));
                }
                self.scan(body, locals, def, out, depth + 1);
                locals.truncate(depth_before);
                return;
            }
            Kind::Lambda(params, body) => {
                let depth_before = locals.len();
                locals.extend(params.iter().map(|param| (param.as_str(), Vec::new())));
                self.scan(body, locals, def, out, depth + 1);
                locals.truncate(depth_before);
                return;
            }
            _ => {}
        }
        for child in children(e) {
            self.scan(child, locals, def, out, depth + 1);
        }
    }

    fn prime_target(&self, inner: &'m Expr, local: &dyn Fn(&str) -> bool) -> Option<usize> {
        match &inner.kind {
            Kind::Name(name, args) if args.is_empty() && !local(name) => self.var_of(inner, &None),
            _ => None,
        }
    }

    fn lose(&self, inner: &'m Expr, locals: &Locals<'m>, def: Option<&'m Def>, out: &mut Scan<'m>) {
        if let (Kind::Name(name, args), Some(def)) = (&inner.kind, def)
            && args.is_empty()
            && !locals.iter().any(|(known, _)| *known == name)
            && let Some(index) = def.params.iter().position(|(param, _)| param == name)
        {
            out.primed_params.push((def.name.clone(), index));
            return;
        }
        if let Kind::Name(name, args) = &inner.kind
            && args.is_empty()
            && is_local(locals, def, name)
        {
            out.lost_all = true;
        }
    }
}

fn is_local(locals: &Locals<'_>, def: Option<&Def>, name: &str) -> bool {
    locals.iter().any(|(known, _)| *known == name)
        || def.is_some_and(|def| def.params.iter().any(|(param, _)| param == name))
}

fn source_of<'m>(arg: &'m Expr, locals: &Locals<'m>, def: Option<&'m Def>) -> Source<'m> {
    let Kind::Name(name, args) = &arg.kind else {
        return Source::Unknown;
    };
    if !args.is_empty() {
        return Source::Unknown;
    }
    if let Some((_, sets)) = locals.iter().rev().find(|(known, _)| *known == name) {
        return if sets.is_empty() {
            Source::Unknown
        } else {
            Source::Sets(sets.clone())
        };
    }
    match def.and_then(|def| {
        def.params
            .iter()
            .position(|(param, _)| param == name)
            .map(|index| (def, index))
    }) {
        Some((def, index)) => Source::Param(def.name.clone(), index),
        None => Source::Unknown,
    }
}

pub(super) fn resolve<'m>(
    calls: &HashMap<(String, usize), Vec<Source<'m>>>,
    key: &(String, usize),
    visiting: &mut Vec<(String, usize)>,
) -> Option<Vec<&'m Expr>> {
    if visiting.contains(key) {
        return Some(Vec::new());
    }
    visiting.push(key.clone());
    let mut sets = Vec::new();
    let mut result = Some(());
    for source in calls.get(key).map(Vec::as_slice).unwrap_or_default() {
        match source {
            Source::Sets(found) => sets.extend(found.iter().copied()),
            Source::Param(def, index) => match resolve(calls, &(def.clone(), *index), visiting) {
                Some(found) => sets.extend(found),
                None => result = None,
            },
            Source::Unknown => result = None,
        }
    }
    visiting.pop();
    result?;
    if sets.is_empty() && visiting.is_empty() {
        return None;
    }
    Some(sets)
}
