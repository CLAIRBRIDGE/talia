use super::super::Refusal;
use super::super::ast::{Binder, DefBody, Expr, Kind, PathStep, Pattern};
use super::super::scope::Global;
use super::super::types::Ty;
use super::expr::{ATOM, Mode, Text, unreachable_at, wrap};
use super::{Bind, Emitter, Env, R, bind, lookup};
use std::cell::RefCell;
use std::collections::HashMap;

pub(super) const STOPS: &str = "whose body can reach a place where TLC stops";

#[derive(Default)]
pub struct Fns {
    stops: RefCell<HashMap<*const Expr, bool>>,
    pub(super) named: HashMap<*const Expr, (String, Option<String>)>,
}

#[derive(Clone)]
pub(super) struct Fun<'m> {
    pub key: *const Expr,
    pub name: String,
    pub(super) binders: &'m [Binder],
    pub(super) body: &'m Expr,
    pub(super) env: Env<'m>,
    pub(super) steps: Vec<Step<'m>>,
}

#[derive(Clone)]
pub(super) enum Step<'m> {
    Apply(&'m [Binder], Env<'m>, &'m [Expr], Env<'m>),
    Pair(&'m Expr, &'m Expr, Env<'m>),
}

impl<'m> Emitter<'m> {
    pub(super) fn fn_resolve(&self, f: &'m Expr, env: &Env<'m>, depth: u8) -> Option<Fun<'m>> {
        if depth > 16 {
            return None;
        }
        let function = |name: &str, binders: &'m [Binder], body: &'m Expr, env: &Env<'m>| Fun {
            key: body as *const Expr,
            name: name.into(),
            binders,
            body,
            env: env.clone(),
            steps: Vec::new(),
        };
        match &f.kind {
            Kind::Name(name, args) if args.is_empty() => match lookup(env, name) {
                Some(Bind::Macro(value, defined)) => self.named(name, value, defined, depth),
                Some(Bind::Function(def, defined)) => match &def.body {
                    DefBody::Function(binders, body) => {
                        Some(function(name, binders, body, defined))
                    }
                    _ => None,
                },
                Some(_) => None,
                None => match self.model.global(name, &f.at) {
                    Ok(Global::Def(def))
                        if def.params.is_empty() && !self.inf.recursive.contains(&def.name) =>
                    {
                        match &def.body {
                            DefBody::Expr(value) => self.named(&def.name, value, &None, depth),
                            DefBody::Function(binders, body)
                                if !super::super::infer::mentions(body, &def.name) =>
                            {
                                Some(function(&def.name, binders, body, &None))
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                },
            },
            Kind::FnCons(binders, body) => Some(function("[x \\in S |-> e]", binders, body, env)),
            Kind::Apply(g, keys) => {
                if let Kind::Binary(op, first, value) = &g.kind
                    && op == ":>"
                    && keys.len() == 1
                {
                    let mut fun = self.fn_resolve(value, env, depth + 1)?;
                    fun.steps
                        .insert(0, Step::Pair(&keys[0], first, env.clone()));
                    return Some(fun);
                }
                let outer = self.fn_resolve(g, env, depth + 1)?;
                let plain = outer.binders.len() == keys.len()
                    && outer.binders.iter().all(|binder| {
                        matches!(binder.pattern, Pattern::Name(_)) && binder.domain.is_some()
                    });
                if !plain {
                    return None;
                }
                let mut inner = outer.env.clone();
                for (binder, key) in outer.binders.iter().zip(keys) {
                    let Pattern::Name(bound) = &binder.pattern else {
                        return None;
                    };
                    inner = bind(&inner, bound, Bind::Macro(key, env.clone()));
                }
                let mut fun = self.fn_resolve(outer.body, &inner, depth + 1)?;
                let mut steps = outer.steps;
                steps.push(Step::Apply(outer.binders, outer.env, keys, env.clone()));
                steps.append(&mut fun.steps);
                Some(Fun {
                    key: outer.key,
                    name: outer.name,
                    steps,
                    ..fun
                })
            }
            _ => None,
        }
    }

    fn named(&self, name: &str, value: &'m Expr, env: &Env<'m>, depth: u8) -> Option<Fun<'m>> {
        let mut fun = self.fn_resolve(value, env, depth + 1)?;
        if matches!(value.kind, Kind::FnCons(..)) {
            fun.name = name.into();
        }
        Some(fun)
    }

    pub(super) fn fn_stopping(&self, f: &'m Expr, env: &Env<'m>) -> Option<Fun<'m>> {
        let fun = self.fn_resolve(f, env, 0)?;
        self.fn_can_stop(&fun).then_some(fun)
    }

    fn fn_can_stop(&self, fun: &Fun<'m>) -> bool {
        let module = fun.env.is_none() && fun.steps.is_empty();
        if module && let Some(known) = self.fns.stops.borrow().get(&fun.key) {
            return *known;
        }
        let stops = self.body_may_stop(fun.binders, fun.body, &fun.env);
        if module {
            self.fns.stops.borrow_mut().insert(fun.key, stops);
        }
        stops
    }

    fn fn_involves(&self, f: &'m Expr, env: &Env<'m>) -> bool {
        match &f.kind {
            Kind::If(_, a, b) => self.fn_involves(a, env) || self.fn_involves(b, env),
            Kind::Except(g, _) => self.fn_stopping(g, env).is_some(),
            _ => self.fn_stopping(f, env).is_some(),
        }
    }

    pub(super) fn fn_point(
        &mut self,
        e: &'m Expr,
        f: &'m Expr,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> Option<R<Text>> {
        if !matches!(self.ty_read(f), Ty::Map(..) | Ty::Seq(_)) || !self.fn_involves(f, env) {
            return None;
        }
        Some(self.fn_apply(e, f, args, env, mode))
    }

    fn fn_apply(
        &mut self,
        e: &'m Expr,
        f: &'m Expr,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        if let Kind::If(c, a, b) = &f.kind {
            let then = bind(env, "", Bind::Guard(c));
            let otherwise = bind(env, "", Bind::Guard(f));
            let c = self.ex(c, env, mode)?.0;
            let a = self.fn_branch(e, a, args, &then, mode)?.0;
            let b = self.fn_branch(e, b, args, &otherwise, mode)?.0;
            return Ok((format!("if {c} {{ {a} }} else {{ {b} }}"), 0));
        }
        if let Kind::Except(g, updates) = &f.kind {
            return self.fn_except(e, g, updates, args, env, mode);
        }
        match self.fn_stopping(f, env) {
            Some(fun) => self.fn_at(e, fun, args, env, mode),
            None => self.fn_plain(e, f, args, env, mode),
        }
    }

    fn fn_branch(
        &mut self,
        e: &'m Expr,
        f: &'m Expr,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        if self.fn_involves(f, env) {
            self.fn_apply(e, f, args, env, mode)
        } else {
            self.fn_plain(e, f, args, env, mode)
        }
    }

    fn fn_plain(
        &mut self,
        e: &'m Expr,
        f: &'m Expr,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let f_text = wrap(self.ex(f, env, mode)?, ATOM);
        match (self.ty_read(f), args) {
            (Ty::Map(..), _) => Ok((
                format!("{f_text}[{}]", self.key_text(args, env, mode)?),
                ATOM,
            )),
            (Ty::Seq(_), [index]) => {
                let index = wrap(self.ex(index, env, mode)?, 9);
                Ok((format!("{f_text}[{index} - 1]"), ATOM))
            }
            _ => Err(Refusal::unsupported(e.at.clone(), "f[x] on this value")),
        }
    }

    fn fn_at(
        &mut self,
        e: &'m Expr,
        fun: Fun<'m>,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        if let Some(call) = self.fn_named_call(&fun, args, env, mode)? {
            return Ok(call);
        }
        let mut tests = Vec::new();
        for step in &fun.steps {
            match step {
                Step::Apply(binders, defined, keys, keys_env) => {
                    for (binder, key) in binders.iter().zip(*keys) {
                        let key = self.ex(key, keys_env, mode)?;
                        let domain = binder.domain.as_ref().expect("a plain binder");
                        tests.push(wrap(self.membership(key, domain, defined, mode)?, 5));
                    }
                }
                Step::Pair(key, first, at_env) => {
                    let key = wrap(self.ex(key, at_env, mode)?, 6);
                    let first = wrap(self.ex(first, at_env, mode)?, 6);
                    tests.push(format!("{key} == {first}"));
                }
            }
        }
        let body_env = self.fn_keys(e, &fun, args, env, mode, &mut tests)?;
        let value = self.ex(fun.body, &body_env, mode)?.0;
        let outside = unreachable_at(
            &e.at,
            &format!("the key is not in the DOMAIN of {}", fun.name),
        );
        Ok((
            format!(
                "if {} {{ {value} }} else {{ {outside} }}",
                tests.join(" && ")
            ),
            0,
        ))
    }

    fn fn_keys(
        &mut self,
        e: &'m Expr,
        fun: &Fun<'m>,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
        tests: &mut Vec<String>,
    ) -> R<Env<'m>> {
        let shape = || {
            let what = format!(
                "the function {}, {STOPS}, applied with keys of this shape (owner verdict V10)",
                fun.name
            );
            Err(Refusal::unsupported(e.at.clone(), &what))
        };
        if fun.binders.iter().any(|binder| binder.domain.is_none()) {
            return shape();
        }
        let args: &'m [Expr] = match args {
            [one]
                if fun.binders.len() > 1 || matches!(fun.binders[0].pattern, Pattern::Tuple(_)) =>
            {
                match &one.kind {
                    Kind::Tuple(items) => items,
                    _ => args,
                }
            }
            _ => args,
        };
        let mut inner = fun.env.clone();
        match (fun.binders, args) {
            ([binder], _) if matches!(&binder.pattern, Pattern::Tuple(names) if names.len() == args.len()) =>
            {
                let Pattern::Tuple(names) = &binder.pattern else {
                    unreachable!("a tuple binder");
                };
                let key = format!("({})", self.key_text(args, env, mode)?);
                let domain = binder.domain.as_ref().expect("a domain");
                tests.push(wrap(
                    self.membership((key, ATOM), domain, &fun.env, mode)?,
                    5,
                ));
                for (name, arg) in names.iter().zip(args) {
                    inner = bind(&inner, name, Bind::Macro(arg, env.clone()));
                }
            }
            (binders, _)
                if binders.len() == args.len()
                    && binders
                        .iter()
                        .all(|b| matches!(b.pattern, Pattern::Name(_))) =>
            {
                for (binder, arg) in binders.iter().zip(args) {
                    let Pattern::Name(name) = &binder.pattern else {
                        unreachable!("a plain binder");
                    };
                    let key = self.ex(arg, env, mode)?;
                    let domain = binder.domain.as_ref().expect("a domain");
                    tests.push(wrap(self.membership(key, domain, &fun.env, mode)?, 5));
                    inner = bind(&inner, name, Bind::Macro(arg, env.clone()));
                }
            }
            (binders, [key]) => {
                let key = wrap(self.ex(key, env, mode)?, ATOM);
                let names: Vec<&String> = match binders {
                    [binder] => match &binder.pattern {
                        Pattern::Tuple(names) => names.iter().collect(),
                        Pattern::Name(_) => return shape(),
                    },
                    _ => {
                        let mut names = Vec::new();
                        for binder in binders {
                            let Pattern::Name(name) = &binder.pattern else {
                                return shape();
                            };
                            names.push(name);
                        }
                        names
                    }
                };
                if binders.len() == 1 {
                    let domain = binders[0].domain.as_ref().expect("a domain");
                    let test = self.membership((key.clone(), ATOM), domain, &fun.env, mode)?;
                    tests.push(wrap(test, 5));
                } else {
                    for (position, binder) in binders.iter().enumerate() {
                        let part = (format!("{key}.{position}"), ATOM);
                        let domain = binder.domain.as_ref().expect("a domain");
                        tests.push(wrap(self.membership(part, domain, &fun.env, mode)?, 5));
                    }
                }
                for (position, name) in names.into_iter().enumerate() {
                    let part = Bind::Name(format!("{key}.{position}"), Vec::new());
                    inner = bind(&inner, name, part);
                }
            }
            _ => return shape(),
        }
        Ok(inner)
    }

    fn fn_except(
        &mut self,
        e: &'m Expr,
        g: &'m Expr,
        updates: &'m [(Vec<PathStep>, Expr)],
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let fun = self.fn_stopping(g, env).expect("fn_involves found it");
        let plain = fun.steps.is_empty()
            && matches!(fun.binders, [binder] if matches!(binder.pattern, Pattern::Name(_)));
        let ([(path, value)], [key]) = (updates, args) else {
            return self.fn_except_shape(e, &fun.name);
        };
        let ([PathStep::Index(at)], true) = (path.as_slice(), plain) else {
            return self.fn_except_shape(e, &fun.name);
        };
        let [at] = at.as_slice() else {
            return self.fn_except_shape(e, &fun.name);
        };
        let domain = fun.binders[0].domain.as_ref().expect("a plain binder");
        let at_text = self.ex(at, env, mode)?;
        let inside = wrap(
            self.membership(at_text.clone(), domain, &fun.env, mode)?,
            10,
        );
        let old = self.fn_at(e, fun.clone(), std::slice::from_ref(at), env, mode)?;
        let new = self.ex(
            value,
            &bind(env, "@", Bind::At(wrap(old.clone(), ATOM))),
            mode,
        )?;
        let read = self.fn_at(e, fun, args, env, mode)?;
        let key = wrap(self.ex(key, env, mode)?, 6);
        let old = wrap(old, 6);
        let here = format!("{key} == {} && {inside}", wrap(at_text, 6));
        let never = unreachable_at(&e.at, "a value differs from itself");
        Ok((
            format!(
                "if !{inside} || {old} == {old} {{ if {here} {{ {} }} else {{ {} }} }} else {{ {never} }}",
                new.0, read.0
            ),
            0,
        ))
    }

    fn fn_except_shape(&self, e: &Expr, name: &str) -> R<Text> {
        let what = format!(
            "an EXCEPT of this shape on the function {name}, {STOPS}, applied (owner verdict V10)"
        );
        Err(Refusal::unsupported(e.at.clone(), &what))
    }
}
