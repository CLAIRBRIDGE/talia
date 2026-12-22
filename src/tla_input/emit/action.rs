use super::super::ast::{DefBody, Expr, Kind};
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::expr::{ATOM, Mode, unreachable_at, wrap};
use super::stmt::{Path, Stmt};
use super::{Bind, Emitter, Env, R, bind, lookup};

pub(super) mod output_call;
mod unset;

pub type Item<'m> = (&'m Expr, Env<'m>);

const CHANGED: &str = "<<A>>_v";

pub struct Ctx {
    pub init: bool,
    pub origin: Place,
}

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub fn steps(&mut self, items: &[Item<'m>], path: &Path, ctx: &Ctx) -> R<Vec<Stmt>> {
        crate::stack::maybe_grow(|| self.steps_inner(items, path, ctx))
    }

    fn steps_inner(&mut self, items: &[Item<'m>], path: &Path, ctx: &Ctx) -> R<Vec<Stmt>> {
        let Some(((e, env), rest)) = items.split_first() else {
            return self.finish(path, ctx);
        };
        let (e, env) = (*e, env.clone());
        if let Some(Bind::At(_)) = lookup(&env, CHANGED) {
            let after = self.ex(e, &env, Mode::ActionPrimed(path))?;
            let before = self.ex(e, &env, Mode::Action(path))?;
            let mut out = vec![Stmt::Line(format!(
                "require {} != {}",
                wrap(after, 6),
                wrap(before, 6)
            ))];
            out.extend(self.steps(rest, path, ctx)?);
            return Ok(out);
        }
        let then = |first: Vec<Item<'m>>| -> Vec<Item<'m>> {
            let mut all = first;
            all.extend(rest.iter().cloned());
            all
        };
        match &e.kind {
            Kind::Junction(true, list) => {
                return self.steps(
                    &then(list.iter().map(|item| (item, env.clone())).collect()),
                    path,
                    ctx,
                );
            }
            Kind::Let(defs, body) => {
                let mut inner = env.clone();
                for def in defs {
                    inner = match &def.body {
                        DefBody::Expr(value) => {
                            bind(&inner, &def.name, Bind::Macro(value, inner.clone()))
                        }
                        DefBody::Function(_, value)
                            if super::super::infer::mentions(value, &def.name) =>
                        {
                            self.lift(def, &inner, Mode::Action(path))?
                        }
                        DefBody::Function(..) => {
                            bind(&inner, &def.name, Bind::Function(def, inner.clone()))
                        }
                        DefBody::Instance(_) => return refuse(&def.at, "LET with INSTANCE"),
                    };
                }
                return self.steps(&then(vec![(body, inner)]), path, ctx);
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(&env, name).cloned() {
                    return self.steps(&then(vec![(value, defined)]), path, ctx);
                }
                if lookup(&env, name).is_none()
                    && ctx.init
                    && let Ok(Global::Def(def)) = self.model.global(name, &e.at)
                    && !self.inf.recursive.contains(&def.name)
                    && let DefBody::Expr(body) = &def.body
                {
                    let mut inner: Env<'m> = None;
                    for ((param, _), arg) in def.params.iter().zip(args) {
                        inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                    }
                    return self.steps(&then(vec![(body, inner)]), path, ctx);
                }
                if lookup(&env, name).is_none()
                    && !ctx.init
                    && let Ok(Global::Def(def)) = self.model.global(name, &e.at)
                {
                    let level = self.inf.defs.get(&def.name).map_or(0, |ty| ty.level);
                    if level >= 2 && self.inf.recursive.contains(&def.name) {
                        return refuse(&e.at, "a recursive action (census OP5)");
                    }
                    if level >= 2 {
                        return self.call(e, def, args, &env, rest, path, ctx);
                    }
                    if let DefBody::Expr(body) = &def.body
                        && self.level_of(e) >= 2
                        && self.writes(e, &env, path)
                    {
                        if self.inf.recursive.contains(&def.name) {
                            return refuse(&e.at, "a recursive action (census OP5)");
                        }
                        let mut inner: Env<'m> = None;
                        for ((param, _), arg) in def.params.iter().zip(args) {
                            inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                        }
                        return self.steps(&then(vec![(body, inner)]), path, ctx);
                    }
                }
            }
            _ => {}
        }
        if ctx.init {
            return self.init_item(e, &env, rest, path, ctx);
        }
        if !self.writes(e, &env, path) && !matches!(e.kind, Kind::Action(..)) {
            if let Some(mut out) = self.output_line(e, &env, path)? {
                out.extend(self.steps(rest, path, ctx)?);
                return Ok(out);
            }
            if path.values.iter().any(Option::is_none) {
                self.check_guard_branches(e, &env)?;
            }
            let guard = self.ex(e, &env, Mode::Action(path))?;
            let mut out = vec![Stmt::Line(format!("require {}", guard.0))];
            out.extend(self.steps(rest, path, ctx)?);
            return Ok(out);
        }
        match &e.kind {
            Kind::Binary(op, lhs, rhs) if op == "=" => {
                let Some(variable) = self.primed_var(lhs, &env) else {
                    return refuse(
                        &e.at,
                        "an equation whose left side is not x' for a variable x",
                    );
                };
                let value = self.ex(rhs, &env, Mode::Action(path))?;
                let mut written: Vec<bool> = path.values.iter().map(Option::is_some).collect();
                written[variable] = true;
                self.check_write_order(rhs, &env, &value.0, rest, &written, &e.at)?;
                let next = path.set(variable, wrap(value, ATOM), true);
                self.steps(rest, &next, ctx)
            }
            Kind::Binary(op, lhs, set) if op == "\\in" => {
                let Some(variable) = self.primed_var(lhs, &env) else {
                    return refuse(&e.at, "x' \\in S where x' is not a variable");
                };
                if self.special_set(set, &env) {
                    return refuse(
                        &set.at,
                        "x' \\in S where S is infinite or a set of functions (census SET12, FUN4)",
                    );
                }
                let domain = self.ex(set, &env, Mode::Action(path))?;
                let name = self.names.value(
                    &format!("{}_next", self.model.variables[variable].0),
                    &self.scope,
                );
                self.scope.push(name.clone());
                self.domains.insert(name.clone(), domain.0.clone());
                self.bound_types
                    .insert(name.clone(), self.inf.vars[variable].clone());
                let body = self.steps(rest, &path.set(variable, name.clone(), true), ctx);
                self.scope.pop();
                Ok(vec![Stmt::Block(
                    format!("choose {name} in {}", domain.0),
                    body?,
                )])
            }
            Kind::Unchanged(inner) => {
                let (next, guards) = self.unchanged(inner, &env, path)?;
                let mut out: Vec<Stmt> = guards
                    .into_iter()
                    .map(|guard| Stmt::Line(format!("require {guard}")))
                    .collect();
                out.extend(self.steps(rest, &next, ctx)?);
                Ok(out)
            }
            Kind::Junction(false, alternatives) => {
                self.refuse_output_alternatives(alternatives)?;
                let mut branches = Vec::new();
                for alternative in alternatives {
                    branches.push(self.steps(
                        &then(vec![(alternative, env.clone())]),
                        path,
                        ctx,
                    )?);
                }
                Ok(vec![choose(branches)])
            }
            Kind::Action(square, action, subscript) => {
                if let Kind::Name(name, _) = &subscript.kind
                    && name.contains('!')
                {
                    return refuse(
                        &subscript.at,
                        "[A]_I!v in an action: TLC 1.7.4 and the pinned 1.8 build stop with an error on this form; nothing judges the import",
                    );
                }
                if !square {
                    let marker = bind(&env, CHANGED, Bind::At(String::new()));
                    let items = then(vec![(action, env.clone()), (subscript, marker)]);
                    return self.steps(&items, path, ctx);
                }
                let first = self.steps(&then(vec![(action, env.clone())]), path, ctx)?;
                let (next, guards) = self.unchanged(subscript, &env, path)?;
                let mut second: Vec<Stmt> = guards
                    .into_iter()
                    .map(|guard| Stmt::Line(format!("require {guard}")))
                    .collect();
                second.extend(self.steps(rest, &next, ctx)?);
                Ok(vec![choose(vec![first, second])])
            }
            Kind::Quant(false, binders, body) => {
                let mut guards = self.empty_guards(binders, &env, path)?;
                let (binders, inner, pushed) = self.binders(binders, &env, Mode::Action(path))?;
                let body = self.steps(&then(vec![(body, inner)]), path, ctx);
                self.scope.truncate(self.scope.len() - pushed);
                guards.push(Stmt::Block(format!("choose {binders}"), body?));
                Ok(guards)
            }
            Kind::If(condition, a, b) => {
                let condition = self.ex(condition, &env, Mode::Action(path))?;
                let then_branch = self.steps(&then(vec![(a, env.clone())]), path, ctx)?;
                let else_branch = self.steps(&then(vec![(b, env.clone())]), path, ctx)?;
                Ok(vec![Stmt::When(condition.0, then_branch, else_branch)])
            }
            Kind::Case(arms, other) => {
                let mut tail = match other {
                    Some(other) => self.steps(&then(vec![(other, env.clone())]), path, ctx)?,
                    None => vec![
                        Stmt::Line(format!(
                            "require {}",
                            unreachable_at(&e.at, "no arm of this CASE holds")
                        )),
                        Stmt::Line("next {}".into()),
                    ],
                };
                for (guard, value) in arms.iter().rev() {
                    let guard = self.ex(guard, &env, Mode::Action(path))?;
                    let branch = self.steps(&then(vec![(value, env.clone())]), path, ctx)?;
                    tail = vec![Stmt::When(guard.0, branch, tail)];
                }
                Ok(tail)
            }
            _ => refuse(&e.at, "an action formula of this shape (census ACT7, ACT8)"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn call(
        &mut self,
        e: &'m Expr,
        def: &'m super::super::ast::Def,
        args: &'m [Expr],
        env: &Env<'m>,
        rest: &[Item<'m>],
        path: &Path,
        ctx: &Ctx,
    ) -> R<Vec<Stmt>> {
        let DefBody::Expr(body) = &def.body else {
            return refuse(&e.at, "an action defined as a function");
        };
        let plain_args = args.iter().all(|arg| self.level_of(arg) <= 1);
        if rest.is_empty() && path.untouched() && plain_args {
            let mut texts = Vec::new();
            let mut domains = Vec::new();
            for arg in args {
                texts.push(self.ex(arg, env, Mode::Action(path))?.0);
                let domain = match (
                    &arg.kind,
                    lookup(
                        env,
                        match &arg.kind {
                            Kind::Name(name, _) => name,
                            _ => "",
                        },
                    ),
                ) {
                    (Kind::Name(_, inner), Some(Bind::Name(talia, _))) if inner.is_empty() => {
                        self.domains.get(talia).cloned()
                    }
                    _ => None,
                };
                domains.push(domain);
            }
            self.invoked
                .entry(def.name.clone())
                .or_default()
                .push(domains);
            let name = self.global[&def.name].clone();
            let text = if texts.is_empty() {
                name
            } else {
                format!("{name}({})", texts.join(", "))
            };
            return Ok(vec![Stmt::Invoke(text)]);
        }
        let mut inner: Env<'m> = None;
        for ((param, _), arg) in def.params.iter().zip(args) {
            inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
        }
        let mut items = vec![(body, inner)];
        items.extend(rest.iter().cloned());
        self.steps(&items, path, ctx)
    }

    fn finish(&mut self, path: &Path, ctx: &Ctx) -> R<Vec<Stmt>> {
        if let Some(missing) = path.values.iter().position(Option::is_none) {
            let name = &self.model.variables[missing].0;
            if !ctx.init && self.unset_stops(&ctx.origin) {
                let what = format!(
                    "an action path that does not set {name}' (TLC stops: the successor state is not completely specified)"
                );
                return Ok(vec![
                    Stmt::Line(format!("require {}", unreachable_at(&ctx.origin, &what))),
                    Stmt::Line("next {}".into()),
                ]);
            }
            let what = if ctx.init {
                format!("an Init that does not set {name} on every path")
            } else {
                format!("an action path that does not set {name}' (TLC stops with an error there)")
            };
            return refuse(&ctx.origin, &what);
        }
        if ctx.init {
            return Ok(Vec::new());
        }
        if path.order.is_empty() {
            return Ok(vec![Stmt::Line("next {}".into())]);
        }
        let writes = path
            .order
            .iter()
            .map(|variable| {
                let name = &self.global[&self.model.variables[*variable].0];
                Stmt::Line(format!(
                    "{name}' = {}",
                    path.values[*variable].as_deref().unwrap_or_default()
                ))
            })
            .collect();
        Ok(vec![Stmt::Block("next".into(), writes)])
    }

    fn init_item(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        rest: &[Item<'m>],
        path: &Path,
        ctx: &Ctx,
    ) -> R<Vec<Stmt>> {
        let then = |first: Vec<Item<'m>>| -> Vec<Item<'m>> {
            let mut all = first;
            all.extend(rest.iter().cloned());
            all
        };
        match &e.kind {
            Kind::Binary(op, lhs, rhs) if op == "=" => {
                let Some(variable) = self
                    .var_of(lhs, env)
                    .filter(|variable| !path.determined(*variable))
                else {
                    return refuse(&e.at, "an Init conjunct that tests a value (census ACT2)");
                };
                let value = self.ex(rhs, env, Mode::Init(path))?;
                let name = self.global[&self.model.variables[variable].0].clone();
                let mut out = vec![Stmt::Line(format!("{name} = {}", value.0))];
                out.extend(self.steps(rest, &path.set(variable, wrap(value, ATOM), true), ctx)?);
                Ok(out)
            }
            Kind::Binary(op, lhs, set) if op == "\\in" => {
                let Some(variable) = self
                    .var_of(lhs, env)
                    .filter(|variable| !path.determined(*variable))
                else {
                    return refuse(&e.at, "an Init conjunct that tests a value (census ACT2)");
                };
                if self.special_set(set, env) {
                    return refuse(
                        &set.at,
                        "x \\in S in Init where S is infinite or a set of functions (census FUN4)",
                    );
                }
                let domain = self.ex(set, env, Mode::Init(path))?;
                let variable_name = self.model.variables[variable].0.clone();
                let bound = self
                    .names
                    .value(&format!("{variable_name}_init"), &self.scope);
                self.scope.push(bound.clone());
                let name = self.global[&variable_name].clone();
                let mut body = vec![Stmt::Line(format!("{name} = {bound}"))];
                let rest = self.steps(rest, &path.set(variable, bound.clone(), true), ctx);
                self.scope.pop();
                body.extend(rest?);
                Ok(vec![Stmt::Block(
                    format!("choose {bound} in {}", domain.0),
                    body,
                )])
            }
            Kind::Quant(false, binders, body) => {
                let (binders, inner, pushed) = self.binders(binders, env, Mode::Init(path))?;
                let body = self.steps(&then(vec![(body, inner)]), path, ctx);
                self.scope.truncate(self.scope.len() - pushed);
                Ok(vec![Stmt::Block(format!("choose {binders}"), body?)])
            }
            _ => refuse(
                &e.at,
                "an Init conjunct of this shape (census ACT2, X:init-disjunction)",
            ),
        }
    }
}

pub(super) fn choose(branches: Vec<Vec<Stmt>>) -> Stmt {
    let alternatives = branches
        .into_iter()
        .map(|mut branch| match branch.as_slice() {
            [Stmt::Invoke(_)] => branch.remove(0),
            [Stmt::Block(header, _)] if header.starts_with("choose ") || header == "choose" => {
                branch.remove(0)
            }
            _ => Stmt::Block("action".into(), branch),
        })
        .collect();
    Stmt::Block("choose".into(), alternatives)
}
