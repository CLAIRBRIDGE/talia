use super::super::ast::{Binder, DefBody, Expr, Kind, Pattern};
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::action::Ctx;
use super::expr::Mode;
use super::stmt::{Path, Stmt};
use super::{Bind, Emitter, Env, R, bind, lookup};
use arg::{Binders, Call};

mod arg;
mod conj;

const NOT_BUILT: &str =
    "fairness on a formula that is not built from the actions of Next (census TMP4)";

pub(super) fn check_named_groups(emitter: &Emitter<'_>) -> R<()> {
    for (name, at) in &emitter.named_groups {
        if emitter
            .invoked
            .get(name)
            .is_some_and(|calls| calls.len() > 1)
        {
            return Err(Refusal::unsupported(
                at.clone(),
                "fairness on a named formula that another fairness formula also calls (census TMP4)",
            ));
        }
    }
    Ok(())
}

impl<'m> Emitter<'m> {
    fn action_def(&self, e: &'m Expr, env: &Env<'m>) -> Option<&'m super::super::ast::Def> {
        let Kind::Name(name, _) = &e.kind else {
            return None;
        };
        if lookup(env, name).is_some() {
            return None;
        }
        let Ok(Global::Def(def)) = self.model.global(name, &e.at) else {
            return None;
        };
        let level = self.inf.defs.get(&def.name).map_or(0, |ty| ty.level);
        (level >= 2 && matches!(def.body, DefBody::Expr(_))).then_some(def)
    }

    fn params(def: &'m super::super::ast::Def, args: &'m [Expr], env: &Env<'m>) -> Env<'m> {
        let mut inner: Env<'m> = None;
        for ((param, _), arg) in def.params.iter().zip(args) {
            inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
        }
        inner
    }

    fn bind_all(
        &mut self,
        binders: &'m [Binder],
        env: &Env<'m>,
        table: &mut Binders<'m>,
        bound: &mut Vec<usize>,
    ) -> Option<Env<'m>> {
        let mut inner = env.clone();
        for binder in binders {
            let (Pattern::Name(name), Some(domain)) = (&binder.pattern, &binder.domain) else {
                return None;
            };
            let id = self.binder(table, domain, &inner);
            inner = bind(&inner, name, Bind::Name(format!("#{id}"), Vec::new()));
            bound.push(id);
        }
        Some(inner)
    }

    fn next_calls(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        table: &mut Binders<'m>,
        bound: &mut Vec<usize>,
        out: &mut Vec<Call<'m>>,
        depth: usize,
    ) {
        if depth > 64 {
            return;
        }
        match &e.kind {
            Kind::Junction(false, items) => {
                for item in items {
                    self.next_calls(item, env, table, bound, out, depth + 1);
                }
            }
            Kind::Junction(true, items) if items.len() == 1 => {
                self.next_calls(&items[0], env, table, bound, out, depth + 1)
            }
            Kind::Quant(false, binders, body) => {
                let saved = bound.len();
                if let Some(inner) = self.bind_all(binders, env, table, bound) {
                    self.next_calls(body, &inner, table, bound, out, depth + 1);
                }
                bound.truncate(saved);
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(env, name).cloned() {
                    if args.is_empty() {
                        self.next_calls(value, &defined, table, bound, out, depth + 1);
                    }
                    return;
                }
                let Some(def) = self.action_def(e, env) else {
                    return;
                };
                out.push(Call {
                    name: def.name.clone(),
                    args: args.iter().map(|arg| self.atom(arg, env)).collect(),
                    binders: bound.clone(),
                });
                let DefBody::Expr(body) = &def.body else {
                    return;
                };
                let inner = Self::params(def, args, env);
                self.next_calls(body, &inner, table, bound, out, depth + 1);
            }
            _ => {}
        }
    }

    pub(super) fn fair_call_in_next(&mut self, binders: &[&'m Binder], action: &'m Expr) -> bool {
        let (Some(step), Kind::Name(_, args)) = (self.step_formula, &action.kind) else {
            return false;
        };
        let mut table = Binders::default();
        let mut next = Vec::new();
        self.next_calls(step, &None, &mut table, &mut Vec::new(), &mut next, 0);
        let mut env: Env<'m> = None;
        let mut bound = Vec::new();
        for binder in binders {
            let (Pattern::Name(name), Some(domain)) = (&binder.pattern, &binder.domain) else {
                return false;
            };
            if self.level_of(domain) > 0 {
                return false;
            }
            let id = self.binder(&mut table, domain, &env);
            env = bind(&env, name, Bind::Name(format!("#{id}"), Vec::new()));
            bound.push(id);
        }
        let Some(def) = self.action_def(action, &None) else {
            return false;
        };
        let call = Call {
            name: def.name.clone(),
            args: args.iter().map(|arg| self.atom(arg, &env)).collect(),
            binders: bound,
        };
        self.matches(&call, &next, &table).is_ok()
    }

    #[allow(clippy::too_many_arguments)]
    fn covered(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        table: &mut Binders<'m>,
        bound: &mut Vec<usize>,
        next: &[Call<'m>],
        parts: &mut Vec<String>,
        depth: usize,
    ) -> R<()> {
        let refuse = |at: &Place| Err(Refusal::unsupported(at.clone(), NOT_BUILT));
        if depth > 64 {
            return refuse(&e.at);
        }
        match &e.kind {
            Kind::Junction(false, items) => {
                for item in items {
                    self.covered(item, env, table, bound, next, parts, depth + 1)?;
                }
                Ok(())
            }
            Kind::Junction(true, items) => {
                let actions: Vec<&'m Expr> = items
                    .iter()
                    .filter(|item| self.level_of(item) >= 2 || self.action_def(item, env).is_some())
                    .collect();
                match actions.as_slice() {
                    [action] => self.covered(action, env, table, bound, next, parts, depth + 1),
                    _ if self.conj_covered(e, env, table, parts) => Ok(()),
                    _ => refuse(&e.at),
                }
            }
            Kind::Quant(false, binders, body) => {
                let saved = bound.len();
                let Some(inner) = self.bind_all(binders, env, table, bound) else {
                    return refuse(&e.at);
                };
                let result = self.covered(body, &inner, table, bound, next, parts, depth + 1);
                bound.truncate(saved);
                result
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(env, name).cloned() {
                    if args.is_empty() {
                        return self.covered(value, &defined, table, bound, next, parts, depth + 1);
                    }
                    return refuse(&e.at);
                }
                let Some(def) = self.action_def(e, env) else {
                    return refuse(&e.at);
                };
                let call = Call {
                    name: def.name.clone(),
                    args: args.iter().map(|arg| self.atom(arg, env)).collect(),
                    binders: bound.clone(),
                };
                let reason = match self.matches(&call, next, table) {
                    Ok(stated) => {
                        if stated && !table.stated.contains(&def.name) {
                            table.stated.push(def.name.clone());
                        }
                        if !parts.contains(&def.name) {
                            parts.push(def.name.clone());
                        }
                        return Ok(());
                    }
                    Err(reason) => reason.unwrap_or((e.at.clone(), NOT_BUILT)),
                };
                let fail = || Refusal::unsupported(reason.0.clone(), reason.1);
                let DefBody::Expr(body) = &def.body else {
                    return Err(fail());
                };
                let inner = Self::params(def, args, env);
                self.covered(body, &inner, table, bound, next, parts, depth + 1)
                    .map_err(|_| fail())
            }
            _ => refuse(&e.at),
        }
    }

    pub(super) fn fair_group(
        &mut self,
        binders: &[&'m Binder],
        fair: &'m Expr,
        index: usize,
    ) -> R<(Stmt, String, Vec<String>)> {
        let Kind::Fair(strong, subscript, action) = &fair.kind else {
            unreachable!("a fairness conjunct")
        };
        let mut table = Binders::default();
        let mut next = Vec::new();
        let step = self.step_formula.expect("the step is translated first");
        self.next_calls(step, &None, &mut table, &mut Vec::new(), &mut next, 0);
        let mut env: Env<'m> = None;
        let mut bound = Vec::new();
        for binder in binders {
            let (Pattern::Name(name), Some(domain)) = (&binder.pattern, &binder.domain) else {
                return Err(Refusal::unsupported(
                    binder.at.clone(),
                    "fairness under a tuple binder or an unbounded quantifier",
                ));
            };
            if self.level_of(domain) > 0 {
                return Err(Refusal::unsupported(
                    domain.at.clone(),
                    "fairness for each element of a set that reads the state (census TMP4)",
                ));
            }
            let id = self.binder(&mut table, domain, &env);
            env = bind(&env, name, Bind::Name(format!("#{id}"), Vec::new()));
            bound.push(id);
        }
        let mut parts = Vec::new();
        self.covered(action, &env, &mut table, &mut bound, &next, &mut parts, 0)?;
        let mut domains = Vec::new();
        for binder in binders {
            let (Pattern::Name(tla), Some(domain)) = (&binder.pattern, &binder.domain) else {
                unreachable!("checked above")
            };
            domains.push((tla.clone(), domain, self.ex(domain, &None, Mode::Plain)?.0));
        }
        let mut step_env: Env<'m> = None;
        let mut call_args = Vec::new();
        let mut headers = Vec::new();
        for (tla, set, domain) in &domains {
            let talia = self.names.value(tla.as_str(), &self.scope);
            let sets = self.closed_sets(set, &None);
            step_env = bind(&step_env, tla, Bind::Name(talia.clone(), sets));
            call_args.push((talia.clone(), domain.clone()));
            headers.push(format!("{talia} in {domain}"));
        }
        let invoke = match (self.action_def(action, &None), &action.kind) {
            (Some(def), Kind::Name(_, args))
                if !self.invoked.contains_key(&def.name)
                    && args.iter().all(|arg| self.level_of(arg) == 0) =>
            {
                self.named_groups
                    .push((def.name.clone(), action.at.clone()));
                let mut texts = Vec::new();
                let mut seen = Vec::new();
                for arg in args {
                    texts.push(self.ex(arg, &step_env, Mode::Plain)?.0);
                    seen.push(
                        call_args
                            .iter()
                            .find(|(talia, _)| Some(talia) == texts.last())
                            .map(|(_, domain)| domain.clone()),
                    );
                }
                self.invoked.entry(def.name.clone()).or_default().push(seen);
                let name = self.global[&def.name].clone();
                if texts.is_empty() {
                    (name.clone(), Stmt::Invoke(name))
                } else {
                    let text = format!("{name}({})", texts.join(", "));
                    (name, Stmt::Invoke(text))
                }
            }
            _ => {
                let base = if parts.len() <= 3 {
                    parts.join("_or_")
                } else {
                    format!("{}_or_{}_more", parts[..2].join("_or_"), parts.len() - 2)
                };
                let name = self.names.global(&base);
                self.group_action(&name, &domains, action, index)?;
                let args: Vec<String> = call_args.iter().map(|(talia, _)| talia.clone()).collect();
                if args.is_empty() {
                    (name.clone(), Stmt::Invoke(name))
                } else {
                    let text = format!("{name}({})", args.join(", "));
                    (name, Stmt::Invoke(text))
                }
            }
        };
        let (name, invoke) = invoke;
        let step = if headers.is_empty() {
            invoke
        } else {
            Stmt::Block(format!("choose {}", headers.join(", ")), vec![invoke])
        };
        let kind = if *strong { "SF" } else { "WF" };
        self.out.notes.push(format!(
            "{}: {kind} of this formula is fair to the group action {name} as a whole (not to each of its parts)",
            action.at
        ));
        let clause = format!("{}fair {name}", if *strong { "strong " } else { "" });
        Ok((step, self.fair_frame(clause, subscript)?, table.stated))
    }

    fn group_action(
        &mut self,
        name: &str,
        domains: &[(String, &'m Expr, String)],
        action: &'m Expr,
        index: usize,
    ) -> R<()> {
        let saved = self.scope.len();
        let mut inner: Env<'m> = None;
        let mut params = Vec::new();
        for (tla, domain, domain_text) in domains {
            let element = match self.ty_of(domain) {
                super::super::types::Ty::Set(element) => *element,
                _ => {
                    self.scope.truncate(saved);
                    return Err(Refusal::unsupported(
                        domain.at.clone(),
                        "a fairness binder over a value that is not a set",
                    ));
                }
            };
            let talia = self.names.value(tla, &self.scope);
            self.scope.push(talia.clone());
            inner = bind(
                &inner,
                tla,
                Bind::Name(talia.clone(), self.closed_sets(domain, &None)),
            );
            self.domains.insert(talia.clone(), domain_text.clone());
            self.bound_types.insert(talia.clone(), element.clone());
            match self.ty_text(&element, &domain.at) {
                Ok(ty) => params.push(format!("{talia}: {ty}")),
                Err(refusal) => {
                    self.scope.truncate(saved);
                    return Err(refusal);
                }
            }
        }
        let ctx = Ctx {
            init: false,
            origin: action.at.clone(),
        };
        let body = self.steps(
            &[(action, inner)],
            &Path::new(self.model.variables.len()),
            &ctx,
        );
        self.scope.truncate(saved);
        let header = if params.is_empty() {
            format!("action {name}")
        } else {
            format!("action {name}({})", params.join(", "))
        };
        let mut text = String::new();
        super::stmt::print(&[Stmt::Block(header, body?)], 0, &mut text);
        self.out
            .actions
            .insert(self.model.def_order.len() + index, text);
        Ok(())
    }
}
