use super::super::ast::{Binder, DefBody, Expr, Kind};
use super::super::instance_enabled::Origin;
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::expr::{Mode, Text, wrap};
use super::prop_fair::{operator, text_of};
use super::{Bind, Emitter, Env, bind, lookup};

pub(super) const READ: u8 = 1;
pub(super) const ACTION: u8 = 2;
pub(super) const FINITE: u8 = 3;
pub(super) const FRAME: u8 = 4;
pub(super) const STOP: u8 = 5;
pub(super) const RANGE: u8 = 6;
const EMIT: u8 = 9;

pub(super) struct Walk<'m> {
    pub(super) fails: Vec<(u8, Refusal)>,
    pub(super) subscript: &'m Expr,
    pub(super) sub_env: Env<'m>,
    pub(super) depth: usize,
    pub(super) origin: &'m Origin,
}

pub(super) type Todo<'m> = Vec<(&'m Expr, Env<'m>)>;

impl<'m> Emitter<'m> {
    pub(super) fn fail(&self, w: &mut Walk<'m>, phase: u8, at: &Place, reason: &str) {
        let refusal = self.fair_refusal(at, Some(w.origin), reason);
        w.fails.push((phase, refusal));
    }

    fn fail_read(&self, w: &mut Walk<'m>, index: usize, node: &Expr) {
        let reason = format!(
            "abstract prime {}' is read before it is assigned; TLC stops at this read",
            self.pfair.slots[index].name
        );
        self.fail(w, READ, &node.at, &reason);
    }

    pub(super) fn fail_action(&self, w: &mut Walk<'m>, at: &Place, op: &str) {
        let reason = format!("{op} around primed variables in the fair action");
        self.fail(w, ACTION, at, &reason);
    }

    pub(super) fn ex_fair(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
        w: &mut Walk<'m>,
    ) -> Text {
        match self.ex(e, env, mode) {
            Ok(text) => text,
            Err(refusal) => {
                w.fails.push((EMIT, refusal));
                ("False".into(), 12)
            }
        }
    }

    fn unassigned(&self, e: &'m Expr, env: &Env<'m>) -> Option<(usize, &'m Expr)> {
        let scan = self.fair_scan(e, env);
        scan.primed
            .into_iter()
            .find(|(index, _)| self.pfair.slots[*index].local.is_none())
    }

    fn primed_slot(&self, lhs: &'m Expr, env: &Env<'m>) -> Option<usize> {
        match &lhs.kind {
            Kind::Prime(inner) => match &inner.kind {
                Kind::Name(name, args) if args.is_empty() => self.slot(name, env),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn walk(&mut self, mut todo: Todo<'m>, w: &mut Walk<'m>) -> String {
        if todo.is_empty() {
            return self.change(w);
        }
        let (e, env) = todo.remove(0);
        let scan = self.fair_scan(e, &env);
        if !scan.prime {
            if let Some(node) = scan.choose.or(scan.let_in) {
                self.fail_action(w, &node.at, &operator(node));
            }
            if self.may_stop_in(e, &env) {
                self.fail_stop(w, &e.at);
            }
            if let Some(node) = self.range_fault(e, &env, true) {
                self.fail_range(w, node);
            }
            let guard = self.ex_fair(e, &env, Mode::Prop, w);
            let rest = self.walk(todo, w);
            return format!("{} && ({rest})", wrap(guard, 5));
        }
        match &e.kind {
            Kind::Junction(true, items) => {
                let mut next: Todo<'m> = items.iter().map(|item| (item, env.clone())).collect();
                next.extend(todo);
                self.walk(next, w)
            }
            Kind::Junction(false, items) => {
                let mut texts = Vec::new();
                for item in items {
                    let mut next = vec![(item, env.clone())];
                    next.extend(todo.iter().cloned());
                    texts.push(format!("({})", self.walk(next, w)));
                }
                texts.join(" || ")
            }
            Kind::Binary(op, lhs, rhs) if op == "=" || op == "\\in" => {
                match self.primed_slot(lhs, &env) {
                    Some(index) => self.assign(index, op == "=", rhs, &env, todo, w),
                    None => self.refuse_form(e, &env, w),
                }
            }
            Kind::Unchanged(inner) => {
                let mut leaves = Vec::new();
                if !self.unchanged_leaves(inner, &env, &mut leaves, 0) {
                    return self.refuse_form(e, &env, w);
                }
                self.keep(leaves, todo, w)
            }
            Kind::Quant(false, binders, body) if binders.iter().all(|b| b.domain.is_some()) => {
                self.exists(binders, body, &env, todo, w)
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(&env, name).cloned() {
                    todo.insert(0, (value, defined));
                    return self.deeper(todo, e, w);
                }
                match self.model.global(name, &e.at) {
                    Ok(Global::Def(def)) => match &def.body {
                        DefBody::Expr(body) => {
                            let mut inner: Env<'m> = None;
                            for ((param, _), arg) in def.params.iter().zip(args) {
                                inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                            }
                            todo.insert(0, (body, inner));
                            self.deeper(todo, e, w)
                        }
                        _ => {
                            self.fail_action(w, &e.at, "function-valued action");
                            "False".into()
                        }
                    },
                    _ => self.refuse_form(e, &env, w),
                }
            }
            _ => self.refuse_form(e, &env, w),
        }
    }

    fn deeper(&mut self, todo: Todo<'m>, e: &'m Expr, w: &mut Walk<'m>) -> String {
        if w.depth > 64 {
            self.fail_action(w, &e.at, "a recursive action");
            return "False".into();
        }
        w.depth += 1;
        let text = self.walk(todo, w);
        w.depth -= 1;
        text
    }

    pub(super) fn fail_stop(&self, w: &mut Walk<'m>, at: &Place) {
        let reason = "a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved";
        self.fail(w, STOP, at, reason);
    }

    pub(super) fn fail_range(&self, w: &mut Walk<'m>, node: &Expr) {
        let reason = format!(
            "the integer arithmetic {} is not constant within TLC 1.7.4's range for this translation",
            text_of(node)
        );
        self.fail(w, RANGE, &node.at, &reason);
    }

    fn refuse_form(&mut self, e: &'m Expr, env: &Env<'m>, w: &mut Walk<'m>) -> String {
        let guards: Vec<&'m Expr> = match &e.kind {
            Kind::If(condition, ..) => vec![condition],
            Kind::Case(arms, _) => arms.iter().map(|(guard, _)| guard).collect(),
            Kind::Binary(op, guard, _) if op == "=>" => vec![guard],
            Kind::Quant(true, binders, _) => {
                binders.iter().filter_map(|b| b.domain.as_ref()).collect()
            }
            Kind::Let(..)
            | Kind::Choose(..)
            | Kind::Apply(..)
            | Kind::Unchanged(_)
            | Kind::Enabled(_)
            | Kind::Action(..)
            | Kind::Fair(..)
            | Kind::Always(_)
            | Kind::Eventually(_)
            | Kind::Quant(..)
            | Kind::Name(..) => Vec::new(),
            _ => vec![e],
        };
        let read = guards.iter().find_map(|guard| self.unassigned(guard, env));
        match read {
            Some((index, node)) => self.fail_read(w, index, node),
            None => self.fail_action(w, &e.at, &operator(e)),
        }
        "False".into()
    }

    fn check_value(&mut self, value: &'m Expr, env: &Env<'m>, w: &mut Walk<'m>) {
        let scan = self.fair_scan(value, env);
        if let Some(node) = scan.choose.or(scan.let_in) {
            self.fail_action(w, &node.at, &operator(node));
        }
        let unassigned = scan
            .primed
            .iter()
            .find(|(index, _)| self.pfair.slots[*index].local.is_none());
        if let Some((index, node)) = unassigned {
            self.fail_read(w, *index, node);
        } else if let Some(node) = scan.odd_prime {
            self.fail_action(w, &node.at, "a prime of an expression");
        }
        let stops = if scan.prime {
            self.partial_read(value, env, false).is_some()
        } else {
            self.may_stop_in(value, env)
        };
        if stops {
            self.fail_stop(w, &value.at);
        }
        if let Some(node) = self.range_fault(value, env, true) {
            self.fail_range(w, node);
        }
    }

    fn assign(
        &mut self,
        index: usize,
        equal: bool,
        value: &'m Expr,
        env: &Env<'m>,
        todo: Todo<'m>,
        w: &mut Walk<'m>,
    ) -> String {
        self.check_value(value, env, w);
        if !equal && self.pfair.slots[index].local.is_none() && !self.fair_finite(value, env, 0) {
            let reason = format!(
                "the enabledness domain {} is not proved finite and enumerable under the narrow rule",
                text_of(value)
            );
            self.fail(w, FINITE, &value.at, &reason);
        }
        let text = self.ex_fair(value, env, Mode::Prop, w);
        self.bind_slot(index, equal, text, todo, w)
    }

    fn bind_slot(
        &mut self,
        index: usize,
        equal: bool,
        value: Text,
        todo: Todo<'m>,
        w: &mut Walk<'m>,
    ) -> String {
        if let Some(local) = self.pfair.slots[index].local.clone() {
            let test = if equal { "==" } else { "in" };
            let rest = self.walk(todo, w);
            return format!("{local} {test} {} && ({rest})", wrap(value, 6));
        }
        let name = format!("{}_next", self.pfair.slots[index].name);
        let local = self.names.value(&name, &self.scope);
        self.scope.push(local.clone());
        self.pfair.slots[index].local = Some(local.clone());
        let rest = self.walk(todo, w);
        self.pfair.slots[index].local = None;
        self.scope.pop();
        if equal {
            format!(
                "if True {{\nlet {local} = {}\n{rest}\n}} else {{\nFalse\n}}",
                value.0
            )
        } else {
            format!("any {local} in {} {{\n{rest}\n}}", wrap(value, 6))
        }
    }

    fn exists(
        &mut self,
        binders: &'m [Binder],
        body: &'m Expr,
        env: &Env<'m>,
        todo: Todo<'m>,
        w: &mut Walk<'m>,
    ) -> String {
        let before = w.fails.len();
        for domain in binders.iter().filter_map(|b| b.domain.as_ref()) {
            let set = text_of(domain);
            if self.level_of(domain) >= 1 || self.fair_scan(domain, env).prime {
                let reason = format!(
                    "the enabledness domain {set} (action existential requires a constant domain) is not proved finite and enumerable under the narrow rule"
                );
                self.fail(w, FINITE, &domain.at, &reason);
            } else if !self.fair_finite(domain, env, 0) {
                let reason = format!(
                    "the enabledness domain {set} is not proved finite and enumerable under the narrow rule"
                );
                self.fail(w, FINITE, &domain.at, &reason);
            } else if self.may_stop_in(domain, env) {
                self.fail_stop(w, &domain.at);
            } else if let Some(node) = self.range_fault(domain, env, true) {
                self.fail_range(w, node);
            }
        }
        if w.fails.len() > before {
            return "False".into();
        }
        match self.binders(binders, env, Mode::Prop) {
            Ok((text, inner, pushed)) => {
                let mut next = vec![(body, inner)];
                next.extend(todo);
                let rest = self.walk(next, w);
                self.scope.truncate(self.scope.len() - pushed);
                format!("any {text} {{\n{rest}\n}}")
            }
            Err(refusal) => {
                w.fails.push((EMIT, refusal));
                "False".into()
            }
        }
    }
}
