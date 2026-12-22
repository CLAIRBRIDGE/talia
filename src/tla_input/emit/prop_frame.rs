use super::super::ast::{DefBody, Expr, Kind};
use super::super::scope::Global;
use super::super::types::Ty;
use super::expr::{Mode, Text, wrap};
use super::prop_walk::{ACTION, FRAME, Todo, Walk};
use super::{Bind, Emitter, Env, bind, lookup};

impl<'m> Emitter<'m> {
    pub(super) fn unchanged_leaves(
        &self,
        e: &'m Expr,
        env: &Env<'m>,
        out: &mut Vec<(usize, &'m Expr, Env<'m>)>,
        depth: usize,
    ) -> bool {
        if depth > 32 {
            return false;
        }
        match &e.kind {
            Kind::Tuple(items) => items
                .iter()
                .all(|item| self.unchanged_leaves(item, env, out, depth + 1)),
            Kind::Name(name, args) if args.is_empty() => {
                if let Some(index) = self.slot(name, env) {
                    out.push((index, e, env.clone()));
                    return true;
                }
                match lookup(env, name) {
                    Some(Bind::Macro(value, defined)) => {
                        let (value, defined) = (*value, defined.clone());
                        self.unchanged_leaves(value, &defined, out, depth + 1)
                    }
                    Some(_) => false,
                    None => match self.model.global(name, &e.at) {
                        Ok(Global::Def(def)) if def.params.is_empty() => match &def.body {
                            DefBody::Expr(body) => {
                                self.unchanged_leaves(body, &None, out, depth + 1)
                            }
                            _ => false,
                        },
                        _ => false,
                    },
                }
            }
            _ => false,
        }
    }

    pub(super) fn keep(
        &mut self,
        mut leaves: Vec<(usize, &'m Expr, Env<'m>)>,
        todo: Todo<'m>,
        w: &mut Walk<'m>,
    ) -> String {
        if leaves.is_empty() {
            return self.walk(todo, w);
        }
        let (index, node, env) = leaves.remove(0);
        if self.may_stop_in(node, &env) {
            self.fail_stop(w, &node.at);
        }
        if let Some(fault) = self.range_fault(node, &env, false) {
            self.fail_range(w, fault);
        }
        let value = self.ex_fair(node, &env, Mode::Prop, w);
        if let Some(local) = self.pfair.slots[index].local.clone() {
            let rest = self.keep(leaves, todo, w);
            return format!("{local} == {} && ({rest})", wrap(value, 6));
        }
        let name = format!("{}_next", self.pfair.slots[index].name);
        let local = self.names.value(&name, &self.scope);
        self.scope.push(local.clone());
        self.pfair.slots[index].local = Some(local.clone());
        let rest = self.keep(leaves, todo, w);
        self.pfair.slots[index].local = None;
        self.scope.pop();
        format!(
            "if True {{\nlet {local} = {}\n{rest}\n}} else {{\nFalse\n}}",
            value.0
        )
    }

    pub(super) fn change(&mut self, w: &mut Walk<'m>) -> String {
        let (subscript, env) = (w.subscript, w.sub_env.clone());
        let mut reads = Vec::new();
        self.fair_reach(subscript, &env, true, true, 0, &mut |node, env, _| {
            if let Kind::Name(name, args) = &node.kind
                && args.is_empty()
                && let Some(index) = self.slot(name, env)
            {
                reads.push((index, node));
            }
            true
        });
        if let Some((index, node)) = reads
            .into_iter()
            .find(|(index, _)| self.pfair.slots[*index].local.is_none())
        {
            let reason = format!(
                "the fairness subscript reads unassigned abstract prime {}'; the required change cannot be evaluated",
                self.pfair.slots[index].name
            );
            self.fail(w, FRAME, &node.at, &reason);
            return "False".into();
        }
        if self.partial_read(subscript, &env, true).is_some() || self.may_stop_in(subscript, &env) {
            self.fail_stop(w, &subscript.at);
        }
        if let Some(node) = self.range_fault(subscript, &env, false) {
            self.fail_range(w, node);
        }
        let after = self.next_text(subscript, &env, w, 0);
        let before = self.ex_fair(subscript, &env, Mode::Prop, w);
        format!("{} != {}", wrap(after, 6), wrap(before, 6))
    }

    fn reads_slot(&self, e: &'m Expr, env: &Env<'m>) -> bool {
        let mut found = false;
        self.fair_reach(e, env, true, true, 0, &mut |node, env, _| {
            if let Kind::Name(name, args) = &node.kind
                && args.is_empty()
                && self.slot(name, env).is_some()
            {
                found = true;
            }
            !found
        });
        found
    }

    fn next_text(&mut self, e: &'m Expr, env: &Env<'m>, w: &mut Walk<'m>, depth: usize) -> Text {
        if !self.reads_slot(e, env) {
            return self.ex_fair(e, env, Mode::Prop, w);
        }
        match &e.kind {
            Kind::Name(name, args) if depth < 32 => {
                if args.is_empty()
                    && let Some(index) = self.slot(name, env)
                    && let Some(local) = self.pfair.slots[index].local.clone()
                {
                    return (local, 12);
                }
                if let Some(Bind::Macro(value, defined)) = lookup(env, name).cloned() {
                    return self.next_text(value, &defined, w, depth + 1);
                }
                if let Ok(Global::Def(def)) = self.model.global(name, &e.at)
                    && let DefBody::Expr(body) = &def.body
                {
                    let mut inner: Env<'m> = None;
                    for ((param, _), arg) in def.params.iter().zip(args) {
                        inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                    }
                    return self.next_text(body, &inner, w, depth + 1);
                }
            }
            Kind::Tuple(items) => {
                let mut parts = Vec::new();
                for item in items {
                    parts.push(self.next_text(item, env, w, depth + 1).0);
                }
                match self.ty_of(e) {
                    Ty::Tuple(_) => return (format!("({})", parts.join(", ")), 12),
                    Ty::Seq(_) => return (format!("[{}]", parts.join(", ")), 12),
                    _ => {}
                }
            }
            _ => {}
        }
        let reason =
            "the fairness subscript is not a variable, a tuple of them or a definition of one";
        self.fail(w, ACTION, &e.at, reason);
        ("False".into(), 12)
    }
}
