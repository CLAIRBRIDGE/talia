use super::super::ast::{Binder, DefBody, Expr, Kind};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::expr::Mode;
use super::props::Parts;
use super::stmt::Stmt;
use super::{Emitter, R};

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    fn nonempty_constant(&self, domain: Option<&Expr>) -> bool {
        domain.is_some_and(|domain| self.nonempty(domain, 0))
    }

    fn nonempty(&self, e: &Expr, depth: usize) -> bool {
        match &e.kind {
            Kind::SetEnum(items) => !items.is_empty(),
            Kind::Binary(op, a, b) if op == "\\cup" => {
                self.nonempty(a, depth) || self.nonempty(b, depth)
            }
            Kind::Binary(op, a, b) if op == ".." => {
                matches!((&a.kind, &b.kind), (Kind::Num(a), Kind::Num(b)) if a <= b)
            }
            Kind::Name(name, args) if args.is_empty() && depth < 16 => {
                match self.model.global(name, &e.at) {
                    Ok(Global::Const(_, Value::Set(items))) => !items.is_empty(),
                    Ok(Global::Def(def)) if def.params.is_empty() => {
                        matches!(&def.body, DefBody::Expr(body) if self.nonempty(body, depth + 1))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(super) fn model_value_set(&self, def: &super::super::ast::Def) -> bool {
        let DefBody::Expr(body) = &def.body else {
            return false;
        };
        let Kind::SetEnum(items) = &body.kind else {
            return false;
        };
        def.params.is_empty()
            && !items.is_empty()
            && items.iter().all(|item| match &item.kind {
                Kind::Name(name, args) if args.is_empty() => matches!(
                    self.model.global(name, &item.at),
                    Ok(Global::Const(_, Value::Model(_)))
                ),
                _ => false,
            })
    }

    pub(super) fn nonempty_set(&self, e: &Expr) -> bool {
        self.nonempty(e, 0)
    }

    pub(super) fn fairness(&mut self, parts: &Parts<'m>) -> R<Vec<Stmt>> {
        let mut pending = Vec::new();
        let mut named = Vec::new();
        for (index, (binders, fair)) in parts.fairness.iter().enumerate() {
            super::super::instance_enabled::check(self.model, fair)?;
            if self.is_moved(fair) {
                continue;
            }
            match self.named_fair(binders, fair) {
                Ok(text) => {
                    self.out.spec.push(text);
                    named.push(*fair);
                }
                Err(_) => pending.push((index, binders, *fair)),
            }
        }
        let mut steps = Vec::new();
        for (index, binders, fair) in pending {
            let (step, text, stated) = self.fair_group(binders, fair, index)?;
            if let Some(other) = named.iter().find(|other| {
                matches!(&other.kind, Kind::Fair(_, _, action)
                    if matches!(&action.kind, Kind::Name(name, _) if stated.contains(name)))
            }) {
                return refuse(
                    &other.at,
                    "fairness on an action that another fairness formula takes with a state argument (census TMP4)",
                );
            }
            steps.push(step);
            self.out.spec.push(text);
        }
        super::group::check_named_groups(self)?;
        Ok(steps)
    }

    fn named_fair(&mut self, binders: &[&'m Binder], fair: &'m Expr) -> R<String> {
        let Kind::Fair(strong, subscript, action) = &fair.kind else {
            unreachable!("a fairness conjunct")
        };
        let Kind::Name(name, args) = &action.kind else {
            return refuse(
                &action.at,
                "fairness on an action expression that is not a named action (census TMP3, TMP4)",
            );
        };
        let Some(invocations) = self.invoked.get(name).cloned() else {
            return refuse(
                &action.at,
                &format!("fairness on {name}, which the step does not name (census TMP4)"),
            );
        };
        let mut text = format!(
            "{}fair {}",
            if *strong { "strong " } else { "" },
            self.global[name]
        );
        let vacuous = !binders.is_empty()
            && args.is_empty()
            && binders
                .iter()
                .all(|binder| self.nonempty_constant(binder.domain.as_ref()));
        if binders.is_empty() || vacuous {
            if args.iter().any(|arg| self.level_of(arg) > 0) {
                return refuse(&fair.at, "fairness on an action with a state argument");
            }
            if !args.is_empty() {
                let mut parts = Vec::new();
                for arg in args {
                    parts.push(self.ex(arg, &None, Mode::Plain)?.0);
                }
                text = format!("{text}({})", parts.join(", "));
            }
        } else {
            let mut domains = Vec::new();
            for binder in binders {
                let super::super::ast::Pattern::Name(bound) = &binder.pattern else {
                    return refuse(&binder.at, "fairness under a tuple binder");
                };
                let Some(domain) = &binder.domain else {
                    return refuse(&binder.at, "an unbounded quantifier");
                };
                domains.push((bound.clone(), self.ex(domain, &None, Mode::Plain)?.0));
            }
            let same_names = args.len() == domains.len()
                && args.iter().zip(&domains).all(|(arg, (bound, _))| {
                    matches!(&arg.kind, Kind::Name(name, inner) if name == bound && inner.is_empty())
                });
            let same_sets = invocations.iter().all(|invocation| {
                invocation.len() == domains.len()
                    && invocation
                        .iter()
                        .zip(&domains)
                        .all(|(seen, (_, domain))| seen.as_deref() == Some(domain))
            });
            if !same_names || !same_sets {
                return refuse(
                    &fair.at,
                    "fairness for each p in a set that is not the set the step chooses p from (census TMP4)",
                );
            }
        }
        self.fair_frame(text, subscript)
    }

    pub(super) fn fair_frame(&self, text: String, subscript: &'m Expr) -> R<String> {
        let mut variables = Vec::new();
        self.unchanged_vars(subscript, &None, &mut variables)?;
        variables.sort_unstable();
        variables.dedup();
        if variables.len() < self.model.variables.len() {
            let names: Vec<String> = variables
                .iter()
                .map(|index| self.global[&self.model.variables[*index].0].clone())
                .collect();
            return Ok(format!("{text} on ({})", names.join(", ")));
        }
        Ok(text)
    }
}
