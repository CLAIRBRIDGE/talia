use super::super::Warning;
use super::super::ast::{Binder, DefBody, Expr, Kind, Pattern};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::expr::{ATOM, Mode, wrap};
use super::stmt::{Path, Stmt, children};
use super::{Emitter, Env, R};

const NOTE: &str = "# TLC: no step from an empty set. Delete this line to get Talia's error.";

fn reads(e: &Expr, names: &[&str]) -> bool {
    if let Kind::Name(name, _) = &e.kind
        && names.contains(&name.as_str())
    {
        return true;
    }
    children(e).into_iter().any(|child| reads(child, names))
}

impl<'m> Emitter<'m> {
    pub(super) fn empty_guards(
        &mut self,
        binders: &'m [Binder],
        env: &Env<'m>,
        path: &Path,
    ) -> R<Vec<Stmt>> {
        let own: Vec<&str> = binders
            .iter()
            .flat_map(|binder| match &binder.pattern {
                Pattern::Name(name) => vec![name.as_str()],
                Pattern::Tuple(names) => names.iter().map(String::as_str).collect(),
            })
            .collect();
        let mut guards = Vec::new();
        for binder in binders {
            let Some(domain) = &binder.domain else {
                continue;
            };
            if self.level_of(domain) > 0
                || reads(domain, &own)
                || self.known_nonempty(domain)
                || self.special_set(domain, env)
            {
                continue;
            }
            let text = wrap(self.ex(domain, env, Mode::Action(path))?, ATOM);
            let guard = format!("require {text} != {{}}");
            if self.empty(domain, 0) {
                self.out.warnings.push(Warning {
                    at: domain.at.clone(),
                    lines: vec![
                        "the set of this step is empty, so the step can never happen.".into(),
                        "TLC never takes this step.".into(),
                        format!(
                            "Talia added the line \"{guard}\" before the step, so the imported model also never takes it."
                        ),
                        "Delete that line in the .tal file to get Talia's error for a choice from an empty set."
                            .into(),
                    ],
                });
            }
            guards.push(Stmt::Line(format!("{guard} {NOTE}")));
        }
        Ok(guards)
    }

    fn known_nonempty(&self, e: &Expr) -> bool {
        self.nonempty_set(e)
            || self.int_range(e) == Some(true)
            || match &e.kind {
                Kind::Unary(op, _) => op == "SUBSET",
                Kind::Name(name, items) if name == "\\X" => {
                    items.iter().all(|item| self.known_nonempty(item))
                }
                Kind::Binary(op, a, b) if op == "\\cup" => {
                    self.known_nonempty(a) || self.known_nonempty(b)
                }
                Kind::SetMap(_, binders) => binders.iter().all(|binder| {
                    binder
                        .domain
                        .as_ref()
                        .is_some_and(|domain| self.known_nonempty(domain))
                }),
                _ => false,
            }
    }

    fn int_range(&self, e: &Expr) -> Option<bool> {
        let Kind::Binary(op, a, b) = &e.kind else {
            return None;
        };
        (op == "..").then_some(())?;
        Some(self.const_int(a)? <= self.const_int(b)?)
    }

    fn const_int(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            Kind::Num(n) => Some(*n),
            Kind::Unary(op, inner) if op == "-" => self.const_int(inner).map(|n| -n),
            Kind::Name(name, args) if args.is_empty() => match self.model.global(name, &e.at) {
                Ok(Global::Const(_, Value::Int(n))) => Some(*n),
                _ => None,
            },
            _ => None,
        }
    }

    fn empty(&self, e: &Expr, depth: usize) -> bool {
        match &e.kind {
            Kind::SetEnum(items) => items.is_empty(),
            Kind::Binary(op, a, b) if op == "\\cup" => self.empty(a, depth) && self.empty(b, depth),
            Kind::Binary(op, _, _) if op == ".." => self.int_range(e) == Some(false),
            Kind::Name(name, args) if args.is_empty() && depth < 16 => {
                match self.model.global(name, &e.at) {
                    Ok(Global::Const(_, Value::Set(items))) => items.is_empty(),
                    Ok(Global::Def(def)) if def.params.is_empty() => {
                        matches!(&def.body, DefBody::Expr(body) if self.empty(body, depth + 1))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}
