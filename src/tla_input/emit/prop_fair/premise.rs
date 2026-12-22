use super::super::super::ast::{Binder, DefBody, Expr, Kind, Pattern};
use super::super::super::cfg::Value;
use super::super::super::scope::Global;
use super::super::super::{Refusal, Warning};
use super::super::expr::{Mode, Text};
use super::super::prop_walk::{RANGE, STOP, Walk};
use super::super::{Emitter, Env, R, lookup};
use super::{Slot, short, text_of};

pub(crate) const CAP: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Why {
    Whole,
}

#[derive(Clone)]
struct Formula<'m> {
    binders: Vec<&'m Binder>,
    fair: &'m Expr,
    why: Why,
}

#[derive(Default)]
pub(crate) struct Moved<'m> {
    formulas: Vec<Formula<'m>>,
    premise: Option<String>,
    pub(crate) context: Option<String>,
    pub(crate) wide: bool,
}

fn call_text(action: &Expr) -> String {
    match &action.kind {
        Kind::Name(name, args) if !args.is_empty() => {
            let args: Vec<String> = args.iter().map(text_of).collect();
            format!("{name}({})", args.join(", "))
        }
        _ => text_of(action),
    }
}

impl<'m> Emitter<'m> {
    pub(crate) fn move_fair(&mut self, binders: &[&'m Binder], fair: &'m Expr, why: Why) {
        self.pfair.moved.formulas.push(Formula {
            binders: binders.to_vec(),
            fair,
            why,
        });
    }

    pub(crate) fn is_moved(&self, fair: &Expr) -> bool {
        self.pfair
            .moved
            .formulas
            .iter()
            .any(|formula| std::ptr::eq(formula.fair, fair))
    }

    pub(crate) fn with_premise(&mut self, part: Text) -> R<Text> {
        if self.pfair.moved.formulas.is_empty() {
            return Ok(part);
        }
        let premise = match self.pfair.moved.premise.clone() {
            Some(premise) => premise,
            None => {
                let path = self.pfair.path.take();
                let built = self.premise();
                self.pfair.path = path;
                self.pfair.moved.context = None;
                self.pfair.moved.wide = false;
                let premise = built?;
                self.pfair.moved.premise = Some(premise.clone());
                self.premise_warnings();
                premise
            }
        };
        Ok((format!("({premise}) => ({})", part.0), 2))
    }

    pub(crate) fn premise_notes(&mut self) {
        if self.pfair.moved.premise.is_some() {
            return;
        }
        for formula in &self.pfair.moved.formulas {
            self.out.notes.push(format!(
                "{}: this fairness is not written: no PROPERTY of the cfg has a part that TLC checks under fairness, so TLC does not evaluate it",
                formula.fair.at
            ));
        }
    }

    fn premise_warnings(&mut self) {
        for formula in &self.pfair.moved.formulas {
            let Kind::Fair(_, _, action) = &formula.fair.kind else {
                continue;
            };
            let fact = match formula.why {
                Why::Whole => {
                    let name = call_text(action);
                    format!(
                        "the spec makes {name} fair, and Next does not take {name} as a whole alternative."
                    )
                }
            };
            self.out.warnings.push(Warning {
                at: formula.fair.at.clone(),
                lines: vec![
                    fact,
                    "A property can hold here only because no fair behavior exists.".into(),
                ],
            });
        }
    }

    pub(crate) fn wide_arith(&self, node: &'m Expr, env: &Env<'m>) -> bool {
        if !self.pfair.moved.wide {
            return false;
        }
        match &node.kind {
            Kind::Binary(op, _, b) => match op.as_str() {
                "+" | "-" | "*" => true,
                "\\div" | "%" => self.fair_int(b, env, 0).is_some_and(|b| b > 0),
                "^" => self.fair_int(b, env, 0).is_some_and(|b| b >= 1),
                _ => false,
            },
            Kind::Unary(op, _) => op == "-",
            _ => false,
        }
    }

    fn const_size(&self, e: &'m Expr, env: &Env<'m>, depth: usize) -> Option<usize> {
        if depth > 16 {
            return None;
        }
        match &e.kind {
            Kind::SetEnum(items) => Some(items.len()),
            Kind::Binary(op, a, b) if op == ".." => {
                let (a, b) = (self.fair_int(a, env, 0)?, self.fair_int(b, env, 0)?);
                Some(usize::try_from((b - a + 1).max(0)).ok()?)
            }
            Kind::Name(name, args) if args.is_empty() && lookup(env, name).is_none() => {
                match self.model.global(name, &e.at).ok()? {
                    Global::Const(_, Value::Set(items)) => Some(items.len()),
                    Global::Def(def) if def.params.is_empty() => match &def.body {
                        DefBody::Expr(body) => self.const_size(body, &None, depth + 1),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn premise(&mut self) -> R<String> {
        let model = self.model;
        let cfg = &model.cfg;
        let first = self.pfair.moved.formulas[0].fair.at.clone();
        let refuse = |at: &super::super::super::Place, reason: &str| {
            Err(Refusal::unsupported(
                at.clone(),
                &format!(
                    "fairness of the spec at {}, checked as a premise of each temporal PROPERTY: {reason}",
                    short(&first)
                ),
            ))
        };
        if let Some((_, at)) = &cfg.view {
            return refuse(
                at,
                "VIEW is not supported with it; TLC's reduced liveness graph is not reproduced",
            );
        }
        if let Some((_, at)) = &cfg.symmetry {
            return refuse(
                at,
                "SYMMETRY is not supported with it; TLC's symmetry reduction is unsound for liveness",
            );
        }
        let mut instances = 0usize;
        for formula in self.pfair.moved.formulas.clone() {
            let mut count = 1usize;
            for binder in &formula.binders {
                let size = binder
                    .domain
                    .as_ref()
                    .and_then(|domain| self.const_size(domain, &None, 0));
                count = count.saturating_mul(size.unwrap_or(CAP + 1));
            }
            instances = instances.saturating_add(count);
        }
        if instances > CAP {
            return refuse(
                &first,
                &format!(
                    "more than {CAP} moved fairness instances; each one doubles the liveness check, and the import stops at {CAP}"
                ),
            );
        }
        let mut parts = Vec::new();
        for formula in self.pfair.moved.formulas.clone() {
            let scope = self.scope.len();
            let part = self.premise_one(&formula);
            self.scope.truncate(scope);
            self.pfair.slots.clear();
            parts.push(format!("({})", part?));
        }
        Ok(parts.join(" && "))
    }

    fn premise_one(&mut self, formula: &Formula<'m>) -> R<String> {
        let fair = formula.fair;
        let Kind::Fair(strong, subscript, action) = &fair.kind else {
            unreachable!("a moved fairness formula")
        };
        let Some(origin) = fair.enabled_instance.as_ref() else {
            unreachable!("move_fair takes a formula with its origin")
        };
        self.pfair.moved.context = Some(format!(
            "fairness on {} of the spec at {}, checked as a premise of each temporal PROPERTY",
            call_text(action),
            short(&fair.at)
        ));
        self.pfair.moved.wide = false;
        let mut env: Env<'m> = None;
        let mut heads = Vec::new();
        for binder in &formula.binders {
            let reason = match (&binder.pattern, &binder.domain) {
                (Pattern::Name(_), Some(domain)) => {
                    if self.level_of(domain) >= 1 || self.fair_scan(domain, &env).prime {
                        Some(format!(
                            "the fairness family domain {} reads state; a fixed finite family is required",
                            text_of(domain)
                        ))
                    } else if !self.fair_finite(domain, &env, 0) {
                        Some(format!(
                            "the fairness family domain {} is not a constant finite enumerable set",
                            text_of(domain)
                        ))
                    } else if !self.nonempty_set(domain)
                        && !self
                            .const_size(domain, &env, 0)
                            .is_some_and(|size| size > 0)
                    {
                        Some(format!(
                            "the fairness family domain {} is not proved non-empty",
                            text_of(domain)
                        ))
                    } else {
                        None
                    }
                }
                _ => Some("a fairness family that is not \\A x \\in S".into()),
            };
            if let Some(reason) = reason {
                return Err(self.fair_refusal(&binder.at, Some(origin), &reason));
            }
            let (text, inner, _) = self.binders(std::slice::from_ref(*binder), &env, Mode::Prop)?;
            env = inner;
            heads.push(text);
        }
        self.pfair.moved.wide = true;
        self.pfair.slots = origin
            .variables()
            .iter()
            .map(|(name, reference)| Slot {
                reference: reference.clone(),
                name: name.clone(),
                local: None,
            })
            .collect();
        let mut walk = Walk {
            fails: Vec::new(),
            subscript,
            sub_env: env.clone(),
            depth: 0,
            origin,
        };
        let enabled = self.walk(vec![(&**action, env.clone())], &mut walk);
        self.pfair.slots.clear();
        if self.may_stop_in(action, &env) || self.may_stop_in(subscript, &env) {
            let reason = "a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved";
            walk.fails
                .push((STOP, self.fair_refusal(&action.at, Some(origin), reason)));
        }
        let range = self.range_fault(action, &env, false);
        if let Some(node) = range.or_else(|| self.range_fault(subscript, &env, false)) {
            let reason = format!(
                "the integer arithmetic {} is not admitted here (only +, -, * on state values, and \\div, %, ^ with a constant divisor or exponent)",
                text_of(node)
            );
            walk.fails
                .push((RANGE, self.fair_refusal(&node.at, Some(origin), &reason)));
        }
        if let Some((_, refusal)) = walk.fails.into_iter().min_by_key(|(phase, _)| *phase) {
            return Err(refusal);
        }
        let taken = self.angled(action, subscript, &env)?;
        let head = if *strong {
            format!("always {{ eventually {{ {enabled} }} }}")
        } else {
            format!("eventually {{ always {{ {enabled} }} }}")
        };
        let mut text = format!("{head} => always {{ eventually {{ {} }} }}", taken.0);
        for binders in heads.into_iter().rev() {
            text = format!("all {binders} {{ {text} }}");
        }
        Ok(text)
    }
}
