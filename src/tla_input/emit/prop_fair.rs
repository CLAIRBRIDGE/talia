use super::super::ast::{Binder, Expr, Kind};
use super::super::instance_enabled::{Origin, Site};
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::expr::{Mode, Text, wrap};
use super::prop_walk::{RANGE, STOP, Walk};
use super::{Emitter, Env, R, lookup};

#[derive(Default)]
pub struct FairState<'m> {
    pub(super) path: Option<FairPath>,
    pub(super) slots: Vec<Slot>,
    pub(super) moved: premise::Moved<'m>,
}

pub(super) struct Slot {
    pub(super) reference: String,
    pub(super) name: String,
    pub(super) local: Option<String>,
}

#[derive(Clone)]
pub(super) struct FairPath {
    root: String,
    chain: Vec<(String, Place)>,
    blocked: Option<String>,
    inside: bool,
}

pub(super) fn short(at: &Place) -> String {
    let file = std::path::Path::new(&*at.file)
        .file_name()
        .map_or_else(|| at.file.to_string(), |name| name.to_string_lossy().into());
    format!("{file}:{}:{}", at.line, at.col)
}

pub(super) fn text_of(e: &Expr) -> String {
    match &e.kind {
        Kind::Name(name, args) if args.is_empty() => name.clone(),
        Kind::Num(value) => value.to_string(),
        Kind::SetEnum(items) if items.is_empty() => "{}".into(),
        Kind::Binary(op, a, b) => format!("{} {op} {}", text_of(a), text_of(b)),
        _ => format!("at {}", short(&e.at)),
    }
}

pub(super) fn operator(e: &Expr) -> String {
    match &e.kind {
        Kind::If(..) => "IF".into(),
        Kind::Case(..) => "CASE".into(),
        Kind::Let(..) => "LET".into(),
        Kind::Choose(..) => "CHOOSE".into(),
        Kind::Apply(..) => "function-valued action".into(),
        Kind::Quant(true, ..) => "bounded \\A".into(),
        Kind::Quant(false, ..) => "unbounded \\E".into(),
        Kind::Unchanged(_) => "UNCHANGED expression".into(),
        Kind::Enabled(_) => "ENABLED".into(),
        Kind::Action(..) => "an action bracket".into(),
        Kind::Fair(..) => "WF/SF".into(),
        Kind::Always(_) => "[]".into(),
        Kind::Eventually(_) => "<>".into(),
        Kind::Binary(op, ..) | Kind::Unary(op, _) => op.clone(),
        Kind::Junction(true, _) => "/\\".into(),
        Kind::Junction(false, _) => "\\/".into(),
        Kind::Name(name, _) => format!("the operator {name}"),
        _ => "this operator".into(),
    }
}

enum Way {
    Stay,
    Enter(String, Place, bool, bool),
    Block(String),
}

impl<'m> Emitter<'m> {
    pub(super) fn instance_def(&self, name: &str) -> bool {
        self.model
            .instances
            .iter()
            .any(|(_, _, names)| names.iter().any(|known| known == name))
    }

    pub(super) fn fair_path(&mut self, root: &str, chain: Vec<(String, Place)>) {
        let inside = chain.iter().any(|(name, _)| self.instance_def(name));
        self.pfair.path = Some(FairPath {
            root: root.into(),
            chain,
            blocked: None,
            inside,
        });
    }

    fn way(&self, e: &'m Expr, env: &Env<'m>) -> Way {
        if self.level_of(e) <= 1 {
            return Way::Stay;
        }
        match &e.kind {
            Kind::Junction(true, _) | Kind::Fair(..) => Way::Stay,
            Kind::Name(name, args) => {
                if lookup(env, name).is_some() {
                    return Way::Enter(name.clone(), e.at.clone(), false, false);
                }
                match self.model.global(name, &e.at) {
                    Ok(Global::Def(def)) => Way::Enter(
                        name.clone(),
                        def.at.clone(),
                        self.instance_def(name),
                        !args.is_empty(),
                    ),
                    _ => Way::Stay,
                }
            }
            Kind::Quant(..) if self.pfair.path.as_ref().is_some_and(|path| path.inside) => {
                Way::Stay
            }
            Kind::Quant(..) => Way::Block("a quantifier outside the instanced module".into()),
            _ => Way::Block(operator(e)),
        }
    }

    pub(super) fn tex(&mut self, e: &'m Expr, env: &Env<'m>) -> R<Text> {
        let saved = self.pfair.path.clone();
        let way = self.way(e, env);
        if let Some(path) = self.pfair.path.as_mut() {
            match way {
                Way::Stay => {}
                Way::Enter(name, at, inside, args) => {
                    path.chain.push((name, at));
                    path.inside |= inside;
                    if args && path.blocked.is_none() {
                        path.blocked = Some("an operator with arguments".into());
                    }
                }
                Way::Block(op) => {
                    if path.blocked.is_none() {
                        path.blocked = Some(op);
                    }
                }
            }
        }
        let result = self.tex_node(e, env);
        self.pfair.path = saved;
        result
    }

    pub(super) fn fair_refusal(
        &self,
        at: &Place,
        origin: Option<&Origin>,
        reason: &str,
    ) -> Refusal {
        if let Some(context) = &self.pfair.moved.context {
            return Refusal::unsupported(at.clone(), &format!("{context}: {reason}"));
        }
        let (root, mut chain) = match &self.pfair.path {
            Some(path) => (
                path.root.as_str(),
                path.chain
                    .iter()
                    .map(|(name, at)| format!("{name} ({})", short(at)))
                    .collect::<Vec<_>>()
                    .join(" -> "),
            ),
            None => ("?", String::new()),
        };
        for step in origin.map_or(&[][..], |origin| &origin.chain[..]) {
            let name = step.name.as_deref().unwrap_or("without a name");
            chain.push_str(&format!(
                " [INSTANCE {name} of {} at {}]",
                step.module,
                short(&step.at)
            ));
        }
        Refusal::unsupported(
            at.clone(),
            &format!("fairness inside PROPERTY {root}: {chain}: {reason}"),
        )
    }

    fn instance_name(&self, e: &'m Expr, env: &Env<'m>) -> Option<String> {
        let mut found = None;
        self.fair_reach(e, env, false, false, 0, &mut |node, _, _| {
            if let Kind::Name(name, _) = &node.kind
                && found.is_none()
                && self.instance_def(name)
            {
                found = Some(name.clone());
            }
            found.is_none()
        });
        found
    }

    fn classify(&self, fair: &'m Expr, env: &Env<'m>) -> R<&'m Origin> {
        let Kind::Fair(_, subscript, action) = &fair.kind else {
            unreachable!("a WF/SF node")
        };
        let Some(origin) = fair.enabled_instance.as_ref() else {
            return Err(self.fair_refusal(
                &fair.at,
                None,
                &format!(
                    "the abstract variable origin of {} is unavailable or outside the admitted instance path; ENABLED must bind abstract primes before substitution",
                    text_of(action)
                ),
            ));
        };
        if origin.chain.is_empty() {
            let concrete = |found: String| {
                self.fair_refusal(
                    &fair.at,
                    Some(origin),
                    &format!(
                        "WF/SF in {} over the instanced action {found}: TLC computes its ENABLED with the substitution applied to the primed variables; this translation does not reproduce it",
                        origin.module()
                    ),
                )
            };
            if let Some(found) = self.instance_name(action, env) {
                return Err(concrete(found));
            }
            if let Some(found) = self.instance_name(subscript, env) {
                return Err(concrete(format!(
                    "{} via subscript {found}",
                    text_of(action)
                )));
            }
            return Err(Refusal::unsupported(
                fair.at.clone(),
                "WF or SF inside a PROPERTY (census TMP10)",
            ));
        }
        if let Some(index) = origin
            .chain
            .iter()
            .position(|step| step.site == Site::Nested)
        {
            let module = origin
                .chain
                .get(index + 1)
                .map_or(origin.module(), |step| step.module.as_str());
            return Err(self.fair_refusal(
                &origin.chain[index].at,
                Some(origin),
                &format!("{module}: an INSTANCE inside an instanced module"),
            ));
        }
        if origin.chain.len() != 1 || origin.chain[0].site != Site::Named {
            return Err(self.fair_refusal(
                &fair.at,
                Some(origin),
                &format!(
                    "the abstract variable origin of {} is unavailable or outside the admitted instance path; ENABLED must bind abstract primes before substitution",
                    text_of(action)
                ),
            ));
        }
        if let Some(op) = self
            .pfair
            .path
            .as_ref()
            .and_then(|path| path.blocked.clone())
        {
            return Err(self.fair_refusal(
                &fair.at,
                Some(origin),
                &format!(
                    "WF/SF under {op}: only conjunctions, parameterless definitions and constant finite families inside the instanced module are admitted"
                ),
            ));
        }
        let cfg = &self.model.cfg;
        if let Some((_, at)) = &cfg.view {
            return Err(self.fair_refusal(at, Some(origin), "VIEW with this fairness property is not supported; TLC's reduced liveness graph is not reproduced"));
        }
        if let Some((_, at)) = &cfg.symmetry {
            return Err(self.fair_refusal(at, Some(origin), "SYMMETRY with this fairness property is not supported; TLC's symmetry reduction is unsound for liveness"));
        }
        Ok(origin)
    }

    pub(super) fn family_gate(
        &self,
        all: bool,
        binders: &'m [Binder],
        body: &'m Expr,
        env: &Env<'m>,
    ) -> R<()> {
        let Some(path) = &self.pfair.path else {
            return Ok(());
        };
        if path.blocked.is_some() || !path.inside {
            return Ok(());
        }
        let mut first = None;
        self.fair_reach(body, env, false, false, 0, &mut |node, _, _| {
            if first.is_none() && matches!(node.kind, Kind::Fair(..)) {
                first = Some(node);
            }
            first.is_none()
        });
        let Some(fair) = first else {
            return Ok(());
        };
        let origin = self.classify(fair, env)?;
        for binder in binders {
            let Some(domain) = &binder.domain else {
                return Err(self.fair_refusal(
                    &binder.at,
                    Some(origin),
                    "the fairness family domain is not a constant finite enumerable set",
                ));
            };
            let set = text_of(domain);
            let reason = if self.level_of(domain) >= 1 || self.fair_scan(domain, env).prime {
                format!(
                    "the fairness family domain {set} reads state; a fixed finite temporal family is required"
                )
            } else if !self.fair_finite(domain, env, 0) {
                format!("the fairness family domain {set} is not a constant finite enumerable set")
            } else if all && !self.nonempty_set(domain) {
                format!(
                    "the fairness family domain {set} is not proved non-empty; over an empty domain the property is TRUE, and TLC 1.7.4 stops on a tautology"
                )
            } else {
                continue;
            };
            return Err(self.fair_refusal(&domain.at, Some(origin), &reason));
        }
        Ok(())
    }

    pub(super) fn property_fair(&mut self, fair: &'m Expr, env: &Env<'m>) -> R<Text> {
        let Kind::Fair(strong, subscript, action) = &fair.kind else {
            unreachable!("a WF/SF node")
        };
        let origin = self.classify(fair, env)?;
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
        let scope = self.scope.len();
        let enabled = self.walk(vec![(&**action, env.clone())], &mut walk);
        self.scope.truncate(scope);
        self.pfair.slots.clear();
        if self.may_stop_in(action, env) || self.may_stop_in(subscript, env) {
            let reason = "a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved";
            walk.fails
                .push((STOP, self.fair_refusal(&action.at, Some(origin), reason)));
        }
        let range = self.range_fault(action, env, false);
        if let Some(node) = range.or_else(|| self.range_fault(subscript, env, false)) {
            let reason = format!(
                "the integer arithmetic {} is not constant within TLC 1.7.4's range for this translation",
                text_of(node)
            );
            walk.fails
                .push((RANGE, self.fair_refusal(&node.at, Some(origin), &reason)));
        }
        if let Some((_, refusal)) = walk.fails.into_iter().min_by_key(|(phase, _)| *phase) {
            return Err(refusal);
        }
        let taken = self.angled(action, subscript, env)?;
        let head = if *strong {
            format!("always {{ eventually {{ {enabled} }} }}")
        } else {
            format!("eventually {{ always {{ {enabled} }} }}")
        };
        Ok((
            format!("{head} => always {{ eventually {{ {} }} }}", taken.0),
            2,
        ))
    }

    pub(super) fn boxed(
        &mut self,
        action: &'m Expr,
        subscript: &'m Expr,
        env: &Env<'m>,
    ) -> R<Text> {
        let step = self.ex(action, env, Mode::Prop)?;
        let after = self.ex(subscript, env, Mode::PropPrimed)?;
        let before = self.ex(subscript, env, Mode::Prop)?;
        Ok((
            format!(
                "{} || {} == {}",
                wrap(step, 4),
                wrap(after, 6),
                wrap(before, 6)
            ),
            3,
        ))
    }

    pub(super) fn angled(
        &mut self,
        action: &'m Expr,
        subscript: &'m Expr,
        env: &Env<'m>,
    ) -> R<Text> {
        let after = self.ex(subscript, env, Mode::PropPrimed)?;
        let before = self.ex(subscript, env, Mode::Prop)?;
        let step = self.ex(action, env, Mode::Prop)?;
        Ok((
            format!(
                "{} != {} && {}",
                wrap(after, 6),
                wrap(before, 6),
                wrap(step, 5)
            ),
            4,
        ))
    }
}

pub(super) mod premise;
#[cfg(test)]
mod tests;
