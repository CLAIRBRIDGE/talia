use super::super::super::Place;
use super::super::super::ast::{DefBody, Expr, Kind};
use super::super::Emitter;
use super::super::stmt::children;
use std::collections::BTreeSet;

impl<'m> Emitter<'m> {
    pub(super) fn unset_stops(&self, origin: &Place) -> bool {
        let fair_roots = self
            .spec_parts()
            .map(|parts| parts.fair_roots)
            .unwrap_or_default();
        let mut reached = BTreeSet::new();
        for root in &fair_roots {
            self.names_reached(root, &mut reached, 0);
        }
        let of_step =
            self.step_formula.is_some_and(|step| step.at == *origin) && fair_roots.is_empty();
        let of_action = self.model.defs.values().any(|def| {
            def.at == *origin
                && self.invoked.contains_key(&def.name)
                && !self.enabled_actions.contains(&def.name)
                && !reached.contains(&def.name)
        });
        (of_step || of_action) && !self.enabled_or_property_fairness()
    }

    fn names_reached(&self, e: &Expr, out: &mut BTreeSet<String>, depth: usize) {
        if depth > 64 {
            return;
        }
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if let Kind::Name(name, _) = &e.kind
                && let Some(def) = self.model.def_named(name)
                && out.insert(def.name.clone())
                && let Some(body) = def_body(&def.body)
            {
                self.names_reached(body, out, depth + 1);
            }
            stack.extend(children(e));
        }
    }

    fn enabled_or_property_fairness(&self) -> bool {
        let mut seen = BTreeSet::new();
        let any_enabled = self
            .model
            .defs
            .values()
            .any(|def| has_enabled(def_body(&def.body)));
        any_enabled
            || self.model.cfg.properties.iter().any(|(name, _)| {
                self.model
                    .def_named(name)
                    .is_some_and(|def| self.reaches_fair(def_body(&def.body), &mut seen, 0))
            })
    }

    fn reaches_fair(&self, e: Option<&Expr>, seen: &mut BTreeSet<String>, depth: usize) -> bool {
        let Some(e) = e else {
            return false;
        };
        if depth > 64 {
            return true;
        }
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            match &e.kind {
                Kind::Fair(..) => return true,
                Kind::Name(name, _) if seen.insert(name.clone()) => {
                    if let Some(def) = self.model.def_named(name)
                        && self.reaches_fair(def_body(&def.body), seen, depth + 1)
                    {
                        return true;
                    }
                }
                _ => {}
            }
            stack.extend(children(e));
        }
        false
    }
}

fn def_body(body: &DefBody) -> Option<&Expr> {
    match body {
        DefBody::Expr(e) | DefBody::Function(_, e) => Some(e),
        DefBody::Instance(_) => None,
    }
}

fn has_enabled(e: Option<&Expr>) -> bool {
    let Some(e) = e else {
        return false;
    };
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if matches!(e.kind, Kind::Enabled(_)) {
            return true;
        }
        stack.extend(children(e));
    }
    false
}
