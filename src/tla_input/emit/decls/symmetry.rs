use super::super::super::ast::{DefBody, Expr, Kind};
use super::super::super::cfg::Value;
use super::super::super::scope::Global;
use super::super::super::{Place, Refusal};
use super::super::{Emitter, R};
use std::collections::BTreeSet;

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub(super) fn symmetry_clause(&mut self, name: &str, at: &Place) -> R<()> {
        let body = self.def_body(name, at)?;
        let mut sizes = Vec::new();
        if self.small_sets(body, &mut sizes, 0) {
            self.out.notes.push(format!(
                "{at}: SYMMETRY {name} is not written: each set under Permutations has at most one element ({}), so its only permutation is the identity and TLC's reduction merges no states",
                sizes.join(", ")
            ));
            return Ok(());
        }
        let mut sets = Vec::new();
        self.symmetry_sets(body, &mut sets)?;
        self.out.spec.push(format!("symmetric {}", sets.join(", ")));
        Ok(())
    }

    fn small_sets(&self, e: &'m Expr, out: &mut Vec<String>, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match &e.kind {
            Kind::Binary(op, a, b) if op == "\\cup" => {
                self.small_sets(a, out, depth + 1) && self.small_sets(b, out, depth + 1)
            }
            Kind::Name(name, args)
                if args.len() == 1 && self.model.table_op(name, &e.at) == Some("Permutations") =>
            {
                let Kind::Name(set, inner) = &args[0].kind else {
                    return false;
                };
                if !inner.is_empty() {
                    return false;
                }
                let values = match self.model.global(set, &args[0].at) {
                    Ok(Global::Const(_, Value::Set(items))) => items
                        .iter()
                        .map(|item| match item {
                            Value::Model(value) => Some(value.clone()),
                            _ => None,
                        })
                        .collect::<Option<BTreeSet<String>>>(),
                    Ok(Global::Def(def)) if self.model_value_set(def) => {
                        let DefBody::Expr(body) = &def.body else {
                            return false;
                        };
                        let Kind::SetEnum(items) = &body.kind else {
                            return false;
                        };
                        items
                            .iter()
                            .map(|item| match &item.kind {
                                Kind::Name(name, _) => match self.model.global(name, &item.at) {
                                    Ok(Global::Const(_, Value::Model(value))) => {
                                        Some(value.clone())
                                    }
                                    _ => None,
                                },
                                _ => None,
                            })
                            .collect::<Option<BTreeSet<String>>>()
                    }
                    _ => None,
                };
                match values {
                    Some(values) if values.len() <= 1 => {
                        out.push(format!("{set} has {}", values.len()));
                        true
                    }
                    _ => false,
                }
            }
            Kind::Name(name, args) if args.is_empty() => match self.def_body(name, &e.at) {
                Ok(body) => self.small_sets(body, out, depth + 1),
                Err(_) => false,
            },
            _ => false,
        }
    }

    pub(in super::super) fn symmetric_values(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        if let Some((name, at)) = &self.model.cfg.symmetry
            && let Ok(body) = self.def_body(name, at)
            && !self.small_sets(body, &mut Vec::new(), 0)
        {
            self.permuted_values(body, &mut out, 0);
        }
        out
    }

    fn permuted_values(&self, e: &'m Expr, out: &mut BTreeSet<String>, depth: usize) {
        if depth > 32 {
            return;
        }
        match &e.kind {
            Kind::Binary(op, a, b) if op == "\\cup" => {
                self.permuted_values(a, out, depth + 1);
                self.permuted_values(b, out, depth + 1);
            }
            Kind::Name(name, args)
                if args.len() == 1 && self.model.table_op(name, &e.at) == Some("Permutations") =>
            {
                let Kind::Name(set, inner) = &args[0].kind else {
                    return;
                };
                match self.model.global(set, &args[0].at) {
                    Ok(Global::Const(_, Value::Set(items))) if inner.is_empty() => {
                        for item in items {
                            if let Value::Model(value) = item {
                                out.insert(value.clone());
                            }
                        }
                    }
                    Ok(Global::Def(def)) if inner.is_empty() && self.model_value_set(def) => {
                        if let DefBody::Expr(body) = &def.body
                            && let Kind::SetEnum(items) = &body.kind
                        {
                            for item in items {
                                if let Kind::Name(name, _) = &item.kind
                                    && let Ok(Global::Const(_, Value::Model(value))) =
                                        self.model.global(name, &item.at)
                                {
                                    out.insert(value.clone());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Kind::Name(name, args) if args.is_empty() => {
                if let Ok(body) = self.def_body(name, &e.at) {
                    self.permuted_values(body, out, depth + 1);
                }
            }
            _ => {}
        }
    }

    pub(super) fn symmetry_sets(&mut self, e: &'m Expr, out: &mut Vec<String>) -> R<()> {
        match &e.kind {
            Kind::Binary(op, a, b) if op == "\\cup" => {
                self.symmetry_sets(a, out)?;
                self.symmetry_sets(b, out)
            }
            Kind::Name(name, args)
                if args.len() == 1 && self.model.table_op(name, &e.at) == Some("Permutations") =>
            {
                match &args[0].kind {
                    Kind::Name(set, inner) if inner.is_empty() => {
                        match self.model.global(set, &args[0].at)? {
                            Global::Const(index, Value::Set(items))
                                if items.iter().all(|item| matches!(item, Value::Model(_))) =>
                            {
                                self.used_consts.insert(index);
                                out.push(self.global[set].clone());
                                Ok(())
                            }
                            Global::Def(def) if self.model_value_set(def) => {
                                self.needed.insert(def.name.clone());
                                out.push(self.global[&def.name].clone());
                                Ok(())
                            }
                            _ => refuse(
                                &args[0].at,
                                "SYMMETRY over a set that is not a cfg set of model values (census TLC7)",
                            ),
                        }
                    }
                    _ => refuse(&args[0].at, "SYMMETRY over a computed set (census TLC7)"),
                }
            }
            Kind::Name(name, args) if args.is_empty() => {
                let body = self.def_body(name, &e.at)?;
                self.symmetry_sets(body, out)
            }
            _ => refuse(&e.at, "a SYMMETRY of this shape (census TLC7)"),
        }
    }
}
