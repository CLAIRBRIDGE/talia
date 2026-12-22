use super::*;
use crate::backend::rewrites::Before;

impl Simplify<'_, '_> {
    pub(super) fn let_form(
        &mut self,
        id: TlaId,
        bindings: Vec<(SymbolId, TlaId)>,
        value: TlaId,
        known: &Known,
    ) -> TlaId {
        use tla::Kind as K;
        let mut at = *known;
        let mut kept = vec![];
        let mut changed = false;
        let mut parts = vec![];
        let mut gone = vec![];
        for (name, bound) in &bindings {
            let scope = if self.primed.contains(name) {
                self.facts.across_a_prime(&at)
            } else {
                at
            };
            let next = self.rewrite(*bound, &scope);
            if self.logging() {
                parts.push((*bound, next));
            }
            if matches!(self.kind(next), K::Name(_) | K::Literal(_)) {
                self.facts.set_alias(&mut at, *name, next.0);
                changed = true;
                if self.logging() {
                    gone.push("let-name");
                }
                continue;
            }
            changed |= next != *bound;
            self.facts.set_let(&mut at, *name, next.0);
            kept.push((*name, next));
        }
        let mut body = self.rewrite(value, &at);
        if self.logging() {
            parts.push((value, body));
        }
        changed |= body != value;
        let mut out: Vec<(SymbolId, TlaId)> = vec![];
        while let Some((name, bound)) = kept.pop() {
            let mut uses = Uses::default();
            for (_, later) in &out {
                self.count_uses(*later, name, Place::default(), &mut uses);
            }
            self.count_uses(body, name, Place::default(), &mut uses);
            if uses.count == 0 {
                changed = true;
                if self.logging() {
                    gone.push("let-dead");
                }
                continue;
            }
            if uses.count == 1 && !uses.moved {
                changed = true;
                if self.logging() {
                    gone.push("let-one-use");
                }
                let substitutions = BTreeMap::from([(name, bound)]);
                let mut memo = HashMap::new();
                body = self
                    .lowering
                    .substitute_tla(body, &substitutions, &mut memo);
                for (_, later) in &mut out {
                    *later = self
                        .lowering
                        .substitute_tla(*later, &substitutions, &mut memo);
                }
                self.lowering.inlined_copies.extend(
                    memo.into_iter()
                        .filter(|(old, new)| *old != new.0)
                        .map(|(old, new)| (TlaId(old), new)),
                );
                continue;
            }
            out.insert(0, (name, bound));
        }
        if !changed {
            return id;
        }
        let result = if out.is_empty() {
            self.stands_for(id, body)
        } else {
            let value = K::Let {
                bindings: out,
                value: body,
            };
            self.replace(id, value)
        };
        for rule in gone {
            let parts = parts.clone();
            self.note(rule, Before::Input(id.0), result, || parts);
        }
        result
    }

    fn count_uses(&self, id: TlaId, name: SymbolId, place: Place, uses: &mut Uses) {
        use tla::Kind as K;
        if uses.count > 1 {
            return;
        }
        let kind = self.kind(id);
        if let K::Name(found) = kind {
            if *found == name {
                uses.count += 1;
                uses.moved |= place.binder || place.prime;
            }
            return;
        }
        let prime = place.prime || prime_form(kind);
        let plain = Place {
            prime,
            binder: place.binder,
        };
        let below = Place {
            prime,
            binder: true,
        };
        let mut visit = |id: TlaId, place: Place| self.count_uses(id, name, place, uses);
        match kind {
            K::Quant { domain, value, .. }
            | K::Choose {
                domain,
                predicate: value,
                ..
            }
            | K::SetFilter {
                domain,
                predicate: value,
                ..
            } => {
                visit(*domain, plain);
                visit(*value, below);
            }
            K::Map { binders, value } | K::SetMapCartesian { binders, value } => {
                for (_, domain) in binders {
                    visit(*domain, plain);
                }
                visit(*value, below);
            }
            K::SetMap {
                binders,
                value,
                predicate,
            } => {
                for (_, domain) in binders {
                    visit(*domain, plain);
                }
                visit(*value, below);
                if let Some(predicate) = predicate {
                    visit(*predicate, below);
                }
            }
            K::Lambda { body, .. } => visit(*body, below),
            K::LetOperator { body, value, .. } => {
                visit(*body, below);
                visit(*value, plain);
            }
            K::LetFunction {
                domain,
                body,
                value,
                ..
            } => {
                visit(*domain, below);
                visit(*body, below);
                visit(*value, plain);
            }
            K::Let { bindings, value } => {
                for (_, bound) in bindings {
                    visit(*bound, below);
                }
                visit(*value, plain);
            }
            K::Call(function, arguments) => {
                visit(*function, plain);
                let operator = !matches!(self.kind(*function), K::Builtin(_));
                for argument in arguments {
                    visit(
                        *argument,
                        Place {
                            prime,
                            binder: place.binder || operator,
                        },
                    );
                }
            }
            other => {
                let mut copy = other.clone();
                children(&mut copy, |child| visit(*child, plain));
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Place {
    prime: bool,
    binder: bool,
}

#[derive(Default)]
struct Uses {
    count: usize,
    moved: bool,
}
