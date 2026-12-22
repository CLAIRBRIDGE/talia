use super::*;
use crate::backend::rewrites::Before::{Input, Output};

const MOST_VISITS: usize = 4_000_000;

impl Simplify<'_, '_> {
    pub(super) fn rewrite(&mut self, id: TlaId, known: &Known) -> TlaId {
        crate::stack::maybe_grow(|| self.rewrite_memo(id, known))
    }

    fn rewrite_memo(&mut self, id: TlaId, known: &Known) -> TlaId {
        if matches!(self.kind(id), tla::Kind::Literal(_) | tla::Kind::Builtin(_)) {
            return id;
        }
        self.visits += 1;
        if self.visits > MOST_VISITS {
            return id;
        }
        let key = (id.0, *known);
        if let Some(found) = self.memo.get(&key) {
            return *found;
        }
        let result = self.rewrite_node(id, known);
        self.memo.insert(key, result);
        result
    }

    pub(super) fn strict(&mut self, id: TlaId, known: &Known) -> TlaId {
        let mut kind = self.kind(id).clone();
        let mut at = *known;
        let mut changed = false;
        children(&mut kind, |child| {
            let next = self.rewrite(*child, &at);
            self.learn_evaluated(next, &mut at, 32);
            changed |= next != *child;
            *child = next;
        });
        if changed { self.replace(id, kind) } else { id }
    }

    pub(super) fn each(&mut self, id: TlaId, known: &Known) -> TlaId {
        let mut kind = self.kind(id).clone();
        let mut changed = false;
        children(&mut kind, |child| {
            let next = self.rewrite(*child, known);
            changed |= next != *child;
            *child = next;
        });
        if changed { self.replace(id, kind) } else { id }
    }

    fn rewrite_node(&mut self, id: TlaId, known: &Known) -> TlaId {
        use tla::{Binary as B, Kind as K, Unary as U};
        let kind = self.kind(id).clone();
        if matches!(
            kind,
            K::Or(_)
                | K::And(_)
                | K::Binary(B::Implies, ..)
                | K::If { .. }
                | K::Case(_)
                | K::Let { .. }
                | K::Unary(U::Not, _)
        ) && self.temporal(id)
        {
            return self.each(id, known);
        }
        match kind {
            K::Name(name) => {
                if let Some(alias) = self.facts.alias(known, name) {
                    let alias = self.stands_for(id, TlaId(alias));
                    return self.note("let-alias", Input(id.0), alias, Vec::new);
                }
                if let Some(target) = self.through.get(&name).copied()
                    && self
                        .definitions
                        .get(&name)
                        .is_some_and(|(count, _)| *count == 0)
                {
                    let skip = self.replace(id, K::Name(target));
                    return self.note("pass-through", Input(id.0), skip, Vec::new);
                }
                id
            }
            K::Literal(_) | K::Builtin(_) | K::Prime(_) => id,
            K::After(_) | K::Enabled(_) | K::Stutter { .. } | K::TemporalStep { .. } => {
                self.each(id, &self.facts.across_a_prime(known))
            }
            K::Fairness { .. } => self.each(id, &self.facts.across_a_prime(known)),
            K::Unary(U::Unchanged | U::Always | U::Eventually, _) => {
                self.each(id, &self.facts.across_a_prime(known))
            }
            K::Unary(U::Not, value) => {
                let next = self.rewrite(value, known);
                if let Some(truth) = self.truth(next) {
                    let folded = self.literal(!truth, id);
                    return self.note("fold-not", Input(id.0), folded, || vec![(value, next)]);
                }
                if next == value {
                    id
                } else {
                    self.replace(id, K::Unary(U::Not, next))
                }
            }
            K::Binary(B::Implies, left, right) => {
                let next = self.rewrite(left, known);
                match self.truth(next) {
                    Some(true) => {
                        let value = self.rewrite(right, known);
                        let folded = self.stands_for(id, value);
                        let parts = || vec![(left, next), (right, value)];
                        return self.note("fold-implies", Input(id.0), folded, parts);
                    }
                    Some(false) => {
                        let folded = self.literal(true, id);
                        return self
                            .note("fold-implies", Input(id.0), folded, || vec![(left, next)]);
                    }
                    None => {}
                }
                let mut at = *known;
                self.learn_evaluated(next, &mut at, 32);
                self.learn_true(next, &mut at);
                let value = self.rewrite(right, &at);
                if next == left && value == right {
                    id
                } else {
                    self.replace(id, K::Binary(B::Implies, next, value))
                }
            }
            K::Binary(operator @ (B::Equal | B::NotEqual), left, right) => {
                let result = self.strict(id, known);
                let K::Binary(_, new_left, new_right) = self.kind(result).clone() else {
                    return result;
                };
                if let Some((record, tag)) = self.tag_test(result)
                    && let Some((text, _)) = self.fact_text(record, known)
                    && let Some(known_tag) = self.facts.tag(known, &text)
                {
                    let same = known_tag == tag;
                    let value = same == (operator == B::Equal);
                    let folded = if !self.removal("known-tag", tla::FactClass::Local, id) {
                        self.literal(value, id)
                    } else {
                        self.fact_value("known-tag", id, id, value, known)
                    };
                    return self.note("known-tag", Output(result.0), folded, Vec::new);
                }
                if let (K::Unary(U::Domain, map), K::Set(values)) =
                    (self.kind(new_left).clone(), self.kind(new_right).clone())
                    && values.is_empty()
                    && let Some((text, _)) = self.fact_text(map, known)
                    && self.facts.is_nonempty(known, &text)
                {
                    let value = operator == B::NotEqual;
                    let folded = if !self.removal("proved-domain", tla::FactClass::Local, id) {
                        self.literal(value, id)
                    } else {
                        self.fact_value("proved-domain", id, id, value, known)
                    };
                    return self.note("proved-domain", Output(result.0), folded, Vec::new);
                }
                let _ = (left, right);
                result
            }
            K::Binary(B::Override, ..) => {
                let result = self.strict(id, known);
                let K::Binary(_, entry, map) = self.kind(result).clone() else {
                    return result;
                };
                let K::FunctionLiteral(entries) = self.kind(entry).clone() else {
                    return result;
                };
                let [(key, value)] = entries.as_slice() else {
                    return result;
                };
                match self.member_text(*key, map, known) {
                    Some((member, _, _))
                        if self.facts.is_proved(known, &member) && self.table(map) =>
                    {
                        let except = K::FunctionExcept {
                            source: map,
                            entries: vec![(vec![*key], *value)],
                        };
                        if !self.removal("proved-override", tla::FactClass::Local, id) {
                            let except = self.replace(id, except);
                            return self.note(
                                "proved-override",
                                Output(result.0),
                                except,
                                Vec::new,
                            );
                        }
                        let origin = self.lowering.module.expressions[id.0].origin.clone();
                        let module = &mut self.lowering.module;
                        let except = module.push(except, &origin);
                        let domain = module.push(K::Unary(U::Domain, map), &origin);
                        let inside = module.push(K::Binary(B::In, *key, domain), &origin);
                        let check = self.fact_check("proved-override", id, inside, known);
                        let checked = K::If {
                            condition: check,
                            yes: except,
                            no: except,
                        };
                        let checked = self.replace(id, checked);
                        self.note("proved-override", Output(result.0), checked, Vec::new)
                    }
                    _ => result,
                }
            }
            K::Binary(B::Greater, ..) => {
                let result = self.strict(id, known);
                let K::Binary(_, length, zero) = self.kind(result).clone() else {
                    return result;
                };
                if !matches!(self.kind(zero), K::Literal(tla::Literal::Int(value)) if value == "0")
                {
                    return result;
                }
                match self.slice_bound(length, known) {
                    Some(stop) => {
                        self.removal("slice-bound", tla::FactClass::Static, id);
                        let shorter = self.replace(id, K::Binary(B::Greater, stop, zero));
                        self.note("slice-bound", Output(result.0), shorter, Vec::new)
                    }
                    None => result,
                }
            }
            K::Binary(..) | K::Index(..) | K::Field(..) | K::Tuple(_) | K::Set(_) => {
                self.strict(id, known)
            }
            K::Record(_) | K::RecordSet(_) | K::FunctionSet { .. } | K::Unary(..) => {
                self.strict(id, known)
            }
            K::FunctionLiteral(_) | K::Except { .. } | K::FunctionExcept { .. } => {
                self.each(id, known)
            }
            K::And(values) => self.conjunction(id, values, known),
            K::Or(values) => {
                let mut out = vec![];
                let mut changed = false;
                let mut parts = vec![];
                for value in &values {
                    let next = self.rewrite(*value, known);
                    changed |= next != *value;
                    if self.logging() {
                        parts.push((*value, next));
                    }
                    if self.truth(next) == Some(false) {
                        changed = true;
                    } else {
                        out.push(next);
                    }
                }
                let folded =
                    out.len() != values.len() || (out.len() < 2 && changed) || out.is_empty();
                let result = match out.as_slice() {
                    [] => self.literal(false, id),
                    [one] if changed => self.stands_for(id, *one),
                    _ if changed => self.replace(id, K::Or(out)),
                    _ => id,
                };
                if folded {
                    self.note("fold-or", Input(id.0), result, || parts);
                }
                result
            }
            K::If { condition, yes, no } => {
                let next = self.rewrite(condition, known);
                let next = if !self.proved(next, known) {
                    next
                } else {
                    let proved = next;
                    let next = if self.removal("dominated-check", tla::FactClass::Local, next) {
                        self.fact_check("dominated-check", next, next, known)
                    } else {
                        self.literal(true, id)
                    };
                    self.note("dominated-check", Output(proved.0), next, Vec::new)
                };
                if let Some(truth) = self.truth(next) {
                    let arm = if truth { yes } else { no };
                    let value = self.rewrite(arm, known);
                    let folded = self.stands_for(id, value);
                    let parts = || vec![(condition, next), (arm, value)];
                    return self.note("fold-if", Input(id.0), folded, parts);
                }
                let mut at = *known;
                self.learn_evaluated(next, &mut at, 32);
                let mut inner = at;
                self.learn_true(next, &mut inner);
                let new_yes = self.rewrite(yes, &inner);
                let new_no = self.rewrite(no, &at);
                if next == condition && new_yes == yes && new_no == no {
                    id
                } else {
                    self.replace(
                        id,
                        K::If {
                            condition: next,
                            yes: new_yes,
                            no: new_no,
                        },
                    )
                }
            }
            K::Case(arms) => self.case(id, arms, known),
            K::Let { bindings, value } => self.let_form(id, bindings, value, known),
            K::LetOperator { .. } | K::LetFunction { .. } | K::Lambda { .. } => {
                self.each(id, &self.facts.across_a_prime(known))
            }
            K::Quant {
                universal,
                binder,
                domain,
                value,
            } => {
                let new_domain = self.rewrite(domain, known);
                let mut at = *known;
                self.learn_evaluated(new_domain, &mut at, 32);
                self.enter_binder(binder, new_domain, &mut at);
                let new_value = self.rewrite(value, &at);
                if new_domain == domain && new_value == value {
                    id
                } else {
                    self.replace(
                        id,
                        K::Quant {
                            universal,
                            binder,
                            domain: new_domain,
                            value: new_value,
                        },
                    )
                }
            }
            K::Choose {
                binder,
                domain,
                predicate,
            } => {
                let new_domain = self.rewrite(domain, known);
                let mut at = *known;
                self.learn_evaluated(new_domain, &mut at, 32);
                self.enter_binder(binder, new_domain, &mut at);
                let new_predicate = self.rewrite(predicate, &at);
                if new_domain == domain && new_predicate == predicate {
                    id
                } else {
                    self.replace(
                        id,
                        K::Choose {
                            binder,
                            domain: new_domain,
                            predicate: new_predicate,
                        },
                    )
                }
            }
            K::SetFilter {
                binder,
                domain,
                predicate,
            } => {
                let new_domain = self.rewrite(domain, known);
                let mut at = *known;
                self.learn_evaluated(new_domain, &mut at, 32);
                self.enter_binder(binder, new_domain, &mut at);
                let new_predicate = self.rewrite(predicate, &at);
                if self.truth(new_predicate) == Some(true) {
                    let folded = self.stands_for(id, new_domain);
                    let parts = || vec![(domain, new_domain), (predicate, new_predicate)];
                    return self.note("fold-filter", Input(id.0), folded, parts);
                }
                if new_domain == domain && new_predicate == predicate {
                    id
                } else {
                    self.replace(
                        id,
                        K::SetFilter {
                            binder,
                            domain: new_domain,
                            predicate: new_predicate,
                        },
                    )
                }
            }
            K::Map { binders, value } => {
                let (binders, inner, same) = self.binders(binders, known);
                let new_value = self.rewrite(value, &inner);
                if same && new_value == value {
                    id
                } else {
                    self.replace(
                        id,
                        K::Map {
                            binders,
                            value: new_value,
                        },
                    )
                }
            }
            K::SetMapCartesian { binders, value } => {
                let (binders, inner, same) = self.binders(binders, known);
                let new_value = self.rewrite(value, &inner);
                if same && new_value == value {
                    id
                } else {
                    self.replace(
                        id,
                        K::SetMapCartesian {
                            binders,
                            value: new_value,
                        },
                    )
                }
            }
            K::SetMap {
                binders,
                value,
                predicate,
            } => {
                let (binders, mut inner, same) = self.binders(binders, known);
                let new_predicate = predicate.map(|predicate| self.rewrite(predicate, &inner));
                if let Some(predicate) = new_predicate {
                    self.learn_evaluated(predicate, &mut inner, 32);
                    self.learn_true(predicate, &mut inner);
                }
                let new_value = self.rewrite(value, &inner);
                if same && new_value == value && new_predicate == predicate {
                    id
                } else {
                    self.replace(
                        id,
                        K::SetMap {
                            binders,
                            value: new_value,
                            predicate: new_predicate,
                        },
                    )
                }
            }
            K::Call(function, arguments) => self.call(id, function, arguments, known),
        }
    }
}
