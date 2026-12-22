use super::*;
use crate::backend::rewrites::Before::{Input, Output};

fn is_comparison(kind: &tla::Kind) -> bool {
    use tla::{Binary as B, Kind as K};
    matches!(
        kind,
        K::Binary(
            B::Equal
                | B::NotEqual
                | B::Less
                | B::Greater
                | B::LessEqual
                | B::GreaterEqual
                | B::In
                | B::NotIn
                | B::SubsetEq,
            ..
        ) | K::Unary(tla::Unary::Not, _)
            | K::Quant { .. }
            | K::Literal(tla::Literal::Bool(_))
    )
}

impl Simplify<'_, '_> {
    pub(super) fn conjunction(&mut self, id: TlaId, values: Vec<TlaId>, known: &Known) -> TlaId {
        let mut at = *known;
        let mut out = vec![];
        let mut changed = false;
        let mut parts = vec![];
        let mut dropped = vec![];
        let mut truths = 0;
        for value in &values {
            let mut next = self.rewrite(*value, &at);
            changed |= next != *value;
            if self.logging() {
                parts.push((*value, next));
            }
            if self.truth(next) == Some(true) {
                changed = true;
                truths += 1;
                continue;
            }
            if self.proved(next, &at) {
                changed = true;
                if !self.removal("dominated-check", tla::FactClass::Local, next) {
                    if self.logging() {
                        dropped.push(self.lowering.last_entry());
                    }
                    continue;
                }
                let proved = next;
                next = self.fact_check("dominated-check", next, *value, &at);
                self.note("dominated-check", Output(proved.0), next, Vec::new);
            }
            self.learn_evaluated(next, &mut at, 32);
            self.learn_true(next, &mut at);
            out.push(next);
        }
        let unwrapped = out.len() == 1 && changed && values.len() == 1;
        let result = match out.as_slice() {
            [] => self.literal(true, id),
            [one] if changed => self.stands_for(id, *one),
            _ if changed => self.replace(id, tla::Kind::And(out)),
            _ => id,
        };
        for entry in dropped {
            let parts = parts.clone();
            self.lowering
                .complete_entry(entry, Input(id.0), result, || parts);
        }
        if truths > 0 || unwrapped || values.is_empty() {
            self.note("fold-and", Input(id.0), result, || parts);
        }
        result
    }

    pub(super) fn case(
        &mut self,
        id: TlaId,
        arms: Vec<(Option<TlaId>, TlaId)>,
        known: &Known,
    ) -> TlaId {
        let mut at = *known;
        let mut out = vec![];
        let mut changed = false;
        let mut parts = vec![];
        for (guard, value) in &arms {
            let Some(guard) = guard else {
                let next = self.rewrite(*value, &at);
                if self.logging() {
                    parts.push((*value, next));
                }
                changed |= next != *value;
                out.push((None, next));
                break;
            };
            let next = self.rewrite(*guard, &at);
            let next = if !self.proved(next, &at) {
                next
            } else {
                let proved = next;
                let next = if self.removal("dominated-check", tla::FactClass::Local, next) {
                    self.fact_check("dominated-check", next, *guard, &at)
                } else {
                    self.literal(true, id)
                };
                self.note("dominated-check", Output(proved.0), next, Vec::new)
            };
            changed |= next != *guard;
            if self.logging() {
                parts.push((*guard, next));
            }
            match self.truth(next) {
                Some(false) => continue,
                Some(true) => {
                    let new_value = self.rewrite(*value, &at);
                    if self.logging() {
                        parts.push((*value, new_value));
                    }
                    changed = true;
                    out.push((None, new_value));
                    break;
                }
                None => {}
            }
            self.learn_evaluated(next, &mut at, 32);
            let mut inner = at;
            self.learn_true(next, &mut inner);
            let new_value = self.rewrite(*value, &inner);
            if self.logging() {
                parts.push((*value, new_value));
            }
            changed |= new_value != *value;
            out.push((Some(next), new_value));
        }
        let same_arms = out.len() == arms.len()
            && out
                .iter()
                .zip(&arms)
                .all(|(new, old)| new.0.is_some() == old.0.is_some());
        let (rule, result) = match out.as_slice() {
            [] => ("fold-case", id),
            [(None, value)] => ("fold-case", self.stands_for(id, *value)),
            [(Some(guard), yes), (None, no)]
                if is_comparison(self.kind(*guard))
                    && self.truth(*yes) == Some(true)
                    && self.truth(*no) == Some(false) =>
            {
                ("boolean-case", self.stands_for(id, *guard))
            }
            [(Some(guard), yes), (None, no)]
                if is_comparison(self.kind(*guard))
                    && self.truth(*yes) == Some(false)
                    && self.truth(*no) == Some(true) =>
            {
                let not = tla::Kind::Unary(tla::Unary::Not, *guard);
                ("boolean-case", self.replace(id, not))
            }
            _ if changed || out.len() != arms.len() => {
                ("fold-case", self.replace(id, tla::Kind::Case(out)))
            }
            _ => ("fold-case", id),
        };
        if result != id && (rule == "boolean-case" || !same_arms) {
            self.note(rule, Input(id.0), result, || parts);
        }
        result
    }

    pub(super) fn call(
        &mut self,
        id: TlaId,
        function: TlaId,
        arguments: Vec<TlaId>,
        known: &Known,
    ) -> TlaId {
        use tla::Kind as K;
        match self.kind(function).clone() {
            K::Builtin(tla::Builtin::Assert) if self.internal_check(id) => id,
            K::Builtin(tla::Builtin::Assert) => {
                let next = self.rewrite(arguments[0], known);
                if self.truth(next) == Some(true) {
                    let folded = self.literal(true, id);
                    let parts = || vec![(arguments[0], next)];
                    return self.note("fold-assert", Input(id.0), folded, parts);
                }
                if self.proved(next, known) {
                    let removed = if !self.removal("dominated-check", tla::FactClass::Local, id) {
                        self.literal(true, id)
                    } else {
                        self.fact_check("dominated-check", id, arguments[0], known)
                    };
                    return self.note("dominated-check", Input(id.0), removed, Vec::new);
                }
                if next == arguments[0] {
                    id
                } else {
                    self.replace(id, K::Call(function, vec![next, arguments[1]]))
                }
            }
            K::Builtin(_) => self.strict(id, known),
            K::Name(name) => {
                let safe = self.prime_free.contains(&name);
                let at = if safe {
                    *known
                } else {
                    self.facts.across_a_prime(known)
                };
                let mut changed = false;
                let mut out = vec![];
                for argument in &arguments {
                    let next = self.rewrite(*argument, &at);
                    changed |= next != *argument;
                    out.push(next);
                }
                let target = self.through.get(&name).copied().unwrap_or(name);
                let new_function = if let Some(alias) = self.facts.alias(known, name) {
                    self.note("let-alias", Input(function.0), TlaId(alias), Vec::new)
                } else if target != name {
                    changed = true;
                    let origin = self.lowering.module.expressions[function.0].origin.clone();
                    let skip = self.lowering.module.push(K::Name(target), &origin);
                    self.note("pass-through", Input(function.0), skip, Vec::new)
                } else {
                    function
                };
                changed |= new_function != function;
                if changed {
                    self.replace(id, K::Call(new_function, out))
                } else {
                    id
                }
            }
            _ => self.each(id, &self.facts.across_a_prime(known)),
        }
    }

    pub(super) fn slice_bound(&self, length: TlaId, known: &Known) -> Option<TlaId> {
        use tla::Kind as K;
        let length_of = |pass: &Self, id: TlaId| match pass.kind(id) {
            K::Call(function, arguments)
                if matches!(pass.kind(*function), K::Builtin(tla::Builtin::Len)) =>
            {
                arguments.first().copied()
            }
            _ => None,
        };
        let K::Call(function, slice) = self.kind(length_of(self, length)?).clone() else {
            return None;
        };
        let [sequence, first, stop] = slice.as_slice() else {
            return None;
        };
        if !matches!(self.kind(function), K::Builtin(tla::Builtin::SubSeq))
            || !matches!(self.kind(*first), K::Literal(tla::Literal::Int(one)) if one == "1")
            || !matches!(self.kind(*sequence), K::Name(name)
                if self.facts.is_rigid(known, *name)
                    || (!self.lowering.nested && self.lowering.module.variables.contains(name)))
        {
            return None;
        }
        let K::If { condition, yes, no } = self.kind(*stop).clone() else {
            return None;
        };
        let K::Binary(tla::Binary::Greater, wanted, limit) = self.kind(condition).clone() else {
            return None;
        };
        let text = |pass: &Self, id: TlaId| pass.fact_text(id, known).map(|(text, _)| text);
        let sequence_text = text(self, *sequence)?;
        if text(self, length_of(self, limit)?)? != sequence_text
            || text(self, length_of(self, yes)?)? != sequence_text
            || text(self, wanted)? != text(self, no)?
        {
            return None;
        }
        Some(*stop)
    }
}
