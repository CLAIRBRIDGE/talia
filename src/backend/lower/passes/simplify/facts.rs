use super::*;

pub(super) const LARGEST_FACT: usize = 200;

fn is_literal_bool(kind: &tla::Kind, value: bool) -> bool {
    matches!(kind, tla::Kind::Literal(tla::Literal::Bool(found)) if *found == value)
}

impl Simplify<'_, '_> {
    fn text(&self, id: TlaId, known: &Known, rigid: &mut bool, size: &mut usize) -> Option<String> {
        *size += 1;
        if *size - 1 + self.fewest_visits(id) > LARGEST_FACT {
            return None;
        }
        let kind = self.kind(id);
        if prime_form(kind) || matches!(kind, tla::Kind::Prime(_)) {
            return None;
        }
        match kind {
            tla::Kind::Name(name) => {
                if let Some(value) = self.facts.let_value(known, *name) {
                    return self.text(TlaId(value), known, rigid, size);
                }
                *rigid &= self.facts.is_rigid(known, *name)
                    || self.lowering.module.constants.contains(name);
                return Some(format!("n{}", name.0));
            }
            tla::Kind::Call(function, arguments)
                if matches!(
                    self.kind(*function),
                    tla::Kind::Builtin(tla::Builtin::Assert)
                ) =>
            {
                let inner = self.text(arguments[0], known, rigid, size)?;
                return Some(format!("check[{inner}]"));
            }
            tla::Kind::If { condition, yes, .. } => {
                if let Some(checked) = self.check_condition(*condition) {
                    let inner = self.text(checked, known, rigid, size)?;
                    let value = self.text(*yes, known, rigid, size)?;
                    if self.facts.is_proved(known, &inner) {
                        return Some(value);
                    }
                    return Some(format!("checked[{inner},{value}]"));
                }
            }
            _ => {}
        }
        let mut copy = kind.clone();
        let mut parts = vec![];
        let mut failed = false;
        children(&mut copy, |child| {
            match self.text(*child, known, rigid, size) {
                Some(text) => parts.push(text),
                None => failed = true,
            }
            *child = TlaId(0);
        });
        if failed {
            return None;
        }
        Some(format!("{copy:?}[{}]", parts.join(",")))
    }

    pub(super) fn fact_text(&self, id: TlaId, known: &Known) -> Option<(String, bool)> {
        let mut rigid = true;
        let mut size = 0;
        let text = self.text(id, known, &mut rigid, &mut size)?;
        Some((text, rigid))
    }

    pub(super) fn check_condition(&self, id: TlaId) -> Option<TlaId> {
        match self.kind(id) {
            tla::Kind::Call(function, arguments)
                if matches!(
                    self.kind(*function),
                    tla::Kind::Builtin(tla::Builtin::Assert)
                ) =>
            {
                arguments.first().copied()
            }
            _ => None,
        }
    }

    pub(super) fn tag_test(&self, id: TlaId) -> Option<(TlaId, String)> {
        let tla::Kind::Binary(tla::Binary::Equal | tla::Binary::NotEqual, left, right) =
            self.kind(id)
        else {
            return None;
        };
        let (tla::Kind::Field(record, field), tla::Kind::Literal(tla::Literal::String(text))) =
            (self.kind(*left), self.kind(*right))
        else {
            return None;
        };
        (field == "tag").then(|| (*record, text.clone()))
    }

    pub(super) fn member_text(
        &self,
        key: TlaId,
        map: TlaId,
        known: &Known,
    ) -> Option<(String, String, bool)> {
        let (key, key_rigid) = self.fact_text(key, known)?;
        let (map, map_rigid) = self.fact_text(map, known)?;
        Some((format!("member[{key},{map}]"), map, key_rigid && map_rigid))
    }

    pub(super) fn learn_true(&self, id: TlaId, known: &mut Known) {
        use tla::Kind as K;
        match self.kind(id) {
            K::Binary(tla::Binary::Equal, ..) => {
                if let Some((record, tag)) = self.tag_test(id)
                    && let Some((text, rigid)) = self.fact_text(record, known)
                {
                    self.facts.set_tag(known, text, tag, rigid);
                }
            }
            K::Binary(tla::Binary::In, key, set) => {
                if let K::Unary(tla::Unary::Domain, map) = self.kind(*set)
                    && let Some((member, map, rigid)) = self.member_text(*key, *map, known)
                {
                    self.facts.prove(known, member, rigid);
                    self.facts.set_nonempty(known, map, rigid);
                }
            }
            K::And(values) => {
                for value in values {
                    self.learn_true(*value, known);
                }
            }
            K::Call(function, arguments)
                if matches!(self.kind(*function), K::Builtin(tla::Builtin::Assert)) =>
            {
                self.learn_true(arguments[0], known);
            }
            K::Case(arms) => {
                let single = match arms.as_slice() {
                    [(Some(guard), value)] => Some((*guard, *value)),
                    [(Some(guard), value), (None, other)]
                        if is_literal_bool(self.kind(*other), false) =>
                    {
                        Some((*guard, *value))
                    }
                    _ => None,
                };
                if let Some((guard, value)) = single {
                    self.learn_true(guard, known);
                    self.learn_true(value, known);
                }
            }
            K::If {
                condition, yes, no, ..
            } if is_literal_bool(self.kind(*no), false) => {
                self.learn_true(*condition, known);
                self.learn_true(*yes, known);
            }
            _ => {}
        }
        if let Some((text, rigid)) = self.fact_text(id, known) {
            self.facts.prove(known, text, rigid);
        }
    }

    pub(super) fn learn_evaluated(&self, id: TlaId, known: &mut Known, depth: usize) {
        use tla::Kind as K;
        if depth == 0 {
            return;
        }
        let depth = depth - 1;
        match self.kind(id) {
            K::Name(name) => {
                if let Some(value) = self.facts.let_value(known, *name) {
                    self.learn_evaluated(TlaId(value), known, depth);
                }
            }
            K::Call(function, arguments) => match self.kind(*function) {
                K::Builtin(tla::Builtin::Assert) => {
                    self.learn_evaluated(arguments[0], known, depth);
                    self.learn_true(arguments[0], known);
                }
                K::Builtin(_) => {
                    for argument in arguments {
                        self.learn_evaluated(*argument, known, depth);
                    }
                }
                _ => {}
            },
            K::If { condition, yes, .. } => {
                self.learn_evaluated(*condition, known, depth);
                if self.check_condition(*condition).is_some() {
                    self.learn_evaluated(*yes, known, depth);
                }
            }
            K::Let { bindings, value } => {
                let mut inner = *known;
                for (name, bound) in bindings {
                    self.facts.set_let(&mut inner, *name, bound.0);
                }
                self.learn_evaluated(*value, &mut inner, depth);
                self.facts.keep_lets_of(&mut inner, known);
                *known = inner;
            }
            K::And(values) | K::Or(values) => {
                if let Some(first) = values.first() {
                    self.learn_evaluated(*first, known, depth);
                }
            }
            K::Case(arms) => {
                if let Some((Some(guard), _)) = arms.first() {
                    self.learn_evaluated(*guard, known, depth);
                }
            }
            K::Binary(tla::Binary::Implies, left, _) => {
                self.learn_evaluated(*left, known, depth);
            }
            K::Binary(_, left, right) | K::Index(left, right) => {
                self.learn_evaluated(*left, known, depth);
                self.learn_evaluated(*right, known, depth);
            }
            K::Unary(
                tla::Unary::Not
                | tla::Unary::Neg
                | tla::Unary::Domain
                | tla::Unary::PowerSet
                | tla::Unary::BigUnion,
                value,
            )
            | K::Field(value, _) => self.learn_evaluated(*value, known, depth),
            K::Tuple(values) | K::Set(values) => {
                for value in values {
                    self.learn_evaluated(*value, known, depth);
                }
            }
            K::Record(fields) => {
                for (_, value) in fields {
                    self.learn_evaluated(*value, known, depth);
                }
            }
            K::Quant { domain, .. } | K::Choose { domain, .. } | K::SetFilter { domain, .. } => {
                self.learn_evaluated(*domain, known, depth);
            }
            _ => {}
        }
    }

    fn tag_of_set(&self, set: TlaId, known: &Known, depth: usize) -> Option<String> {
        use tla::Kind as K;
        if depth == 0 {
            return None;
        }
        let depth = depth - 1;
        let record_tag =
            |value: TlaId| match self.kind(value) {
                K::Record(fields) => fields.iter().find_map(|(name, value)| {
                    match (name.as_str(), self.kind(*value)) {
                        ("tag", K::Literal(tla::Literal::String(tag))) => Some(tag.clone()),
                        _ => None,
                    }
                }),
                _ => None,
            };
        match self.kind(set) {
            K::Name(name) => {
                if let Some(value) = self.facts.let_value(known, *name) {
                    return self.tag_of_set(TlaId(value), known, depth);
                }
                match self.definitions.get(name) {
                    Some((0, value)) => self.tag_of_set(*value, &Known::default(), depth),
                    _ => None,
                }
            }
            K::Call(function, _) => match self.kind(*function) {
                K::Name(name) => self
                    .definitions
                    .get(name)
                    .and_then(|(_, value)| self.tag_of_set(*value, &Known::default(), depth)),
                _ => None,
            },
            K::SetFilter {
                binder,
                domain,
                predicate,
            } => {
                let mut inner = Known::default();
                self.learn_true(*predicate, &mut inner);
                let text = format!("n{}", binder.0);
                match self.facts.tag(&inner, &text) {
                    Some(tag) => Some(tag),
                    None => self.tag_of_set(*domain, known, depth),
                }
            }
            K::Binary(tla::Binary::Difference, left, _) => self.tag_of_set(*left, known, depth),
            K::Binary(tla::Binary::Intersect, left, right) => self
                .tag_of_set(*left, known, depth)
                .or_else(|| self.tag_of_set(*right, known, depth)),
            K::Binary(tla::Binary::Union, left, right) => {
                let left = self.tag_of_set(*left, known, depth)?;
                let right = self.tag_of_set(*right, known, depth)?;
                (left == right).then_some(left)
            }
            K::SetMap { value, .. } | K::SetMapCartesian { value, .. } => record_tag(*value),
            K::Set(values) => {
                let mut tags = values.iter().map(|value| record_tag(*value));
                let first = tags.next()??;
                tags.all(|tag| tag.as_deref() == Some(first.as_str()))
                    .then_some(first)
            }
            K::If { yes, no, .. } => {
                let tag = self.tag_of_set(*yes, known, depth)?;
                let failure = self
                    .check_condition(*no)
                    .is_some_and(|condition| is_literal_bool(self.kind(condition), false));
                (failure || self.tag_of_set(*no, known, depth).as_deref() == Some(tag.as_str()))
                    .then_some(tag)
            }
            K::Let { bindings, value } => {
                let mut inner = *known;
                for (name, bound) in bindings {
                    self.facts.set_let(&mut inner, *name, bound.0);
                }
                self.tag_of_set(*value, &inner, depth)
            }
            _ => None,
        }
    }

    pub(super) fn enter_binder(&self, binder: SymbolId, domain: TlaId, known: &mut Known) {
        self.facts.set_rigid(known, binder);
        self.facts.remove_tag(known, &format!("n{}", binder.0));
        if let Some(tag) = self.tag_of_set(domain, known, 32) {
            self.facts
                .set_tag(known, format!("n{}", binder.0), tag, true);
        }
    }

    pub(super) fn proved(&self, id: TlaId, known: &Known) -> bool {
        !self.internal_check(id)
            && self
                .fact_text(id, known)
                .is_some_and(|(text, _)| self.facts.is_proved(known, &text))
    }
}
