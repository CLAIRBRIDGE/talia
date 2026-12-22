use super::*;

impl Checker<'_> {
    pub(super) fn is_none_constructor(&self, expression: &Expr) -> bool {
        matches!(&expression.unparenthesized().kind, ExprKind::Name(name) if self.model.names.display(name) == "None")
    }

    pub(super) fn narrowing_facts(&self, condition: &Expr, truth: bool, env: &Env) -> FactSet {
        self.narrowing_facts_cached(condition, truth, env, &mut HashMap::new())
    }

    pub(super) fn narrowing_facts_cached(
        &self,
        condition: &Expr,
        truth: bool,
        env: &Env,
        cache: &mut HashMap<(usize, bool), FactSet>,
    ) -> FactSet {
        crate::stack::maybe_grow(|| self.narrowing_facts_cached_inner(condition, truth, env, cache))
    }

    pub(super) fn narrowing_facts_cached_inner(
        &self,
        condition: &Expr,
        truth: bool,
        env: &Env,
        cache: &mut HashMap<(usize, bool), FactSet>,
    ) -> FactSet {
        let condition = condition.unparenthesized();
        let key = (std::ptr::from_ref(condition).addr(), truth);
        if let Some(facts) = cache.get(&key) {
            return facts.clone();
        }
        if let ExprKind::Binary(operator, left, right) = &condition.kind {
            if (truth && operator == "&&") || (!truth && operator == "||") {
                let mut facts = self.narrowing_facts_cached(left, truth, env, cache);
                facts.extend(self.narrowing_facts_cached(right, truth, env, cache));
                cache.insert(key, facts.clone());
                return facts;
            }
            let candidate = if self.is_none_constructor(left) {
                stable_option_read(right)
            } else if self.is_none_constructor(right) {
                stable_option_read(left)
            } else {
                None
            };
            if let Some(candidate) = candidate
                && ((operator == "!=" && truth) || (operator == "==" && !truth))
            {
                let facts = FactSet::singleton(candidate);
                cache.insert(key, facts.clone());
                return facts;
            }
        }
        if truth
            && let ExprKind::Call(callee, arguments) = &condition.kind
            && let [argument] = arguments.as_slice()
            && let Some(name) = call_name(callee)
            && (name == "option.has_value"
                || self.model.names.qualified(&name) == "option.has_value"
                || (name == "has_value"
                    && !env.contains_key("has_value")
                    && !self.indices.get("has_value").is_some_and(|index| {
                        matches!(self.declarations[*index].kind, DeclKind::Fn(_))
                    })))
            && let Some(candidate) = stable_option_read(argument)
        {
            let facts = FactSet::singleton(candidate);
            cache.insert(key, facts.clone());
            return facts;
        }
        cache.insert(key, FactSet::default());
        FactSet::default()
    }

    pub(super) fn with_narrowing<T>(
        &mut self,
        facts: FactSet,
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let saved = self.narrowed_options.clone();
        self.narrowed_options.extend(facts);
        let result = operation(self);
        self.narrowed_options = saved;
        result
    }

    pub(super) fn option_payload_type(&mut self, ty: Ty) -> Option<Ty> {
        let (owner, record) = match self.model.types.get(ty).clone() {
            Type::Parameterized(owner, arguments) => {
                let record = self.record_for_arguments(&owner, &arguments);
                (owner, record)
            }
            Type::Record(owner) => (owner.clone(), self.record_schema(&owner)),
            _ => return None,
        };
        let (_, fields) = record
            .constructors
            .iter()
            .find(|(constructor, _)| self.model.names.display(constructor) == "Some")?;
        let [(field, payload)] = fields.as_slice() else {
            return None;
        };
        if field != "value"
            || !record
                .constructors
                .keys()
                .any(|constructor| self.model.names.display(constructor) == "None")
        {
            return None;
        }
        if let Some(record) = self.model.records.get_mut(&owner)
            && !record.fields.iter().any(|(field, _)| field == "value")
        {
            record.fields.push(("value".into(), *payload));
            self.record_schemas.remove(&owner);
        }
        Some(*payload)
    }
}
