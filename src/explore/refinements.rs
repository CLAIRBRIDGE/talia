use super::core;
use super::*;

#[cfg(test)]
thread_local! {
    pub(super) static RANGE_EVALUATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<'a> Explorer<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_refinement(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        value: &Value<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        source: &Span,
        label: &str,
    ) -> Result<(), RuntimeError> {
        if !self.has_ranges(ty, refinement, &mut BTreeSet::new()) {
            return Ok(());
        }
        self.check_refinement_inner(
            ty,
            refinement,
            value,
            state,
            environment,
            source,
            label,
            &mut HashMap::default(),
            &mut HashSet::default(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_refinement_inner(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        value: &Value<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        source: &Span,
        label: &str,
        bounds: &mut HashMap<(ExprId, ExprId), (i64, i64)>,
        validated: &mut HashSet<(usize, usize, Value<'a>)>,
    ) -> Result<(), RuntimeError> {
        use core::Refinement as R;
        let certificate = (
            ty as *const ValueType as usize,
            refinement as *const core::Refinement as usize,
            *value,
        );
        if compound(value) && validated.contains(&certificate) {
            return Ok(());
        }
        #[cfg(test)]
        REFINEMENT_VISITS.with(|visits| visits.set(visits.get() + 1));
        let outside = || RuntimeError {
            stop: None,
            message: format!("{label} is outside its declared range"),
            source: source.clone(),
        };
        match refinement {
            R::Range { low, high, .. } => {
                let (low, high) = match bounds.entry((*low, *high)) {
                    std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        let cache = &mut eval_cache::CacheLease::new();
                        #[cfg(test)]
                        RANGE_EVALUATIONS.with(|count| count.set(count.get() + 1));
                        let low = self.eval_int_cached(*low, state, environment, cache)?;
                        #[cfg(test)]
                        RANGE_EVALUATIONS.with(|count| count.set(count.get() + 1));
                        let high = self.eval_int_cached(*high, state, environment, cache)?;
                        *entry.insert((low, high))
                    }
                };
                if !matches!(value, Value::Int(value) if low <= *value && *value <= high) {
                    return Err(outside());
                }
            }
            R::Set(element_refinement) => {
                let ValueType::Set(element_ty) = ty else {
                    unreachable!()
                };
                let Value::Set(values) = value else {
                    unreachable!()
                };
                for value in values.iter() {
                    self.check_refinement_inner(
                        element_ty,
                        element_refinement,
                        value,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
            }
            R::List(element_refinement) => {
                let ValueType::List(element_ty) = ty else {
                    unreachable!()
                };
                let Value::List(values) = value else {
                    unreachable!()
                };
                for value in values.iter() {
                    self.check_refinement_inner(
                        element_ty,
                        element_refinement,
                        value,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
            }
            R::Map(key_refinement, value_refinement) => {
                let ValueType::Map(key_ty, value_ty) = ty else {
                    unreachable!()
                };
                let Value::Map(values) = value else {
                    unreachable!()
                };
                for (key, value) in values.iter() {
                    self.check_refinement_inner(
                        key_ty,
                        key_refinement,
                        key,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                    self.check_refinement_inner(
                        value_ty,
                        value_refinement,
                        value,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
            }
            R::Tuple(refinements) => {
                let (ValueType::Tuple(types), Value::Tuple(values)) = (ty, value) else {
                    unreachable!()
                };
                for ((ty, refinement), value) in types.iter().zip(refinements).zip(values.iter()) {
                    self.check_refinement_inner(
                        ty,
                        refinement,
                        value,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
            }
            R::Constructors(constructors) => {
                let ValueType::Record(owner) = ty else {
                    unreachable!()
                };
                self.check_record_fields(
                    *owner,
                    constructors,
                    value,
                    state,
                    environment,
                    source,
                    label,
                    bounds,
                    validated,
                )?;
            }
            R::None => match (ty, value) {
                (ValueType::Set(element_ty), Value::Set(values)) => {
                    for value in values.iter() {
                        self.check_refinement_inner(
                            element_ty,
                            &R::None,
                            value,
                            state,
                            environment,
                            source,
                            label,
                            bounds,
                            validated,
                        )?;
                    }
                }
                (ValueType::List(element_ty), Value::List(values)) => {
                    for value in values.iter() {
                        self.check_refinement_inner(
                            element_ty,
                            &R::None,
                            value,
                            state,
                            environment,
                            source,
                            label,
                            bounds,
                            validated,
                        )?;
                    }
                }
                (ValueType::Map(key_ty, value_ty), Value::Map(values)) => {
                    for (key, value) in values.iter() {
                        self.check_refinement_inner(
                            key_ty,
                            &R::None,
                            key,
                            state,
                            environment,
                            source,
                            label,
                            bounds,
                            validated,
                        )?;
                        self.check_refinement_inner(
                            value_ty,
                            &R::None,
                            value,
                            state,
                            environment,
                            source,
                            label,
                            bounds,
                            validated,
                        )?;
                    }
                }
                (ValueType::Tuple(types), Value::Tuple(values)) => {
                    for (ty, value) in types.iter().zip(values.iter()) {
                        self.check_refinement_inner(
                            ty,
                            &R::None,
                            value,
                            state,
                            environment,
                            source,
                            label,
                            bounds,
                            validated,
                        )?;
                    }
                }
                (ValueType::Record(owner), Value::Message(..) | Value::Record(..)) => {
                    self.check_record_fields(
                        *owner,
                        &self.model.records[owner].constructor_refinements,
                        value,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
                _ => {}
            },
        }
        if compound(value) {
            validated.insert(certificate);
        }
        Ok(())
    }
}

#[path = "refinement_domains.rs"]
mod domains;

#[cfg(test)]
#[path = "refinement_bounds_tests.rs"]
mod tests;

#[derive(Default)]
pub(super) struct StateValidation<'a> {
    pub(super) types: HashMap<(SymbolId, Value<'a>), bool>,
    ranges: HashSet<(SymbolId, Value<'a>, constants::Parameters<'a>)>,
    pub(super) domains: HashMap<(ExprId, constants::Parameters<'a>), ValueSet<'a>>,
}
impl<'a> StateValidation<'a> {
    pub(super) fn parked_bytes(&self) -> usize {
        let range_table = memory::eval_set_bytes(&self.ranges);
        let ranges = self
            .ranges
            .iter()
            .fold(range_table, |bytes, (_, _, parameters)| {
                bytes.saturating_add(parameters.heap_bytes())
            });
        let bytes = memory::eval_map_bytes(&self.types)
            .saturating_add(ranges)
            .saturating_add(memory::eval_map_bytes(&self.domains));
        self.domains.keys().fold(bytes, |bytes, (_, parameters)| {
            bytes.saturating_add(parameters.heap_bytes())
        })
    }

    pub(super) fn remember_domain(
        &mut self,
        entries: usize,
        key: (ExprId, constants::Parameters<'a>),
        value: ValueSet<'a>,
    ) {
        if self.domains.len() >= entries {
            self.domains = HashMap::default();
        }
        self.domains.insert(key, value);
    }

    pub(super) fn limit(&mut self, entries: usize) {
        if self.types.len() + self.ranges.len() >= entries {
            self.types = HashMap::default();
            self.ranges = HashSet::default();
        }
    }
}

pub(super) fn compound(value: &Value<'_>) -> bool {
    matches!(
        value,
        Value::Map(_)
            | Value::Set(_)
            | Value::List(_)
            | Value::Tuple(_)
            | Value::Record(..)
            | Value::Message(..)
    )
}

pub(super) fn shareable_state_type(ty: &ValueType) -> bool {
    !ty.any(|ty| matches!(ty, ValueType::Record(_) | ValueType::Function(..)))
}

impl<'a> Explorer<'a> {
    fn validation_parameters(&self, environment: &Environment<'a>) -> constants::Parameters<'a> {
        constants::Parameters::new(self.model, environment)
    }

    pub(super) fn fixed_domain_value(
        &self,
        domain: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<ValueSet<'a>, RuntimeError> {
        let key = (domain, self.validation_parameters(environment));
        if let Some(value) = self
            .state_validation
            .with(|cache| cache.domains.get(&key).copied())
        {
            return Ok(value);
        }
        let value = self.eval_set(domain, state, environment)?;
        self.state_validation
            .with(|cache| cache.remember_domain(self.cache_bounds.domains, key, value));
        Ok(value)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_state_refinement(
        &self,
        symbol: SymbolId,
        ty: &ValueType,
        refinement: &core::Refinement,
        value: &Value<'a>,
        previous: Option<&Value<'a>>,
        paths: &[Vec<Value<'a>>],
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        source: &Span,
        label: &str,
    ) -> Result<(), RuntimeError> {
        if !self.share_state_ranges[symbol.0] || !compound(value) {
            return self.check_refinement(ty, refinement, value, state, environment, source, label);
        }
        let parameters = self.validation_parameters(environment);
        let mut key = (symbol, *value, parameters);
        let (known, incremental) = self.state_validation.with(|cache| {
            crate::ledger_scope!(Memo);
            let known = cache.ranges.contains(&key);
            let incremental = !known
                && previous.is_some_and(|old| {
                    key.1 = *old;
                    let found = cache.ranges.contains(&key);
                    key.1 = *value;
                    found
                });
            (known, incremental)
        });
        if known {
            return Ok(());
        }
        if incremental {
            for path in paths {
                let (mut ty, mut refinement, mut current) = (ty, refinement, value);
                for key in path {
                    let (ValueType::Map(key_ty, value_ty), Value::Map(map)) = (ty, current) else {
                        unreachable!("checked indexed update")
                    };
                    let (key_refinement, value_refinement) = match refinement {
                        core::Refinement::Map(key, value) => (key.as_ref(), value.as_ref()),
                        core::Refinement::None => {
                            (&core::Refinement::None, &core::Refinement::None)
                        }
                        _ => unreachable!("checked map refinement"),
                    };
                    self.check_refinement(
                        key_ty,
                        key_refinement,
                        key,
                        state,
                        environment,
                        source,
                        label,
                    )?;
                    current = map.get(key).expect("updated key exists");
                    ty = value_ty;
                    refinement = value_refinement;
                }
                self.check_refinement(ty, refinement, current, state, environment, source, label)?;
            }
        } else {
            self.check_refinement(ty, refinement, value, state, environment, source, label)?;
        }
        self.state_validation.with(|cache| {
            crate::ledger_scope!(Memo);
            cache.limit(self.cache_bounds.validation);
            cache.ranges.insert(key);
        });
        Ok(())
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static REFINEMENT_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
