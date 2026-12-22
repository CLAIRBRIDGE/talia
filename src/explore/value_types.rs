use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn enum_index(&self, owner: SymbolId, variant: &str) -> usize {
        let DefinitionKind::Enum(variants) = self.definitions[owner.0].unwrap() else {
            unreachable!()
        };
        variants.iter().position(|value| value == variant).unwrap()
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn value_order(
        &self,
        ty: &ValueType,
        left: &Value<'a>,
        right: &Value<'a>,
    ) -> CmpOrdering {
        self.value_order_memo(ty, left, right, &mut HashMap::default())
    }

    fn value_order_memo(
        &self,
        ty: &ValueType,
        left: &Value<'a>,
        right: &Value<'a>,
        memo: &mut HashMap<(Value<'a>, Value<'a>), CmpOrdering>,
    ) -> CmpOrdering {
        if let Some(order) = memo.get(&(*left, *right)) {
            return *order;
        }
        let order = self.value_order_inner(ty, left, right, memo);
        memo.insert((*left, *right), order);
        order
    }

    fn value_order_inner(
        &self,
        ty: &ValueType,
        left: &Value<'a>,
        right: &Value<'a>,
        memo: &mut HashMap<(Value<'a>, Value<'a>), CmpOrdering>,
    ) -> CmpOrdering {
        match (ty, left, right) {
            (ValueType::Int, Value::Int(left), Value::Int(right)) => left.cmp(right),
            (ValueType::Bool, Value::Bool(left), Value::Bool(right)) => left.cmp(right),
            (
                ValueType::Enum(expected),
                Value::Enum(left_owner, left),
                Value::Enum(right_owner, right),
            ) => {
                debug_assert_eq!(left_owner, expected);
                debug_assert_eq!(right_owner, expected);
                left.cmp(right)
            }
            (
                ValueType::Record(expected),
                Value::Record(left_owner, left),
                Value::Record(right_owner, right),
            ) => {
                debug_assert_eq!(left_owner, expected);
                debug_assert_eq!(right_owner, expected);
                let record = &self.model.records[expected];
                debug_assert!(!record.is_message());
                for (source, (_, field_type)) in record.fields.iter().enumerate() {
                    let stored = self.stored_field(*expected, source);
                    let order =
                        self.value_order_memo(field_type, &left[stored], &right[stored], memo);
                    if order != CmpOrdering::Equal {
                        return order;
                    }
                }
                CmpOrdering::Equal
            }
            (ValueType::Tuple(types), Value::Tuple(left), Value::Tuple(right)) => {
                for ((field_type, left), right) in types.iter().zip(left.iter()).zip(right.iter()) {
                    let order = self.value_order_memo(field_type, left, right, memo);
                    if order != CmpOrdering::Equal {
                        return order;
                    }
                }
                CmpOrdering::Equal
            }
            _ => unreachable!("checker admits only ordered values"),
        }
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn state_index(&self, symbol: SymbolId) -> usize {
        self.state_indices[symbol.0].expect("state symbol")
    }
}

impl<'a> Explorer<'a> {
    pub fn state_values(&self, state: &State<'a>) -> Vec<(String, trace::Value)> {
        self.model
            .states
            .iter()
            .enumerate()
            .map(|(index, symbol)| {
                (
                    self.model.symbol(*symbol).source_name.clone(),
                    trace_value(self, &state.0[index]),
                )
            })
            .collect()
    }
}

impl<'a> Explorer<'a> {
    pub fn state_from_trace_values(
        &self,
        values: &BTreeMap<String, trace::Value>,
    ) -> Option<State<'a>> {
        self.model
            .states
            .iter()
            .map(|symbol| {
                let symbol = self.model.symbol(*symbol);
                let value = values.get(&symbol.source_name)?;
                self.value_from_trace(value, symbol.ty.as_ref()?)
            })
            .collect::<Option<Vec<_>>>()
            .map(State)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn value_from_trace(
        &self,
        value: &trace::Value,
        ty: &ValueType,
    ) -> Option<Value<'a>> {
        match (value, ty) {
            (trace::Value::Int(value), ValueType::Int) => value.parse::<i64>().ok().map(Value::Int),
            (trace::Value::Bool(value), ValueType::Bool) => Some(Value::Bool(*value)),
            (trace::Value::String(value), ValueType::String) => {
                Some(Value::String(self.intern_string(value)))
            }
            (trace::Value::Atom(value), ValueType::Enum(owner)) => {
                let DefinitionKind::Enum(variants) = self.definitions[owner.0]? else {
                    return None;
                };
                variants
                    .iter()
                    .position(|variant| variant == value)
                    .map(|variant| Value::Enum(*owner, variant))
            }
            (trace::Value::Record(_, fields), ValueType::Record(owner)) => {
                let record = &self.model.records[owner];
                if record.is_message() {
                    let trace::Value::Record(constructor, fields) = value else {
                        unreachable!()
                    };
                    let declared = record.constructor_fields(constructor)?;
                    if fields.len() != declared.len() {
                        return None;
                    }
                    return declared
                        .iter()
                        .map(|(name, ty)| {
                            let (_, value) = fields.iter().find(|(field, _)| field == name)?;
                            self.value_from_trace(value, ty)
                        })
                        .collect::<Option<Vec<_>>>()
                        .map(|fields| {
                            Value::Message(
                                *owner,
                                self.intern_string(constructor),
                                self.arena.values(fields),
                            )
                        });
                }
                if fields.len() != record.fields.len() {
                    return None;
                }
                self.record_orders[owner.0]
                    .as_ref()?
                    .iter()
                    .map(|source| {
                        let (name, ty) = &record.fields[*source];
                        let (_, value) = fields.iter().find(|(field, _)| field == name)?;
                        self.value_from_trace(value, ty)
                    })
                    .collect::<Option<Vec<_>>>()
                    .map(|fields| Value::Record(*owner, self.arena.values(fields)))
            }
            (trace::Value::Set(values), ValueType::Set(element)) => values
                .iter()
                .map(|value| self.value_from_trace(value, element))
                .collect::<Option<Vec<_>>>()
                .map(|v| ValueSet::new(self.arena, v))
                .map(Value::Set),
            (trace::Value::List(values), ValueType::List(element)) => values
                .iter()
                .map(|value| self.value_from_trace(value, element))
                .collect::<Option<Vec<_>>>()
                .map(|values| Value::List(self.arena.values(values))),
            (trace::Value::Tuple(values), ValueType::Tuple(elements)) => values
                .iter()
                .zip(elements.iter())
                .map(|(value, element)| self.value_from_trace(value, element))
                .collect::<Option<Vec<_>>>()
                .map(|values| Value::Tuple(self.arena.values(values))),
            (trace::Value::Map(values), ValueType::Map(key, element)) => values
                .iter()
                .map(|(k, v)| {
                    Some((
                        self.value_from_trace(k, key)?,
                        self.value_from_trace(v, element)?,
                    ))
                })
                .collect::<Option<BTreeMap<_, _>>>()
                .map(|values| Value::Map(ValueMap::new(self.arena, values))),
            _ => None,
        }
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn structural(
        &self,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<bool, RuntimeError> {
        self.structural_after(None, state, environment)
    }

    pub(super) fn structural_after(
        &self,
        before: Option<&State<'a>>,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<bool, RuntimeError> {
        let unchanged = |index: usize| {
            before.is_some_and(|before| {
                before.0[index].cache_identity() == state.0[index].cache_identity()
            })
        };
        for (index, symbol) in self.model.states.iter().enumerate() {
            if unchanged(index) {
                continue;
            }
            let ty = self.model.symbol(*symbol).ty.as_ref().unwrap();
            if !self.state_has_type(*symbol, &state.0[index], ty) {
                return Ok(false);
            }
        }
        for (symbol, domain) in &self.model.fixed_domains {
            let index = self.state_index(*symbol);
            if unchanged(index) {
                continue;
            }
            let expected = self.fixed_domain_value(*domain, Some(state), environment)?;
            let Value::Map(actual) = &state.0[index] else {
                return Ok(false);
            };
            if !actual.has_key_set(&expected) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

const TYPE_MEMO_CAPACITY: usize = 4096;

impl<'a> Explorer<'a> {
    pub(super) fn value_has_type(&self, value: &Value<'a>, ty: &ValueType) -> bool {
        if !refinements::compound(value) {
            return self.value_has_type_memo(value, ty, &mut HashMap::default());
        }
        let mut memo = self.type_memos.with(|pool| pool.pop().unwrap_or_default());
        let result = self.value_has_type_memo(value, ty, &mut memo);
        memo.clear();
        if memo.capacity() <= TYPE_MEMO_CAPACITY {
            self.type_memos.with(|pool| pool.push(memo));
        }
        result
    }

    fn value_has_type_memo(
        &self,
        value: &Value<'a>,
        ty: &ValueType,
        memo: &mut HashMap<(usize, Value<'a>), bool>,
    ) -> bool {
        let key = (ty as *const ValueType as usize, *value);
        let compound = refinements::compound(value);
        if compound && let Some(result) = memo.get(&key) {
            return *result;
        }
        #[cfg(test)]
        TYPE_VISITS.with(|visits| visits.set(visits.get() + 1));
        let result = match (value, ty) {
            (_, ValueType::Variable(_)) => true,
            (Value::Int(_), ValueType::Int)
            | (Value::Bool(_), ValueType::Bool)
            | (Value::String(_), ValueType::String) => true,
            (Value::Enum(owner, variant), ValueType::Enum(expected)) => {
                owner == expected
                    && matches!(self.definitions[owner.0], Some(DefinitionKind::Enum(values)) if *variant < values.len())
            }
            (Value::Record(owner, fields), ValueType::Record(expected)) => {
                let record = &self.model.records[owner];
                owner == expected
                    && fields.len() == record.fields.len()
                    && fields
                        .iter()
                        .zip(self.record_orders[owner.0].as_ref().unwrap())
                        .all(|(value, source)| {
                            self.value_has_type_memo(value, &record.fields[*source].1, memo)
                        })
            }
            (Value::Message(owner, constructor, fields), ValueType::Record(expected)) => {
                let record = &self.model.records[owner];
                let Some(declared) = record.constructor_fields(constructor) else {
                    return false;
                };
                owner == expected
                    && record.is_message()
                    && fields.len() == declared.len()
                    && fields
                        .iter()
                        .zip(declared)
                        .all(|(value, (_, ty))| self.value_has_type_memo(value, ty, memo))
            }
            (Value::Set(values), ValueType::Set(element)) => values
                .iter()
                .all(|value| self.value_has_type_memo(value, element, memo)),
            (Value::List(values), ValueType::List(element)) => values
                .iter()
                .all(|value| self.value_has_type_memo(value, element, memo)),
            (Value::Tuple(values), ValueType::Tuple(elements)) => {
                values.len() == elements.len()
                    && values
                        .iter()
                        .zip(elements.iter())
                        .all(|(value, element)| self.value_has_type_memo(value, element, memo))
            }
            (Value::Map(values), ValueType::Map(key, element)) => values.iter().all(|(k, v)| {
                self.value_has_type_memo(k, key, memo) && self.value_has_type_memo(v, element, memo)
            }),
            _ => false,
        };
        if compound {
            memo.insert(key, result);
        }
        result
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static TYPE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl<'a> Explorer<'a> {
    fn state_has_type(&self, symbol: SymbolId, value: &Value<'a>, ty: &ValueType) -> bool {
        if !refinements::compound(value) {
            return self.value_has_type(value, ty);
        }
        let key = (symbol, *value);
        if let Some(result) = self
            .state_validation
            .with(|cache| cache.types.get(&key).copied())
        {
            return result;
        }
        let result = self.value_has_type(value, ty);
        self.state_validation.with(|cache| {
            crate::ledger_scope!(Memo);
            cache.limit(self.cache_bounds.validation);
            cache.types.insert(key, result);
        });
        result
    }

    pub(super) fn certify_type_update(
        &self,
        symbol: SymbolId,
        before: &Value<'a>,
        after: &Value<'a>,
        paths: &[Vec<Value<'a>>],
    ) {
        let certified = self
            .state_validation
            .with(|cache| cache.types.get(&(symbol, *before)) == Some(&true));
        if !certified {
            return;
        }
        for path in paths {
            let mut ty = self.model.symbol(symbol).ty.as_ref().unwrap();
            let mut current = after;
            for key in path {
                let (ValueType::Map(key_ty, value_ty), Value::Map(map)) = (ty, current) else {
                    return;
                };
                if !self.value_has_type(key, key_ty) {
                    return;
                }
                let Some(value) = map.get(key) else {
                    return;
                };
                current = value;
                ty = value_ty;
            }
            if !self.value_has_type(current, ty) {
                return;
            }
        }
        self.state_validation.with(|cache| {
            crate::ledger_scope!(Memo);
            cache.limit(self.cache_bounds.validation);
            cache.types.insert((symbol, *after), true);
        });
    }
}

impl Explorer<'_> {
    pub(super) fn stored_field(&self, owner: SymbolId, source: usize) -> usize {
        #[cfg(test)]
        FIELD_LOOKUPS.with(|count| count.set(count.get() + 1));
        self.record_positions[owner.0].as_ref().unwrap()[source]
    }
}
#[cfg(test)]
thread_local! {
    pub(super) static FIELD_LOOKUPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
