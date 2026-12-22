use super::*;

mod intern_order;
pub(crate) use intern_order::{PickRanks, pick_ranks};

#[derive(Default)]
pub(super) struct Keys<'a> {
    values: HashMap<Value<'a>, Arc<Key<'a>>>,
}
impl Keys<'_> {
    pub(super) fn parked_bytes(&self) -> usize {
        debug_assert!(self.values.is_empty());
        visited::hash_capacity_charge::<(Value<'_>, Arc<Key<'_>>)>(self.values.capacity())
    }

    pub(super) fn clear(&mut self) {
        self.values.clear();
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Name {
    Interned(usize),
    Other(String),
}
impl Name {
    pub(crate) fn new(name: &str, ranks: &HashMap<String, usize>) -> Self {
        ranks
            .get(name)
            .map_or_else(|| Self::Other(name.into()), |rank| Self::Interned(*rank))
    }
}

pub(super) struct Key<'a> {
    value: Value<'a>,
    body: Body<'a>,
}
enum Body<'a> {
    Scalar,
    Name(Name),
    Sequence(Vec<Arc<Key<'a>>>),
    Map(Vec<(Arc<Key<'a>>, Arc<Key<'a>>)>),
    Fields(Vec<(Name, Arc<Key<'a>>)>),
}
impl PartialEq for Key<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for Key<'_> {}
impl PartialOrd for Key<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}
impl Ord for Key<'_> {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        if std::ptr::eq(self, other) {
            return CmpOrdering::Equal;
        }
        match (&self.value, &other.value, &self.body, &other.body) {
            (Value::String(_), Value::String(_), Body::Name(a), Body::Name(b)) => a.cmp(b),
            (Value::Enum(a, _), Value::Enum(b, _), Body::Name(x), Body::Name(y)) if a == b => {
                x.cmp(y)
            }
            (Value::Tuple(_), Value::Tuple(_), Body::Sequence(a), Body::Sequence(b))
            | (Value::List(_), Value::List(_), Body::Sequence(a), Body::Sequence(b))
            | (Value::Set(_), Value::Set(_), Body::Sequence(a), Body::Sequence(b)) => {
                a.len().cmp(&b.len()).then_with(|| a.cmp(b))
            }
            (Value::Map(_), Value::Map(_), Body::Map(a), Body::Map(b)) => {
                a.len().cmp(&b.len()).then_with(|| a.cmp(b))
            }
            (
                Value::Record(..) | Value::Message(..),
                Value::Record(..) | Value::Message(..),
                Body::Fields(a),
                Body::Fields(b),
            ) => a.len().cmp(&b.len()).then_with(|| a.cmp(b)),
            _ => self.value.cmp(&other.value),
        }
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn order_key(&self, value: Value<'a>, memo: &mut Keys<'a>) -> Arc<Key<'a>> {
        if let Some(key) = memo.values.get(&value) {
            return key.clone();
        }
        #[cfg(test)]
        KEY_PREPARATIONS.with(|count| count.set(count.get() + 1));
        let body = match value {
            Value::String(text) => Body::Name(Name::new(&text, &self.ranks.strings)),
            Value::Enum(owner, variant) => {
                let Some(DefinitionKind::Enum(variants)) = self.definitions[owner.0] else {
                    unreachable!()
                };
                Body::Name(Name::new(
                    &format!(
                        "{}.{}",
                        self.model.symbol(owner).source_name,
                        variants[variant]
                    ),
                    &self.ranks.enums,
                ))
            }
            Value::Tuple(values) | Value::List(values) => {
                Body::Sequence(values.iter().map(|v| self.order_key(*v, memo)).collect())
            }
            Value::Set(values) => {
                let mut keys: Vec<_> = values.iter().map(|v| self.order_key(*v, memo)).collect();
                keys.sort();
                Body::Sequence(keys)
            }
            Value::Map(values) => {
                let mut keys: Vec<_> = values
                    .iter()
                    .map(|(k, v)| (self.order_key(*k, memo), self.order_key(*v, memo)))
                    .collect();
                keys.sort_by(|a, b| a.0.cmp(&b.0));
                Body::Map(keys)
            }
            Value::Record(owner, fields) | Value::Message(owner, _, fields) => {
                let constructor = match value {
                    Value::Message(_, constructor, _) => constructor.to_string(),
                    _ => self.model.records[&owner].constructor.clone(),
                };
                let key = (owner, constructor.clone());
                let positions = &self.constructor_positions[&key];
                Body::Fields(
                    self.record_name_orders[&key]
                        .iter()
                        .map(|name| {
                            let field = if name == "tag" && matches!(value, Value::Message(..)) {
                                Value::String(self.intern_string(&constructor))
                            } else {
                                fields[positions[name]]
                            };
                            (
                                Name::new(name, &self.ranks.fields),
                                self.order_key(field, memo),
                            )
                        })
                        .collect(),
                )
            }
            _ => Body::Scalar,
        };
        let key = Arc::new(Key { value, body });
        memo.values.insert(value, key.clone());
        key
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static KEY_PREPARATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl<'a> Explorer<'a> {
    fn name_order(&self, left: &str, right: &str) -> CmpOrdering {
        Self::ranked_order(&self.ranks.strings, left, right)
    }

    fn ranked_order(ranks: &HashMap<String, usize>, left: &str, right: &str) -> CmpOrdering {
        match (ranks.get(left), ranks.get(right)) {
            (Some(left), Some(right)) => left.cmp(right),
            (Some(_), None) => CmpOrdering::Less,
            (None, Some(_)) => CmpOrdering::Greater,
            (None, None) => left.cmp(right),
        }
    }

    fn field_order(&self, left: &str, right: &str) -> CmpOrdering {
        Self::ranked_order(&self.ranks.fields, left, right)
    }

    fn enum_label(&self, owner: SymbolId, variant: usize) -> String {
        let Some(DefinitionKind::Enum(variants)) = self.definitions[owner.0] else {
            unreachable!("enum value of a non-enum type")
        };
        format!(
            "{}.{}",
            self.model.symbol(owner).source_name,
            variants[variant]
        )
    }

    fn sorted_elements<'v>(
        &self,
        values: impl Iterator<Item = &'v Value<'a>>,
    ) -> Vec<&'v Value<'a>> {
        let mut values: Vec<_> = values.collect();
        values.sort_by(|left, right| self.tlc_order(left, right));
        values
    }

    fn sorted_entries<'v>(&self, map: &'v ValueMap<'a>) -> Vec<(&'v Value<'a>, &'v Value<'a>)> {
        let mut entries: Vec<_> = map.iter().collect();
        entries.sort_by(|left, right| self.tlc_order(left.0, right.0));
        entries
    }

    fn sequence_order<'v>(&self, left: &[&'v Value<'a>], right: &[&'v Value<'a>]) -> CmpOrdering {
        left.len().cmp(&right.len()).then_with(|| {
            left.iter()
                .zip(right)
                .map(|(left, right)| self.tlc_order(left, right))
                .find(|order| order.is_ne())
                .unwrap_or(CmpOrdering::Equal)
        })
    }

    fn fields_order(
        &self,
        left: &mut [(String, Value<'a>)],
        right: &mut [(String, Value<'a>)],
    ) -> CmpOrdering {
        left.sort_by(|a, b| self.field_order(&a.0, &b.0));
        right.sort_by(|a, b| self.field_order(&a.0, &b.0));
        left.len().cmp(&right.len()).then_with(|| {
            left.iter()
                .zip(right.iter())
                .map(|(left, right)| {
                    self.field_order(&left.0, &right.0)
                        .then_with(|| self.tlc_order(&left.1, &right.1))
                })
                .find(|order| order.is_ne())
                .unwrap_or(CmpOrdering::Equal)
        })
    }

    fn record_fields(&self, value: &Value<'a>) -> Option<Vec<(String, Value<'a>)>> {
        match value {
            Value::Record(owner, values) => {
                let record = &self.model.records[owner];
                let order = self.record_orders[owner.0].as_ref()?;
                Some(
                    order
                        .iter()
                        .zip(values.iter())
                        .map(|(source, value)| (record.fields[*source].0.clone(), *value))
                        .collect(),
                )
            }
            Value::Message(owner, constructor, values) => {
                let declared = self.model.records[owner].constructor_fields(constructor)?;
                let mut fields: Vec<_> = declared
                    .iter()
                    .zip(values.iter())
                    .map(|((name, _), value)| (name.clone(), *value))
                    .collect();
                fields.push(("tag".into(), Value::String(self.intern_string(constructor))));
                Some(fields)
            }
            _ => None,
        }
    }

    pub(super) fn tlc_order(&self, left: &Value<'a>, right: &Value<'a>) -> CmpOrdering {
        match (left, right) {
            (Value::String(left), Value::String(right)) => self.name_order(left, right),
            (Value::Enum(owner, left), Value::Enum(other, right)) if owner == other => {
                Self::ranked_order(
                    &self.ranks.enums,
                    &self.enum_label(*owner, *left),
                    &self.enum_label(*owner, *right),
                )
            }
            (Value::Tuple(left), Value::Tuple(right)) | (Value::List(left), Value::List(right)) => {
                let left: Vec<_> = left.iter().collect();
                let right: Vec<_> = right.iter().collect();
                self.sequence_order(&left, &right)
            }
            (Value::Set(left), Value::Set(right)) => {
                let left = self.sorted_elements(left.iter());
                let right = self.sorted_elements(right.iter());
                self.sequence_order(&left, &right)
            }
            (Value::Map(left), Value::Map(right)) => {
                let (left, right) = (self.sorted_entries(left), self.sorted_entries(right));
                left.len().cmp(&right.len()).then_with(|| {
                    left.iter()
                        .zip(&right)
                        .map(|(left, right)| {
                            self.tlc_order(left.0, right.0)
                                .then_with(|| self.tlc_order(left.1, right.1))
                        })
                        .find(|order| order.is_ne())
                        .unwrap_or(CmpOrdering::Equal)
                })
            }
            (Value::Record(..) | Value::Message(..), Value::Record(..) | Value::Message(..)) => {
                match (self.record_fields(left), self.record_fields(right)) {
                    (Some(mut left), Some(mut right)) => self.fields_order(&mut left, &mut right),
                    _ => left.cmp(right),
                }
            }
            _ => left.cmp(right),
        }
    }
}
