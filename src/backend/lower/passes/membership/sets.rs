use super::*;

impl Lowering<'_> {
    pub(super) fn complete(&self, set: TestSet, ty: &ValueType) -> Option<TestSet> {
        match set {
            TestSet::Whole(_)
            | TestSet::Singleton(_)
            | TestSet::Subset(_)
            | TestSet::Any(_)
            | TestSet::Without(..) => Some(set),
            TestSet::Fields(tested) => {
                let ValueType::Record(owner) = ty else {
                    return None;
                };
                let record = self.source.records.get(owner)?;
                if record.is_message() {
                    return None;
                }
                let fields = self.complete_fields(tested, &record.fields)?;
                Some(TestSet::Fields(fields))
            }
            TestSet::Variants(variants) => {
                let ValueType::Record(owner) = ty else {
                    return None;
                };
                let record = self.source.records.get(owner)?;
                if !record.is_message() || !self.union_cannot_fail(*owner) {
                    return None;
                }
                let mut complete = Vec::with_capacity(variants.len());
                for (constructor, tested) in variants {
                    let declared = record.constructors.get(&constructor)?;
                    complete.push((constructor, self.complete_fields(tested, declared)?));
                }
                Some(TestSet::Variants(complete))
            }
            TestSet::Function { domain, range } => {
                let ValueType::Map(_, value) = ty else {
                    return None;
                };
                Some(TestSet::Function {
                    domain,
                    range: Box::new(self.complete(*range, value)?),
                })
            }
        }
    }

    pub(super) fn complete_fields(
        &self,
        mut tested: BTreeMap<String, TestSet>,
        declared: &[(String, ValueType)],
    ) -> Option<BTreeMap<String, TestSet>> {
        if tested
            .keys()
            .any(|name| !declared.iter().any(|(field, _)| field == name))
        {
            return None;
        }
        let missing = declared.len() - tested.len();
        if missing > tested.len() {
            return None;
        }
        let mut fields = BTreeMap::new();
        for (name, ty) in declared {
            let set = match tested.remove(name) {
                Some(set) => self.complete(set, ty)?,
                None if self.has_type_set(ty) => TestSet::Any(ty.clone()),
                None => return None,
            };
            fields.insert(name.clone(), set);
        }
        Some(fields)
    }

    pub(super) fn has_type_set(&self, ty: &ValueType) -> bool {
        match ty {
            ValueType::Int | ValueType::Bool | ValueType::String => true,
            ValueType::Enum(owner) => self.enum_variants(*owner).is_some(),
            _ => false,
        }
    }

    pub(super) fn enum_variants(&self, owner: SymbolId) -> Option<&[String]> {
        self.source.definitions.iter().find_map(|definition| {
            match (&definition.kind, definition.symbol == owner) {
                (source::DefinitionKind::Enum(variants), true) => Some(variants.as_slice()),
                _ => None,
            }
        })
    }

    pub(super) fn union_cannot_fail(&self, owner: SymbolId) -> bool {
        let by_type = self.tla_passes.unions_by_type;
        comparable_record(
            self.source,
            owner,
            &|name| !by_type && name > "tag",
            &mut BTreeSet::new(),
        )
    }

    pub(super) fn set_node(&mut self, set: &TestSet) -> TlaId {
        match set {
            TestSet::Whole(id) => self.expression(*id),
            TestSet::Singleton(id) => {
                let value = self.expression(*id);
                self.singleton(value)
            }
            TestSet::Subset(id) => {
                let set = self.expression(*id);
                self.power_set(set)
            }
            TestSet::Fields(fields) => self.record_set(None, fields),
            TestSet::Variants(variants) => {
                let mut sets = variants
                    .iter()
                    .map(|(constructor, fields)| self.record_set(Some(constructor), fields))
                    .collect::<Vec<_>>();
                let first = if sets.is_empty() {
                    self.node(tla::Kind::Set(vec![]))
                } else {
                    sets.remove(0)
                };
                sets.into_iter().fold(first, |left, right| {
                    self.node(tla::Kind::Binary(tla::Binary::Union, left, right))
                })
            }
            TestSet::Function { domain, range } => {
                let domain = self.expression(*domain);
                let range = self.set_node(range);
                self.node(tla::Kind::FunctionSet { domain, range })
            }
            TestSet::Any(ty) => self.type_set(ty),
            TestSet::Without(ty, value) => {
                let all = self.type_set(ty);
                let value = self.expression(*value);
                let removed = self.singleton(value);
                self.node(tla::Kind::Binary(tla::Binary::Difference, all, removed))
            }
        }
    }

    pub(super) fn record_set(
        &mut self,
        tag: Option<&str>,
        fields: &BTreeMap<String, TestSet>,
    ) -> TlaId {
        let mut sets = vec![];
        if let Some(tag) = tag {
            let label = self.node(tla::Kind::Literal(tla::Literal::String(tag.into())));
            sets.push(("tag".to_string(), self.node(tla::Kind::Set(vec![label]))));
        }
        for (name, set) in fields {
            sets.push((name.clone(), self.set_node(set)));
        }
        self.node(tla::Kind::RecordSet(sets))
    }

    pub(super) fn type_set(&mut self, ty: &ValueType) -> TlaId {
        match ty {
            ValueType::Int => self.node(tla::Kind::Builtin(tla::Builtin::Int)),
            ValueType::Bool => self.node(tla::Kind::Builtin(tla::Builtin::Boolean)),
            ValueType::String => self.node(tla::Kind::Builtin(tla::Builtin::String)),
            ValueType::Enum(owner) => {
                let variants = self.enum_variants(*owner).unwrap_or_default().to_vec();
                let values = variants
                    .into_iter()
                    .map(|variant| {
                        let variant = self.text(variant);
                        generated::Context::enum_value(self, *owner, variant)
                    })
                    .collect();
                self.node(tla::Kind::Set(values))
            }
            _ => unreachable!("has_type_set"),
        }
    }

    pub(super) fn test_node(
        &mut self,
        subject: TlaId,
        ty: &ValueType,
        set: TestSet,
    ) -> Option<TlaId> {
        if let Some(complete) = self.complete(set.clone(), ty) {
            let range = self.set_node(&complete);
            return Some(self.contains(subject, range));
        }
        let TestSet::Fields(fields) = set else {
            return None;
        };
        let ValueType::Record(owner) = ty else {
            return None;
        };
        let declared = self.source.records.get(owner)?.fields.clone();
        let mut tests = vec![];
        for (name, set) in fields {
            let (_, field_type) = declared.iter().find(|(field, _)| *field == name)?;
            let field = self.node(tla::Kind::Field(subject, name));
            tests.push(self.test_node(field, field_type, set)?);
        }
        Some(self.node(tla::Kind::And(tests)))
    }

    pub(super) fn worth_a_set(&self, set: &TestSet, ty: &ValueType) -> bool {
        match self.complete(set.clone(), ty) {
            Some(
                TestSet::Whole(_)
                | TestSet::Singleton(_)
                | TestSet::Subset(_)
                | TestSet::Any(_)
                | TestSet::Without(..),
            ) => false,
            Some(_) => true,
            None => match (set, ty) {
                (TestSet::Fields(fields), ValueType::Record(owner)) => {
                    self.source.records.get(owner).is_some_and(|record| {
                        fields.iter().any(|(name, set)| {
                            record
                                .fields
                                .iter()
                                .find(|(field, _)| field == name)
                                .is_some_and(|(_, ty)| self.worth_a_set(set, ty))
                        })
                    })
                }
                _ => false,
            },
        }
    }

    pub(super) fn emittable(&self, set: &TestSet, ty: &ValueType) -> bool {
        if self.complete(set.clone(), ty).is_some() {
            return true;
        }
        let (TestSet::Fields(fields), ValueType::Record(owner)) = (set, ty) else {
            return false;
        };
        self.source.records.get(owner).is_some_and(|record| {
            fields.iter().all(|(name, set)| {
                record
                    .fields
                    .iter()
                    .find(|(field, _)| field == name)
                    .is_some_and(|(_, ty)| self.emittable(set, ty))
            })
        })
    }
}

fn comparable_record(
    source: &source::Model,
    owner: SymbolId,
    after_tag: &dyn Fn(&str) -> bool,
    seen: &mut BTreeSet<SymbolId>,
) -> bool {
    if !seen.insert(owner) {
        return true;
    }
    let Some(record) = source.records.get(&owner) else {
        return false;
    };
    let mut types = BTreeMap::<&str, &ValueType>::new();
    for fields in record.constructors.values() {
        for (name, ty) in fields {
            if after_tag(name) {
                continue;
            }
            if types.insert(name, ty).is_some_and(|other| other != ty) {
                return false;
            }
            if !comparable(source, ty, after_tag, seen) {
                return false;
            }
        }
    }
    true
}

fn comparable(
    source: &source::Model,
    ty: &ValueType,
    after_tag: &dyn Fn(&str) -> bool,
    seen: &mut BTreeSet<SymbolId>,
) -> bool {
    let mut each = |ty: &ValueType| comparable(source, ty, after_tag, seen);
    match ty {
        ValueType::Int | ValueType::Bool | ValueType::String | ValueType::Enum(_) => true,
        ValueType::Set(value) | ValueType::List(value) => each(value),
        ValueType::Map(key, value) => each(key) && each(value),
        ValueType::Tuple(values) => values.iter().all(each),
        ValueType::Record(owner) => comparable_record(source, *owner, after_tag, seen),
        ValueType::Function(..) | ValueType::Variable(_) => false,
    }
}

pub(crate) fn order_dependent_fields(source: &source::Model) -> BTreeSet<String> {
    fn after_tag_names(
        source: &source::Model,
        owner: SymbolId,
        names: &mut BTreeSet<String>,
        seen: &mut BTreeSet<SymbolId>,
    ) {
        if !seen.insert(owner) {
            return;
        }
        let Some(record) = source.records.get(&owner) else {
            return;
        };
        for (name, ty) in record.constructors.values().flatten() {
            if name.as_str() > "tag" {
                names.insert(name.clone());
            }
            let mut pending = vec![ty];
            while let Some(ty) = pending.pop() {
                match ty {
                    ValueType::Record(inner) => after_tag_names(source, *inner, names, seen),
                    ValueType::Set(value) | ValueType::List(value) => pending.push(value.as_ref()),
                    ValueType::Map(key, value) => pending.extend([key.as_ref(), value.as_ref()]),
                    ValueType::Tuple(values) => pending.extend(values.iter()),
                    _ => {}
                }
            }
        }
    }
    let mut names = BTreeSet::new();
    for (owner, record) in &source.records {
        if record.is_message()
            && comparable_record(source, *owner, &|name| name > "tag", &mut BTreeSet::new())
            && !comparable_record(source, *owner, &|_| false, &mut BTreeSet::new())
        {
            after_tag_names(source, *owner, &mut names, &mut BTreeSet::new());
        }
    }
    names
}
