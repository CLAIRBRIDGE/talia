use super::*;

impl Lowering<'_> {
    pub(in crate::backend::lower) fn range_predicate(
        &mut self,
        ty: &ValueType,
        refinement: &source::Refinement,
        value: TlaId,
    ) -> TlaId {
        use source::Refinement as R;
        match refinement {
            R::Range { low, high, .. } => {
                let path = std::mem::take(&mut self.record_path);
                let low = self.expression(*low);
                let high = self.expression(*high);
                self.record_path = path;
                let above = self.less_equal(low, value);
                let below = self.less_equal(value, high);
                self.node(tla::Kind::And(vec![above, below]))
            }
            R::Set(element) => {
                let ValueType::Set(element_ty) = ty else {
                    unreachable!("set refinement on non-set type")
                };
                self.collection_range_predicate(element_ty, element, value, false)
            }
            R::List(element) => {
                let ValueType::List(element_ty) = ty else {
                    unreachable!("list refinement on non-list type")
                };
                self.collection_range_predicate(element_ty, element, value, true)
            }
            R::Map(key, element) => {
                let ValueType::Map(key_ty, element_ty) = ty else {
                    unreachable!("map refinement on non-map type")
                };
                self.map_range_predicate(key_ty, key, element_ty, element, value)
            }
            R::Tuple(refinements) => {
                let ValueType::Tuple(types) = ty else {
                    unreachable!("tuple refinement on non-tuple type")
                };
                let clauses = types
                    .iter()
                    .zip(refinements)
                    .enumerate()
                    .map(|(position, (ty, refinement))| {
                        let index = self.node(tla::Kind::Literal(tla::Literal::Int(
                            (position + 1).to_string(),
                        )));
                        let item = self.node(tla::Kind::Index(value, index));
                        self.range_predicate(ty, refinement, item)
                    })
                    .collect();
                self.node(tla::Kind::And(clauses))
            }
            R::Constructors(constructors) => {
                let ValueType::Record(owner) = ty else {
                    unreachable!("constructor refinement on non-record type")
                };
                self.record_range_predicate(*owner, Some(constructors), value)
            }
            R::None => match ty {
                ValueType::Set(element) => {
                    self.collection_range_predicate(element, &R::None, value, false)
                }
                ValueType::List(element) => {
                    self.collection_range_predicate(element, &R::None, value, true)
                }
                ValueType::Map(key, element) => {
                    self.map_range_predicate(key, &R::None, element, &R::None, value)
                }
                ValueType::Record(owner) => self.record_range_predicate(*owner, None, value),
                ValueType::Tuple(types) => {
                    let clauses = types
                        .iter()
                        .enumerate()
                        .map(|(position, ty)| {
                            let index = self.node(tla::Kind::Literal(tla::Literal::Int(
                                (position + 1).to_string(),
                            )));
                            let item = self.node(tla::Kind::Index(value, index));
                            self.range_predicate(ty, &R::None, item)
                        })
                        .collect();
                    self.node(tla::Kind::And(clauses))
                }
                _ => self.truth(),
            },
        }
    }

    pub(in crate::backend::lower) fn collection_range_predicate(
        &mut self,
        element_ty: &ValueType,
        refinement: &source::Refinement,
        value: TlaId,
        list: bool,
    ) -> TlaId {
        if !self.has_ranges(
            element_ty,
            refinement,
            &mut std::collections::BTreeSet::new(),
        ) {
            return self.truth();
        }
        let binder = self.fresh(if list {
            ValueType::Int
        } else {
            element_ty.clone()
        });
        let domain = if list {
            if self.apalache {
                self.domain(value)
            } else {
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let length = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                let length = self.node(tla::Kind::Call(length, vec![value]));
                self.node(tla::Kind::Binary(tla::Binary::Range, one, length))
            }
        } else {
            value
        };
        let item = self.name(binder);
        let item = if list {
            self.node(tla::Kind::Index(value, item))
        } else {
            item
        };
        let predicate = self.range_predicate(element_ty, refinement, item);
        self.all(binder, domain, predicate)
    }

    pub(in crate::backend::lower) fn map_range_predicate(
        &mut self,
        key_ty: &ValueType,
        key_refinement: &source::Refinement,
        value_ty: &ValueType,
        value_refinement: &source::Refinement,
        map: TlaId,
    ) -> TlaId {
        let keys_have_ranges = self.has_ranges(
            key_ty,
            key_refinement,
            &mut std::collections::BTreeSet::new(),
        );
        let values_have_ranges = self.has_ranges(
            value_ty,
            value_refinement,
            &mut std::collections::BTreeSet::new(),
        );
        if !keys_have_ranges && !values_have_ranges {
            return self.truth();
        }
        let binder = self.fresh(key_ty.clone());
        let domain = self.domain(map);
        let key = self.name(binder);
        let mut predicates = Vec::new();
        if keys_have_ranges {
            predicates.push(self.range_predicate(key_ty, key_refinement, key));
        }
        if values_have_ranges {
            let entry = self.node(tla::Kind::Index(map, key));
            predicates.push(self.range_predicate(value_ty, value_refinement, entry));
        }
        let predicate = self.node(tla::Kind::And(predicates));
        self.all(binder, domain, predicate)
    }

    pub(in crate::backend::lower) fn record_range_predicate(
        &mut self,
        owner: SymbolId,
        constructors: Option<&std::collections::BTreeMap<String, Vec<source::Refinement>>>,
        value: TlaId,
    ) -> TlaId {
        if self.record_path.contains(&owner) {
            return self.truth();
        }
        self.record_path.push(owner);
        let predicate = self.record_fields_predicate(owner, constructors, value);
        self.record_path.pop();
        predicate
    }

    fn record_fields_predicate(
        &mut self,
        owner: SymbolId,
        constructors: Option<&std::collections::BTreeMap<String, Vec<source::Refinement>>>,
        value: TlaId,
    ) -> TlaId {
        let record = self.source.records[&owner].clone();
        let constructors = constructors.unwrap_or(&record.constructor_refinements);
        if record.is_message() {
            let mut cases = Vec::new();
            for (constructor, fields) in &record.constructors {
                let refinements = &constructors[constructor];
                let (condition, payload) = if self.apalache {
                    self.apalache_variant_payload(value, constructor)
                } else {
                    let tag = self.node(tla::Kind::Literal(tla::Literal::String(
                        constructor.clone(),
                    )));
                    let actual = self.node(tla::Kind::Field(value, "tag".into()));
                    (self.equal(actual, tag), value)
                };
                let mut predicates = Vec::new();
                for ((field, ty), refinement) in fields.iter().zip(refinements) {
                    if self.has_ranges(ty, refinement, &mut std::collections::BTreeSet::new()) {
                        let field = self.node(tla::Kind::Field(payload, field.clone()));
                        predicates.push(self.range_predicate(ty, refinement, field));
                    }
                }
                let predicate = self.node(tla::Kind::And(predicates));
                cases.push((Some(condition), predicate));
            }
            let fallback = self.truth();
            cases.push((None, fallback));
            return self.node(tla::Kind::Case(cases));
        }
        let fields = record.fields.clone();
        let refinements = constructors[&record.constructor].clone();
        let mut predicates = Vec::new();
        for ((field, ty), refinement) in fields.iter().zip(&refinements) {
            if self.has_ranges(ty, refinement, &mut std::collections::BTreeSet::new()) {
                let field = self.node(tla::Kind::Field(value, field.clone()));
                predicates.push(self.range_predicate(ty, refinement, field));
            }
        }
        self.node(tla::Kind::And(predicates))
    }
}
