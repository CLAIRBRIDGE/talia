use super::*;

mod checks;
mod predicates;

impl Lowering<'_> {
    pub(super) fn has_ranges(
        &self,
        ty: &ValueType,
        refinement: &source::Refinement,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
    ) -> bool {
        self.has_ranges_memo(
            ty,
            refinement,
            visiting,
            &mut std::collections::BTreeMap::new(),
        )
    }

    fn has_ranges_memo(
        &self,
        ty: &ValueType,
        refinement: &source::Refinement,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
        memo: &mut std::collections::BTreeMap<
            (
                ValueType,
                source::Refinement,
                std::collections::BTreeSet<SymbolId>,
            ),
            bool,
        >,
    ) -> bool {
        let key = (ty.clone(), refinement.clone(), visiting.clone());
        if let Some(value) = memo.get(&key) {
            return *value;
        }
        let result = (|| {
            use source::Refinement as R;
            match refinement {
                R::Range { .. } | R::Constructors(_) => true,
                R::Set(value) => {
                    let ValueType::Set(ty) = ty else { return false };
                    self.has_ranges_memo(ty, value, visiting, memo)
                }
                R::List(value) => {
                    let ValueType::List(ty) = ty else {
                        return false;
                    };
                    self.has_ranges_memo(ty, value, visiting, memo)
                }
                R::Map(key, value) => {
                    let ValueType::Map(key_ty, value_ty) = ty else {
                        return false;
                    };
                    self.has_ranges_memo(key_ty, key, visiting, memo)
                        || self.has_ranges_memo(value_ty, value, visiting, memo)
                }
                R::Tuple(values) => {
                    let ValueType::Tuple(types) = ty else {
                        return false;
                    };
                    types.iter().zip(values).any(|(ty, refinement)| {
                        self.has_ranges_memo(ty, refinement, visiting, memo)
                    })
                }
                R::None => match ty {
                    ValueType::Set(value) | ValueType::List(value) => {
                        self.has_ranges_memo(value, &R::None, visiting, memo)
                    }
                    ValueType::Map(key, value) => {
                        self.has_ranges_memo(key, &R::None, visiting, memo)
                            || self.has_ranges_memo(value, &R::None, visiting, memo)
                    }
                    ValueType::Tuple(values) => values
                        .iter()
                        .any(|value| self.has_ranges_memo(value, &R::None, visiting, memo)),
                    ValueType::Record(owner) if visiting.insert(*owner) => {
                        let record = &self.source.records[owner];
                        let found = record.constructors.iter().any(|(constructor, fields)| {
                            let refinements = &record.constructor_refinements[constructor];
                            fields.iter().zip(refinements).any(|((_, ty), refinement)| {
                                self.has_ranges_memo(ty, refinement, visiting, memo)
                            })
                        });
                        visiting.remove(owner);
                        found
                    }
                    _ => false,
                },
            }
        })();
        memo.insert(key, result);
        result
    }

    pub(super) fn first_range_origin(
        &self,
        ty: &ValueType,
        refinement: &source::Refinement,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
    ) -> Option<ast::Span> {
        self.first_range_origin_memo(
            ty,
            refinement,
            visiting,
            &mut std::collections::BTreeMap::new(),
        )
    }

    fn first_range_origin_memo(
        &self,
        ty: &ValueType,
        refinement: &source::Refinement,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
        memo: &mut std::collections::BTreeMap<
            (
                ValueType,
                source::Refinement,
                std::collections::BTreeSet<SymbolId>,
            ),
            Option<ast::Span>,
        >,
    ) -> Option<ast::Span> {
        let key = (ty.clone(), refinement.clone(), visiting.clone());
        if let Some(value) = memo.get(&key) {
            return value.clone();
        }
        let result = (|| {
            use source::Refinement as R;
            match refinement {
                R::Range { origin, .. } => Some(origin.clone()),
                R::Constructors(_) => refinement.first_origin().cloned(),
                R::Set(value) => {
                    let ValueType::Set(ty) = ty else { return None };
                    self.first_range_origin_memo(ty, value, visiting, memo)
                }
                R::List(value) => {
                    let ValueType::List(ty) = ty else { return None };
                    self.first_range_origin_memo(ty, value, visiting, memo)
                }
                R::Map(key, value) => {
                    let ValueType::Map(key_ty, value_ty) = ty else {
                        return None;
                    };
                    self.first_range_origin_memo(key_ty, key, visiting, memo)
                        .or_else(|| self.first_range_origin_memo(value_ty, value, visiting, memo))
                }
                R::Tuple(values) => {
                    let ValueType::Tuple(types) = ty else {
                        return None;
                    };
                    types.iter().zip(values).find_map(|(ty, refinement)| {
                        self.first_range_origin_memo(ty, refinement, visiting, memo)
                    })
                }
                R::None => match ty {
                    ValueType::Set(value) | ValueType::List(value) => {
                        self.first_range_origin_memo(value, &R::None, visiting, memo)
                    }
                    ValueType::Map(key, value) => self
                        .first_range_origin_memo(key, &R::None, visiting, memo)
                        .or_else(|| self.first_range_origin_memo(value, &R::None, visiting, memo)),
                    ValueType::Tuple(values) => values.iter().find_map(|value| {
                        self.first_range_origin_memo(value, &R::None, visiting, memo)
                    }),
                    ValueType::Record(owner) if visiting.insert(*owner) => {
                        let record = &self.source.records[owner];
                        let found = record
                            .constructors
                            .iter()
                            .find_map(|(constructor, fields)| {
                                let refinements = &record.constructor_refinements[constructor];
                                fields
                                    .iter()
                                    .zip(refinements)
                                    .find_map(|((_, ty), refinement)| {
                                        self.first_range_origin_memo(ty, refinement, visiting, memo)
                                    })
                            });
                        visiting.remove(owner);
                        found
                    }
                    _ => None,
                },
            }
        })();
        memo.insert(key, result.clone());
        result
    }
}
