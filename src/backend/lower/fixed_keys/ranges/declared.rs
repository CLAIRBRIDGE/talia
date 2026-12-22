use super::*;

impl Lowering<'_> {
    pub(super) fn declared(&self, id: CoreExprId, fuel: usize) -> Option<(ValueType, R)> {
        if fuel == 0 {
            return None;
        }
        let fuel = fuel - 1;
        match &self.source.expression(id).kind {
            E::Name(symbol) => {
                let symbol = *symbol;
                let declared = self.source.symbol(symbol);
                (matches!(declared.kind, source::SymbolKind::State)
                    && self.source.states.contains(&symbol)
                    && !self.key_proofs.after_expressions.contains(&id))
                .then(|| {
                    (
                        declared.ty.clone().unwrap(),
                        self.source
                            .refinements
                            .get(&symbol)
                            .cloned()
                            .unwrap_or_default(),
                    )
                })
            }
            E::Index(map, _) => {
                let (ty, refinement) = self.declared(*map, fuel)?;
                let ValueType::Map(_, value) = &ty else {
                    return None;
                };
                let (_, part) = map_parts(&refinement);
                Some((value.as_ref().clone(), part))
            }
            E::Position(tuple, position) => {
                let (ty, refinement) = self.declared(*tuple, fuel)?;
                let ValueType::Tuple(types) = &ty else {
                    return None;
                };
                let parts = tuple_parts(&refinement, types.len());
                Some((types.get(*position)?.clone(), parts.get(*position)?.clone()))
            }
            E::Field(record, field) => {
                let ValueType::Record(owner) = self.source.expression(*record).ty else {
                    return None;
                };
                let record = &self.source.records[&owner];
                let mut found = None;
                for (constructor, fields) in &record.constructors {
                    let Some(position) = fields.iter().position(|(name, _)| name == field) else {
                        continue;
                    };
                    let refinement = record.constructor_refinements[constructor][position].clone();
                    let part = (fields[position].1.clone(), refinement);
                    match &found {
                        None => found = Some(part),
                        Some(previous) if *previous == part => {}
                        Some(_) => return None,
                    }
                }
                found
            }
            _ => None,
        }
    }

    pub(super) fn refines(
        &self,
        ty: &ValueType,
        own: &R,
        wanted_ty: &ValueType,
        wanted: &R,
        fuel: usize,
    ) -> bool {
        if self.no_ranges(wanted_ty, wanted) {
            return true;
        }
        if fuel == 0 || ty != wanted_ty {
            return false;
        }
        let fuel = fuel - 1;
        match (own, wanted) {
            (R::None, R::None) => true,
            (
                R::Range { low, high, .. },
                R::Range {
                    low: wanted_low,
                    high: wanted_high,
                    ..
                },
            ) => {
                self.bound_at_least(*low, *wanted_low, fuel)
                    && self.bound_at_least(*wanted_high, *high, fuel)
            }
            _ => match ty {
                ValueType::Set(element) | ValueType::List(element) => {
                    let Some((_, own)) = element_parts(ty, own) else {
                        return false;
                    };
                    let Some((_, wanted)) = element_parts(ty, wanted) else {
                        return false;
                    };
                    self.refines(element, &own, element, &wanted, fuel)
                }
                ValueType::Map(key, value) => {
                    let (own_key, own_value) = map_parts(own);
                    let (wanted_key, wanted_value) = map_parts(wanted);
                    self.refines(key, &own_key, key, &wanted_key, fuel)
                        && self.refines(value, &own_value, value, &wanted_value, fuel)
                }
                ValueType::Tuple(types) => {
                    let own = tuple_parts(own, types.len());
                    let wanted = tuple_parts(wanted, types.len());
                    types
                        .iter()
                        .enumerate()
                        .all(|(index, ty)| self.refines(ty, &own[index], ty, &wanted[index], fuel))
                }
                ValueType::Record(owner) => {
                    let record = &self.source.records[owner];
                    record.constructors.iter().all(|(constructor, fields)| {
                        let parts = |refinement: &R| match refinement {
                            R::Constructors(all) => all.get(constructor).cloned(),
                            _ => record.constructor_refinements.get(constructor).cloned(),
                        };
                        let (Some(own), Some(wanted)) = (parts(own), parts(wanted)) else {
                            return false;
                        };
                        fields.iter().enumerate().all(|(index, (_, ty))| {
                            self.refines(ty, &own[index], ty, &wanted[index], fuel)
                        })
                    })
                }
                _ => false,
            },
        }
    }
}
