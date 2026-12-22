use super::*;

impl Lowering<'_> {
    pub(in crate::backend::lower) fn total_read(&self, id: CoreExprId, fuel: usize) -> bool {
        use source::SymbolKind as K;
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        let expression = self.source.expression(id);
        match &expression.kind {
            E::Literal(_) => true,
            E::Name(symbol) => {
                let declared = self.source.symbol(*symbol);
                match declared.kind {
                    K::State => {
                        self.source.states.contains(symbol)
                            && !self.key_proofs.after_expressions.contains(&id)
                    }
                    K::Parameter => true,
                    K::Local => self.key_proofs.domains.contains_key(symbol),
                    _ => self
                        .key_proofs
                        .value(self.source, *symbol)
                        .is_some_and(|value| self.total_constant_set(value)),
                }
            }
            E::Index(map, key) => {
                self.total_read(*map, fuel)
                    && self.total_read(*key, fuel)
                    && self.fixed_read_key(*map, *key)
            }
            E::Field(record, field) => {
                let ValueType::Record(owner) = self.source.expression(*record).ty else {
                    return false;
                };
                self.total_read(*record, fuel)
                    && self.source.records[&owner]
                        .constructors
                        .values()
                        .all(|fields| fields.iter().any(|(name, _)| name == field))
            }
            E::Position(tuple, _) => self.total_read(*tuple, fuel),
            E::Record(fields) | E::Message { fields, .. } => {
                let ValueType::Record(owner) = expression.ty else {
                    return false;
                };
                let record = &self.source.records[&owner];
                let (declared, refinements) = match &expression.kind {
                    E::Message { constructor, .. } => (
                        &record.constructors[constructor],
                        &record.constructor_refinements[constructor],
                    ),
                    _ => (&record.fields, &record.field_refinements),
                };
                fields.iter().zip(declared.iter().zip(refinements)).all(
                    |((_, value), ((_, ty), refinement))| {
                        self.total_read(*value, fuel)
                            && self.proved_in_range(*value, ty, refinement)
                    },
                )
            }
            E::Tuple(values) => values.iter().all(|value| self.total_read(*value, fuel)),
            E::Map { binders, value } => {
                binders
                    .iter()
                    .all(|(_, domain)| self.total_read(*domain, fuel))
                    && self.total_read(*value, fuel)
            }
            _ => false,
        }
    }
}
