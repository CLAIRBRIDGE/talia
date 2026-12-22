use super::*;

impl Model {
    pub fn symbol(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id.0]
    }

    pub fn expression(&self, id: ExprId) -> &Expression {
        &self.expressions[id.0]
    }

    pub fn total(&self, id: ExprId) -> bool {
        self.total_within(id, 4)
    }

    pub fn total_name(&self, symbol: SymbolId, depth: usize) -> bool {
        use SymbolKind as K;
        match self.symbol(symbol).kind {
            K::State | K::Parameter | K::Local => true,
            K::Derived | K::Constant => {
                depth > 0
                    && self.definitions.iter().any(|definition| {
                        definition.symbol == symbol
                            && matches!(definition.kind, DefinitionKind::Value(value)
                                if self.total_within(value, depth - 1))
                    })
            }
            _ => false,
        }
    }

    fn total_within(&self, id: ExprId, depth: usize) -> bool {
        use {Binary as B, ExprKind as E, Unary as U};
        let total = |id| self.total_within(id, depth);
        match &self.expression(id).kind {
            E::Literal(_) => true,
            E::Name(symbol) => self.total_name(*symbol, depth),
            E::Unary(U::Not, value) => total(*value),
            E::Binary(
                B::Equal
                | B::NotEqual
                | B::Less
                | B::Greater
                | B::LessEqual
                | B::GreaterEqual
                | B::Equivalent
                | B::And
                | B::Or
                | B::Implies,
                left,
                right,
            ) => total(*left) && total(*right),
            _ => false,
        }
    }

    pub fn update_call(
        &self,
        condition: ExprId,
    ) -> Option<(&std::collections::BTreeSet<SymbolId>, &[ExprId])> {
        match &self.expression(condition).kind {
            ExprKind::Call(function, arguments) => self
                .update_arguments
                .get(function)
                .map(|read| (read, arguments.as_slice())),
            _ => None,
        }
    }

    pub fn value_constructor(&self, owner: SymbolId, path: &mut Vec<SymbolId>) -> Option<&String> {
        if path.contains(&owner) {
            return None;
        }
        path.push(owner);
        let found = self.records[&owner]
            .constructors
            .iter()
            .find(|(_, fields)| fields.iter().all(|(_, ty)| self.has_value(ty, path)))
            .map(|(constructor, _)| constructor);
        path.pop();
        found
    }

    pub fn has_value(&self, ty: &ValueType, path: &mut Vec<SymbolId>) -> bool {
        match ty {
            ValueType::Record(owner) => self.value_constructor(*owner, path).is_some(),
            ValueType::Tuple(values) => values.iter().all(|value| self.has_value(value, path)),
            _ => true,
        }
    }

    pub fn reaches_record(&self, ty: &ValueType, target: SymbolId) -> bool {
        self.type_reaches(
            ty,
            |part| matches!(part, ValueType::Record(owner) if *owner == target),
        )
    }

    pub fn type_reaches(
        &self,
        ty: &ValueType,
        mut predicate: impl FnMut(&ValueType) -> bool,
    ) -> bool {
        let mut pending = vec![ty.clone()];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(ty) = pending.pop() {
            let found = ty.any(|part| {
                if predicate(part) {
                    return true;
                }
                if let ValueType::Record(owner) = part
                    && seen.insert(*owner)
                {
                    pending.extend(
                        self.records[owner]
                            .constructors
                            .values()
                            .flatten()
                            .map(|(_, field)| field.clone()),
                    );
                }
                false
            });
            if found {
                return true;
            }
        }
        false
    }

    pub fn show_type(&self, ty: &ValueType) -> String {
        self.show_type_memo(ty, &mut std::collections::BTreeMap::new())
    }

    pub fn show_type_memo(
        &self,
        ty: &ValueType,
        memo: &mut std::collections::BTreeMap<ValueType, String>,
    ) -> String {
        let key = ty.clone();
        if let Some(value) = memo.get(&key) {
            return value.clone();
        }
        let result = match ty {
            ValueType::Variable(id) => format!("?{id}"),
            ValueType::Int => "Int".into(),
            ValueType::Bool => "Bool".into(),
            ValueType::String => "String".into(),
            ValueType::Enum(symbol) | ValueType::Record(symbol) => {
                self.names.display(&self.symbol(*symbol).source_name).into()
            }
            ValueType::Set(value) => format!("Set({})", self.show_type_memo(value, memo)),
            ValueType::List(value) => format!("List({})", self.show_type_memo(value, memo)),
            ValueType::Map(key, value) => {
                format!(
                    "Map({}, {})",
                    self.show_type_memo(key, memo),
                    self.show_type_memo(value, memo)
                )
            }
            ValueType::Tuple(values) => format!(
                "({})",
                values
                    .iter()
                    .map(|value| self.show_type_memo(value, memo))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ValueType::Function(arguments, result) => format!(
                "fn({}) -> {}",
                arguments
                    .iter()
                    .map(|value| self.show_type_memo(value, memo))
                    .collect::<Vec<_>>()
                    .join(", "),
                self.show_type_memo(result, memo)
            ),
        };
        memo.insert(key, result.clone());
        result
    }
}
