use super::*;

impl Lowering<'_> {
    pub(super) fn step_property(&mut self, value: TlaId, frame: SymbolId) -> TlaId {
        let frame_value = self.name(frame);
        let unchanged = self.node(tla::Kind::Unary(tla::Unary::Unchanged, frame_value));
        if self.apalache {
            return self.node(tla::Kind::Or(vec![value, unchanged]));
        }
        let action = self.node(tla::Kind::Or(vec![unchanged, value]));
        let value = self.node(tla::Kind::Stutter {
            action,
            frame: frame_value,
        });
        self.node(tla::Kind::Unary(tla::Unary::Always, value))
    }

    pub(super) fn checked_step_property(
        &mut self,
        symbol: SymbolId,
        value: TlaId,
        frame: SymbolId,
    ) -> TlaId {
        let value = match self.step_actions.get(&symbol).copied() {
            Some(action) => {
                self.define(action, vec![], value, false, false);
                self.name(action)
            }
            None => value,
        };
        self.step_property(value, frame)
    }
}

pub(super) fn checked_step(
    source: &source::Model,
    checked: &Checked,
    symbol: SymbolId,
    body: CoreExprId,
) -> bool {
    source.symbol(symbol).kind == source::SymbolKind::Property
        && source.expression(body).effect.base == source::Level::Action
        && !checked
            .declarations
            .get(symbol.0)
            .is_some_and(|declaration| {
                checked.names.is_mapped_property(&declaration.name)
                    && !checked.names.is_mapped_step_frame(&declaration.name)
                    && !checked.names.is_indexed_job_operator(&declaration.name)
            })
}

pub(super) fn step_action_operators(
    c: &mut Lowering<'_>,
    checked: &Checked,
) -> std::collections::BTreeMap<SymbolId, SymbolId> {
    let source = c.source;
    let read = source
        .expressions
        .iter()
        .filter_map(|expression| match expression.kind {
            source::ExprKind::Name(symbol) => Some(symbol),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    let mut operators = std::collections::BTreeMap::new();
    for definition in &source.definitions {
        if let source::DefinitionKind::Value(body) = definition.kind
            && read.contains(&definition.symbol)
            && checked_step(source, checked, definition.symbol, body)
        {
            let name = format!(
                "TaliaStepAction_{}",
                source.symbol(definition.symbol).generated_name
            );
            operators.insert(definition.symbol, c.special(&name, Some(ValueType::Bool)));
        }
    }
    operators
}
