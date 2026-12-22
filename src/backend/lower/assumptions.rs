use super::*;

const INDEX_VALUE: &str = "\u{1}";

impl Lowering<'_> {
    pub(super) fn range_assumptions(&mut self) {
        let source = self.source;
        let constants = source.definitions.iter().filter_map(|definition| {
            (matches!(definition.kind, source::DefinitionKind::Value(_))
                && source.symbol(definition.symbol).kind == source::SymbolKind::Constant
                && source.refinements.contains_key(&definition.symbol))
            .then_some(definition.symbol)
        });
        let symbols = source.parameters.iter().copied().chain(constants);
        for symbol in symbols.collect::<Vec<_>>() {
            let ty = source.symbol(symbol).ty.clone().unwrap();
            let refinement = source.refinements.get(&symbol).cloned().unwrap_or_default();
            if !self.has_ranges(&ty, &refinement, &mut std::collections::BTreeSet::new()) {
                continue;
            }
            self.origin = self
                .first_range_origin(&ty, &refinement, &mut std::collections::BTreeSet::new())
                .unwrap_or_else(|| source.symbol(symbol).origin.clone());
            let value = self.name(symbol);
            let within = self.range_predicate(&ty, &refinement, value);
            let check = if self.apalache {
                within
            } else {
                let message = self.message(&format!(
                    "{} is outside its declared range",
                    source.symbol(symbol).source_name
                ));
                self.assertion(within, message)
            };
            let name = format!("TaliaRange_{}", source.symbol(symbol).generated_name);
            let assumption = self.special(&name, Some(ValueType::Bool));
            self.define(assumption, vec![], check, false, true);
        }
    }

    pub(super) fn assumption(
        &mut self,
        checked: &Checked,
        definition: &source::Definition,
    ) -> TlaId {
        let source::DefinitionKind::Assume(value) = definition.kind else {
            unreachable!("the value of an assume definition");
        };
        if self.apalache {
            return self.expression(value);
        }
        let name = &self.source.symbol(definition.symbol).source_name;
        let levels = checked.names.instance_assumption_indices(name);
        let mut indices = Vec::new();
        let mut body = value;
        while indices.len() < levels
            && let source::ExprKind::Quant {
                universal: true,
                binder,
                domain,
                value: inner,
            } = self.source.expression(body).kind
        {
            indices.push((binder, domain));
            body = inner;
        }
        if indices.len() < levels {
            indices.clear();
            body = value;
        }
        let note = checked
            .names
            .instance_assumption_note(name, &vec![INDEX_VALUE.to_string(); indices.len()])
            .unwrap_or_default();
        let mut texts = note.split(INDEX_VALUE);
        let saved = std::mem::replace(
            &mut self.origin,
            self.source.expression(value).origin.clone(),
        );
        let first = texts.next().unwrap_or_default();
        let first = self.message(&format!("assumption is false{first}"));
        let mut parts = vec![self.string(first)];
        for ((binder, _), text) in indices.iter().zip(texts) {
            parts.push(self.name(*binder));
            let text = self.text(tla_diagnostic_text(text));
            parts.push(self.string(text));
        }
        self.origin = saved;
        let message = if indices.is_empty() {
            parts[0]
        } else {
            self.node(tla::Kind::Tuple(parts))
        };
        let lowered = self.expression(body);
        let assert = self.node(tla::Kind::Builtin(tla::Builtin::Assert));
        let mut checked_value = self.node(tla::Kind::Call(assert, vec![lowered, message]));
        for (binder, domain) in indices.into_iter().rev() {
            let domain = self.expression(domain);
            checked_value = self.node(tla::Kind::Quant {
                universal: true,
                binder,
                domain,
                value: checked_value,
            });
        }
        checked_value
    }
}
