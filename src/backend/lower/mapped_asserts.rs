use super::*;

pub(super) fn checks(
    source: &source::Model,
    checked: &Checked,
) -> Vec<(SymbolId, CoreExprId, crate::ast::Span)> {
    checked
        .names
        .mapped_assert_operators(&checked.declarations)
        .iter()
        .filter_map(|operator| {
            source.definitions.iter().find_map(|definition| {
                let symbol = source.symbol(definition.symbol);
                match definition.kind {
                    source::DefinitionKind::Value(body) if symbol.source_name == *operator => {
                        Some((definition.symbol, body, symbol.origin.clone()))
                    }
                    _ => None,
                }
            })
        })
        .collect()
}

pub(super) fn flags(c: &mut Lowering<'_>, checks: &[(SymbolId, CoreExprId, crate::ast::Span)]) {
    if checks.is_empty() {
        return;
    }
    let selector = c.special(
        crate::artifact::MAPPED_ASSERT_SELECTOR,
        Some(ValueType::Int),
    );
    c.module.constants.push(selector);
    c.mapped_selector = Some(selector);
    for (position, (_, body, origin)) in checks.iter().enumerate() {
        c.origin = origin.clone();
        let flag = c.special(
            &crate::artifact::mapped_assert_flag(position),
            Some(ValueType::Bool),
        );
        c.module.variables.push(flag);
        c.mapped_checks.push((c.assert_flags.len(), *body));
        c.assert_flags.push(flag);
    }
}

pub(super) fn invariants(
    c: &mut Lowering<'_>,
    checks: &[(SymbolId, CoreExprId, crate::ast::Span)],
) {
    let plain = c.assert_flags.len() - checks.len();
    for (position, (_, _, origin)) in checks.iter().enumerate() {
        c.origin = origin.clone();
        let flag = c.name(c.assert_flags[plain + position]);
        let falsehood = c.node(tla::Kind::Literal(tla::Literal::Bool(false)));
        let value = c.equal(flag, falsehood);
        let invariant = c.special(
            &crate::artifact::mapped_assert_invariant(position),
            Some(ValueType::Bool),
        );
        c.define(invariant, vec![], value, false, false);
    }
}

impl Lowering<'_> {
    pub(super) fn mapped_flag_value(&mut self, index: usize, flag: SymbolId) -> TlaId {
        let kept = self.name(flag);
        let Some(position) = self.mapped_checks.iter().position(|(at, _)| *at == index) else {
            return kept;
        };
        let body = self.mapped_checks[position].1;
        let selector = self.name(self.mapped_selector.expect("mapped assert selector"));
        let selected_value = self.node(tla::Kind::Literal(tla::Literal::Int(
            (position + 1).to_string(),
        )));
        let selected = self.equal(selector, selected_value);
        let check = self.expression(body);
        let failed = self.not(check);
        let failure = self.node(tla::Kind::And(vec![selected, failed]));
        self.node(tla::Kind::Or(vec![kept, failure]))
    }
}
