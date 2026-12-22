use super::*;
use std::collections::BTreeSet;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn runtime_fold_checks(
        &mut self,
        function: TlaId,
        arguments: &[TlaId],
        active: TlaId,
        visiting: &mut BTreeSet<SymbolId>,
        cache: &mut super::runtime_calls::RuntimeWalk,
    ) -> Vec<FoundRuntimeCheck> {
        let [operator, base, values] = arguments else {
            return Vec::new();
        };
        let (parameters, lambda, templates) = match self.module.expressions[operator.0].kind.clone()
        {
            tla::Kind::Lambda { parameters, body } => {
                let truth = self.truth();
                let checks = self.runtime_checks_in_cached(body, truth, visiting, cache);
                (parameters, Some(body), checks)
            }
            tla::Kind::Name(symbol) => {
                let Some(signature) = self.module.symbols[symbol.0].signature.clone() else {
                    return Vec::new();
                };
                let templates = if let Some(checks) = cache.templates.get(&symbol) {
                    checks.clone()
                } else if let Some(body) = self
                    .module
                    .definitions
                    .iter()
                    .find(|definition| definition.name == symbol)
                    .map(|definition| definition.value)
                {
                    if !visiting.insert(symbol) {
                        return Vec::new();
                    }
                    let truth = self.truth();
                    let checks = self.runtime_checks_in_cached(body, truth, visiting, cache);
                    visiting.remove(&symbol);
                    checks
                } else {
                    return Vec::new();
                };
                (signature.parameters, None, templates)
            }
            _ => return Vec::new(),
        };
        let [accumulator, element] = parameters.as_slice() else {
            return Vec::new();
        };
        let accumulator_type = self.module.symbols[accumulator.0].ty.clone().unwrap();
        let element_type = self.module.symbols[element.0].ty.clone().unwrap();
        let pair_type = ValueType::Tuple(Arc::from([ValueType::Bool, accumulator_type]));
        let builtin = match self.module.expressions[function.0].kind {
            tla::Kind::Builtin(builtin) => builtin,
            _ => unreachable!(),
        };
        let mut found = Vec::new();
        for mut check in templates {
            let pair = self.fresh(pair_type.clone());
            let item = self.fresh(element_type.clone());
            let pair_value = self.name(pair);
            let item_value = self.name(item);
            let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
            let two = self.node(tla::Kind::Literal(tla::Literal::Int("2".into())));
            let previous_failure = self.index(pair_value, one);
            let previous_value = self.index(pair_value, two);
            let scope = cache.scope.clone();
            let failure = self.runtime_instantiate(
                check.bad,
                &[*accumulator, *element],
                &[previous_value, item_value],
                &scope,
            );
            let failure = self.node(tla::Kind::Or(vec![previous_failure, failure]));
            let next_value = match lambda {
                Some(body) => self.runtime_instantiate(
                    body,
                    &[*accumulator, *element],
                    &[previous_value, item_value],
                    &scope,
                ),
                None => self.call_node(*operator, vec![previous_value, item_value]),
            };
            let body = self.node(tla::Kind::Tuple(vec![failure, next_value]));
            let op = self.node(tla::Kind::Lambda {
                parameters: vec![pair, item],
                body,
            });
            let falsehood = self.falsehood();
            let base = self.node(tla::Kind::Tuple(vec![falsehood, *base]));
            let folded = self.apalache_fold(builtin, op, base, *values, pair_type.clone());
            let bad = self.index(folded, one);
            check.bad = self.runtime_and(active, bad);
            found.push(check);
        }
        found
    }
}
