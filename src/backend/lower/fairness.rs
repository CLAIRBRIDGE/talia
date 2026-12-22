use super::*;

impl Lowering<'_> {
    pub(super) fn step_contains_fair_action(
        &self,
        step: SymbolId,
        fairness: &source::Fairness,
    ) -> bool {
        if let Some(signature) = &self.source.symbol(fairness.target).signature
            && signature.parameters.iter().any(|parameter| {
                let symbol = self.source.symbol(*parameter);
                self.has_ranges(
                    symbol.ty.as_ref().expect("checked action parameter"),
                    self.source
                        .refinements
                        .get(parameter)
                        .unwrap_or(&source::Refinement::None),
                    &mut std::collections::BTreeSet::new(),
                )
            })
        {
            return false;
        }
        let Some(body) = self.source.definitions.iter().find_map(|definition| {
            if definition.symbol == step
                && let source::DefinitionKind::Action { parameters, body } = &definition.kind
                && parameters.is_empty()
            {
                Some(*body)
            } else {
                None
            }
        }) else {
            return false;
        };
        self.fair_action_alternative(body, fairness, &mut Vec::new(), 64)
    }

    fn fair_action_alternative(
        &self,
        action: CoreActionId,
        fairness: &source::Fairness,
        bounds: &mut Vec<(SymbolId, CoreExprId)>,
        fuel: usize,
    ) -> bool {
        use source::{ActionKind as A, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        match &self.source.actions[action.0].kind {
            A::Choice(alternatives) => alternatives
                .iter()
                .any(|body| self.fair_action_alternative(*body, fairness, bounds, fuel - 1)),
            A::Bound {
                binder,
                domain,
                body,
            } => {
                bounds.push((*binder, *domain));
                let found = self.fair_action_alternative(*body, fairness, bounds, fuel - 1);
                bounds.pop();
                found
            }
            A::Invoke(target, arguments)
                if *target == fairness.target && arguments.len() == fairness.arguments.len() =>
            {
                let mut assigned = std::collections::BTreeMap::new();
                for (actual, wanted) in arguments.iter().zip(&fairness.arguments) {
                    if let E::Name(binder) = self.source.expression(*actual).kind
                        && let Some((_, domain)) = bounds.iter().find(|(bound, _)| *bound == binder)
                    {
                        let E::Name(parameter) = self.source.expression(*wanted).kind else {
                            return false;
                        };
                        let Some((_, fair_domain)) =
                            fairness.bounds.iter().find(|(s, _)| *s == parameter)
                        else {
                            return false;
                        };
                        if !self.key_proofs.same(self.source, *domain, *fair_domain, 24) {
                            return false;
                        }
                        if let Some(previous) = assigned.insert(binder, parameter)
                            && previous != parameter
                        {
                            return false;
                        }
                    } else if !self.key_proofs.same(self.source, *actual, *wanted, 24) {
                        return false;
                    }
                }
                bounds
                    .iter()
                    .all(|(binder, _)| assigned.contains_key(binder))
            }
            _ => false,
        }
    }
}
