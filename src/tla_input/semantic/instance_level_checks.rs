use super::{
    graph::*,
    instance_levels::{ActualOperands, ModuleLevelFacts},
    levels::LevelPass,
    signatures::*,
};

impl LevelPass<'_> {
    pub(super) fn check_instance(
        &mut self,
        instance: &CheckedInstance,
        target: &ModuleLevelFacts,
        actuals: &ActualOperands,
        gaps: &mut Vec<GapId>,
    ) -> bool {
        let mut correct = target.correct && actuals.values().all(|a| a.correct);
        if let ModuleConstancy::RetainedGap(gap) = target.constancy {
            gaps.push(gap);
            self.pending(
                instance,
                None,
                InstanceLevelRule::L11Constancy,
                "Target context constancy is unknown.",
                &[gap],
                None,
                None,
                None,
            );
        }
        for actual in &instance.actuals {
            let declaration = self.scope.symbol(actual.declaration).clone();
            let blanket = match target.constancy {
                ModuleConstancy::Nonconstant => Some(if declaration.kind == SymbolKind::Variable {
                    Level::State
                } else {
                    Level::Constant
                }),
                _ => None,
            };
            let upper = target.known.upper_bounds.get(&declaration.id).copied();
            let operand = actuals.get(&declaration.id);
            if matches!(target.constancy, ModuleConstancy::RetainedGap(_)) {
                self.pending(
                    instance,
                    Some(declaration.id),
                    InstanceLevelRule::L7Ceiling,
                    "Blanket ceiling needs exact target constancy.",
                    gaps,
                    None,
                    None,
                    None,
                );
            }
            if let Some(operand) = operand {
                for ceiling in blanket.into_iter().chain(upper) {
                    if operand.summary.level > ceiling {
                        correct = false;
                        if operand.correct {
                            self.instance_ceiling(instance, &declaration.name, ceiling);
                        }
                    }
                }
                if actual.declared_arity > 0 && !operand.summary.is_leibniz() {
                    self.diagnostic(ScopeRule::L5, format!("Error in instantiating module '{}':\n A non-Leibniz operator substituted for '{}'.", self.source.module(instance.target).name, declaration.name), &instance.span);
                }
            } else {
                self.pending(
                    instance,
                    Some(declaration.id),
                    InstanceLevelRule::L7Ceiling,
                    "Actual level is unknown.",
                    gaps,
                    upper.or(blanket),
                    None,
                    None,
                );
            }
            for (position, required) in target
                .known
                .minima
                .iter()
                .filter(|(p, _)| p.operator == declaration.id)
            {
                let supplied = operand.and_then(|a| a.signature.as_ref());
                if let Some(signature) = supplied
                    && let Some(maximum) = signature.ceilings.get(position.argument)
                {
                    if maximum < required {
                        correct = false;
                        if signature.correct {
                            let printed = upper.map_or_else(|| "null".into(), |l| l.to_string());
                            self.diagnostic(ScopeRule::L8, format!("Level error in instantiating module '{}':\nThe level of the argument {} of the operator {} \nmust be at least {}.", self.source.module(instance.target).name, position.argument, signature.name, printed), &instance.span);
                        }
                    }
                    continue;
                }
                if operand.is_none_or(|a| a.parameter.is_none()) {
                    let gap = self.obligation_gap(
                        &actual.span,
                        "Supplied operator capability is unknown.",
                        gaps.clone(),
                    );
                    gaps.push(gap);
                    self.pending(
                        instance,
                        Some(declaration.id),
                        InstanceLevelRule::L8Capability,
                        "Known minimum has no proved supplied capability.",
                        &[gap],
                        None,
                        Some((*position, *required)),
                        None,
                    );
                }
            }
        }
        for link in &target.known.links {
            let operator = actuals.get(&link.position.operator);
            let parameter = actuals.get(&link.parameter);
            let signature = operator.and_then(|a| a.signature.as_ref());
            if let (Some(signature), Some(parameter)) = (signature, parameter)
                && let Some(maximum) = signature.ceilings.get(link.position.argument)
            {
                if parameter.summary.level > *maximum {
                    correct = false;
                    if signature.correct && parameter.correct {
                        self.diagnostic(ScopeRule::L9, format!("Level error when instantiating module '{}':\nThe level of the argument {} of the operator {}' \nmust be at most {}.", self.source.module(instance.target).name, link.position.argument, self.scope.symbol(link.position.operator).name, maximum), &instance.span);
                    }
                }
                continue;
            }
            if operator.is_none() || parameter.is_none() || signature.is_some() {
                let gap = self.obligation_gap(
                    &instance.span,
                    "Linked actual or operator ceiling is unknown.",
                    gaps.clone(),
                );
                gaps.push(gap);
                self.pending(
                    instance,
                    Some(link.position.operator),
                    InstanceLevelRule::L9Links,
                    "Linked maximum retains an unknown operand.",
                    &[gap],
                    None,
                    None,
                    Some(*link),
                );
            }
        }
        if !target.gaps.is_empty() {
            for rule in [
                InstanceLevelRule::L7Ceiling,
                InstanceLevelRule::L8Capability,
                InstanceLevelRule::L9Links,
            ] {
                self.pending(
                    instance,
                    None,
                    rule,
                    "Target retains additional unchecked constraints.",
                    &target.gaps,
                    None,
                    None,
                    None,
                );
            }
        }
        correct
    }
    fn instance_ceiling(&mut self, instance: &CheckedInstance, parameter: &str, maximum: Level) {
        self.diagnostic(ScopeRule::L7, format!("Level error in instantiating module '{}':\nThe level of the expression or operator substituted for '{}' \nmust be at most {}.", self.source.module(instance.target).name, parameter, maximum), &instance.span);
    }
}
