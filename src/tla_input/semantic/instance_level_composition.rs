use super::{graph::*, instance_levels::ActualOperands, levels::LevelPass, signatures::*};
use std::collections::BTreeSet;

impl LevelPass<'_> {
    pub(super) fn substitute_summary(
        &self,
        body: &LevelSummary,
        actuals: &ActualOperands,
        constancy: ModuleConstancy,
    ) -> LevelSummary {
        let parameters = |p: &SymbolId| -> BTreeSet<SymbolId> {
            actuals
                .get(p)
                .map_or_else(|| BTreeSet::from([*p]), |a| a.summary.contributing.clone())
        };
        let mut out = LevelSummary::constant();
        out.level = body.level;
        for p in &body.contributing {
            if let Some(actual) = actuals.get(p) {
                out.level = out.level.max(actual.summary.level);
            }
            out.contributing.extend(parameters(p));
        }
        for p in &body.all_parameters {
            if let Some(a) = actuals.get(p) {
                out.all_parameters.extend(&a.summary.all_parameters);
                out.non_leibniz.extend(&a.summary.non_leibniz);
                if body.non_leibniz.contains(p) {
                    out.non_leibniz.extend(&a.summary.all_parameters);
                }
            } else {
                out.all_parameters.insert(*p);
                if body.non_leibniz.contains(p) {
                    out.non_leibniz.insert(*p);
                }
            }
        }
        for (p, bound) in &body.upper_bounds {
            let bound = if constancy == ModuleConstancy::Nonconstant {
                match self.scope.symbol(*p).kind {
                    SymbolKind::Constant => Level::Constant,
                    SymbolKind::Variable => Level::State,
                    _ => *bound,
                }
            } else {
                *bound
            };
            for parameter in parameters(p) {
                out.bound(parameter, bound);
            }
        }
        for (position, minimum) in &body.minima {
            match actuals.get(&position.operator) {
                None => out.minimum(*position, *minimum),
                Some(actual) => {
                    if let Some(operator) = actual.parameter {
                        out.minimum(
                            ParameterPosition {
                                operator,
                                argument: position.argument,
                            },
                            *minimum,
                        );
                    }
                }
            }
        }
        for link in &body.links {
            let actual = actuals.get(&link.position.operator);
            if let Some(signature) = actual.and_then(|a| a.signature.as_ref()) {
                if let Some(bound) = signature.ceilings.get(link.position.argument) {
                    for p in parameters(&link.parameter) {
                        out.bound(p, *bound);
                    }
                }
            } else {
                let operator = actual
                    .and_then(|a| a.parameter)
                    .unwrap_or(link.position.operator);
                let position = ParameterPosition {
                    operator,
                    argument: link.position.argument,
                };
                if let Some(parameter) = actuals.get(&link.parameter) {
                    out.minimum(position, parameter.summary.level);
                }
                if actual.is_none() {
                    out.links.insert(*link);
                } else {
                    for parameter in parameters(&link.parameter) {
                        out.links.insert(ParameterLink {
                            position,
                            parameter,
                        });
                    }
                }
            }
        }
        out
    }
    pub(super) fn copied_definition(&mut self, id: SymbolId) -> SourceLevel {
        super::cost::visit(1);
        let copy = self.scope.instance_copies[self.copies[&id]].clone();
        let symbol = self.scope.symbol(id).clone();
        if !self.active_definitions.insert(id) {
            return self.gap(
                LevelSubject::Definition(id),
                &symbol.binding_span,
                "Cyclic copied signature dependency.",
            );
        }
        let instance = self
            .scope
            .checked_instances
            .iter()
            .find(|i| i.id == copy.instance)
            .unwrap()
            .clone();
        let target = self.module_level(instance.target);
        let (actuals, mut gaps) = self.actual_operands(&instance);
        gaps.extend(&target.gaps);
        let source = if self.is_copy(copy.source) {
            self.definition(copy.source);
            self.out.instance_bodies.get(&copy.source).cloned()
        } else {
            self.scope
                .symbol(copy.source)
                .body
                .map(|body| self.expression(body))
        };
        let mut known = None;
        match source {
            Some(SourceLevel::Exact(body)) => {
                known = Some(self.substitute_summary(&body, &actuals, target.constancy))
            }
            Some(SourceLevel::RetainedGap(g)) => {
                gaps.push(g);
                let proved = self
                    .out
                    .instance_body_facts
                    .get(&copy.source)
                    .cloned()
                    .or_else(|| {
                        let body = self.scope.symbol(copy.source).body?;
                        self.out
                            .known_level_facts
                            .iter()
                            .rev()
                            .find(|f| f.subject == LevelSubject::Expression(body))
                            .map(|f| f.summary.clone())
                    });
                if let Some(body) = proved {
                    known = Some(self.substitute_summary(&body, &actuals, target.constancy));
                }
            }
            None => gaps.push(self.obligation_gap(
                &symbol.binding_span,
                "Copied operator body has no checked source signature.",
                Vec::new(),
            )),
        }
        if let Coverage::RetainedGap(g) = instance.binding_coverage {
            gaps.push(g);
        }
        let body = if gaps.is_empty() {
            SourceLevel::Exact(known.clone().unwrap())
        } else {
            SourceLevel::RetainedGap(self.obligation_gap(
                &symbol.binding_span,
                "Copied body carries substitution gaps.",
                gaps,
            ))
        };
        self.out.instance_bodies.insert(id, body.clone());
        if let Some(summary) = &known {
            self.out.instance_body_facts.insert(id, summary.clone());
        }
        let result = match body {
            SourceLevel::Exact(s) => {
                SourceLevel::Exact(self.abstract_definition(s, &symbol.formals))
            }
            gap => {
                if let Some(s) = known {
                    self.out.known_level_facts.push(KnownLevelFacts { subject: LevelSubject::Definition(id), summary: self.abstract_definition(s, &symbol.formals), span: symbol.binding_span.clone(), derivation: "L10 substitution of independently exact source and actual signatures" });
                }
                gap
            }
        };
        self.out.definition_correct[id.0] = self.out.definition_correct[copy.source.0]
            && actuals.values().all(|a| a.correct)
            && target.correct;
        self.active_definitions.remove(&id);
        result
    }
}
