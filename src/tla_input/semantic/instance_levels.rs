use super::{graph::*, level_calls::Operand, levels::LevelPass, signatures::*};
use crate::tla_input::raw::SourceSpan;
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct ObligationGap {
    pub id: GapId,
    pub span: SourceSpan,
    pub reason: String,
    pub causes: Vec<GapId>,
}
#[derive(Clone, Debug)]
pub struct ModuleLevelFacts {
    pub constancy: ModuleConstancy,
    pub known: LevelSummary,
    pub gaps: Vec<GapId>,
    pub correct: bool,
}
#[derive(Clone, Debug)]
pub struct InstanceLevelResult {
    pub instance: InstanceId,
    pub checked: CheckedInstance,
    pub summary: SourceLevel,
    pub known: LevelSummary,
    pub gaps: Vec<GapId>,
    pub coverage: Coverage,
    pub correct: bool,
}
pub(super) type ActualOperands = BTreeMap<SymbolId, Operand>;

impl LevelPass<'_> {
    pub(super) fn reset_instance_summaries(&mut self) {
        self.out.module_levels.clear();
        self.out.instance_levels.clear();
        self.out.instance_bodies.clear();
        self.out.instance_body_facts.clear();
        self.out.pending_instances.clear();
        self.out.known_level_facts.clear();
        self.expressions.fill(None);
        for copy in &self.scope.instance_copies {
            self.definitions[copy.copy.0] = None;
        }
    }
    pub(super) fn obligation_gap(
        &mut self,
        span: &SourceSpan,
        reason: &str,
        mut causes: Vec<GapId>,
    ) -> GapId {
        causes.sort();
        causes.dedup();
        if let Some(g) = self
            .out
            .obligation_gaps
            .iter()
            .find(|g| g.span == *span && g.reason == reason && g.causes == causes)
        {
            return g.id;
        }
        let id = GapId(self.next_gap);
        self.next_gap += 1;
        self.out.obligation_gaps.push(ObligationGap {
            id,
            span: span.clone(),
            reason: reason.into(),
            causes,
        });
        id
    }
    pub(super) fn actual_operands(
        &mut self,
        instance: &CheckedInstance,
    ) -> (ActualOperands, Vec<GapId>) {
        let mut operands = BTreeMap::new();
        let mut gaps = Vec::new();
        for actual in &instance.actuals {
            let mut operand = match actual.value {
                ActualValue::Expression(e) | ActualValue::Lambda(e) => self.operand(e),
                ActualValue::Operator(callee) => {
                    let signature = self
                        .signature(callee, actual.actual_arity.unwrap_or(actual.declared_arity));
                    if let Some(sig) = signature {
                        Some(Operand {
                            summary: sig.summary.clone(),
                            correct: sig.correct,
                            signature: Some(sig),
                            parameter: None,
                        })
                    } else if let ResolvedCallee::Source(symbol) = callee {
                        self.definition(symbol)
                            .exact()
                            .cloned()
                            .map(|summary| Operand {
                                summary,
                                signature: None,
                                parameter: Some(symbol),
                                correct: self.out.definition_correct[symbol.0],
                            })
                    } else {
                        None
                    }
                }
                ActualValue::Unresolved(_) => None,
            };
            let subject = match actual.value {
                ActualValue::Expression(e) | ActualValue::Lambda(e) => {
                    Some(LevelSubject::Expression(e))
                }
                ActualValue::Operator(ResolvedCallee::Source(s)) => {
                    Some(LevelSubject::Definition(s))
                }
                _ => None,
            };
            if operand.is_none()
                && let Some(subject) = subject
            {
                let proved = self
                    .out
                    .known_level_facts
                    .iter()
                    .rev()
                    .find(|f| f.subject == subject)
                    .map(|f| f.summary.clone());
                if let Some(mut summary) = proved {
                    if let ActualValue::Lambda(e) = actual.value {
                        summary =
                            self.abstract_definition(summary, &self.scope.expressions[e.0].binders);
                    }
                    operand = Some(Operand {
                        summary,
                        signature: None,
                        parameter: None,
                        correct: true,
                    });
                }
            }
            if let Some(subject) = subject {
                let source_level = match subject {
                    LevelSubject::Expression(e) => self.expression(e),
                    LevelSubject::Definition(s) => self.definition(s),
                };
                if let SourceLevel::RetainedGap(gap) = source_level {
                    gaps.push(gap);
                }
            }
            if let Coverage::RetainedGap(gap) = actual.coverage {
                gaps.push(gap);
            }
            if let Some(operand) = operand {
                operands.insert(actual.declaration, operand);
            } else {
                let mut causes = Vec::new();
                match actual.value {
                    ActualValue::Expression(e) | ActualValue::Lambda(e) => {
                        if let SourceLevel::RetainedGap(g) = self.expression(e) {
                            causes.push(g);
                        }
                    }
                    ActualValue::Operator(ResolvedCallee::Source(s)) => {
                        if let SourceLevel::RetainedGap(g) = self.definition(s) {
                            causes.push(g);
                        }
                    }
                    ActualValue::Unresolved(Coverage::RetainedGap(g)) => causes.push(g),
                    _ => {}
                }
                gaps.push(self.obligation_gap(
                    &actual.span,
                    "Actual source signature is unknown.",
                    causes,
                ));
            }
            if actual.arity == ActualArity::DeferredArity {
                gaps.push(self.obligation_gap(
                    &actual.span,
                    "Default operator arity differs; derived signature remains retained.",
                    Vec::new(),
                ));
            }
        }
        (operands, gaps)
    }
    pub(super) fn pending(
        &mut self,
        instance: &CheckedInstance,
        declaration: Option<SymbolId>,
        rule: InstanceLevelRule,
        reason: &str,
        gaps: &[GapId],
        bound: Option<Level>,
        minimum: Option<(ParameterPosition, Level)>,
        link: Option<ParameterLink>,
    ) {
        let actual = declaration.and_then(|d| instance.actuals.iter().find(|a| a.declaration == d));
        self.out.pending_instances.push(PendingLevelObligation {
            rule,
            instance: instance.id,
            target: instance.target,
            declaration,
            actual: actual.map(|a| a.value),
            unknown: reason.into(),
            gaps: gaps.to_vec(),
            known_bound: bound,
            known_minimum: minimum,
            known_link: link,
            span: actual.map_or_else(|| instance.span.clone(), |a| a.span.clone()),
        });
    }
    pub(super) fn instance_level(&mut self, id: InstanceId) -> InstanceLevelResult {
        crate::stack::maybe_grow(|| self.instance_level_inner(id))
    }
    fn instance_level_inner(&mut self, id: InstanceId) -> InstanceLevelResult {
        if let Some(facts) = self.out.instance_levels.get(&id) {
            return facts.clone();
        }
        let instance = self
            .scope
            .checked_instances
            .iter()
            .find(|i| i.id == id)
            .unwrap()
            .clone();
        if !self.active_instances.insert(id) {
            let gap = self.obligation_gap(
                &instance.span,
                "Cyclic instance-level dependency.",
                Vec::new(),
            );
            return InstanceLevelResult {
                instance: id,
                checked: instance.clone(),
                summary: SourceLevel::RetainedGap(gap),
                known: LevelSummary::constant(),
                gaps: vec![gap],
                coverage: Coverage::RetainedGap(gap),
                correct: true,
            };
        }
        let target = self.module_level(instance.target);
        let (actuals, mut gaps) = self.actual_operands(&instance);
        gaps.extend(&target.gaps);
        if let Coverage::RetainedGap(g) = instance.binding_coverage {
            gaps.push(g);
        }
        let correct = self.check_instance(&instance, &target, &actuals, &mut gaps);
        let mut known = self.substitute_summary(&target.known, &actuals, target.constancy);
        for actual in actuals.values() {
            known.constraints(&actual.summary);
        }
        known.hide(&instance.formals);
        known
            .minima
            .retain(|p, _| !instance.formals.contains(&p.operator));
        known
            .links
            .retain(|l| !instance.formals.contains(&l.position.operator));
        gaps.sort();
        gaps.dedup();
        let (summary, coverage) = if gaps.is_empty() {
            (SourceLevel::Exact(known.clone()), Coverage::Exact)
        } else {
            let gap = self.obligation_gap(
                &instance.span,
                "Instance obligations retain unknown premises.",
                gaps.clone(),
            );
            self.pending(
                &instance,
                None,
                InstanceLevelRule::L10Composition,
                "Composition carries incoming gaps.",
                &gaps,
                None,
                None,
                None,
            );
            (SourceLevel::RetainedGap(gap), Coverage::RetainedGap(gap))
        };
        let mut checked = instance.clone();
        checked.coverage = coverage;
        checked.pending_levels = self
            .out
            .pending_instances
            .iter()
            .filter(|p| p.instance == id)
            .cloned()
            .collect();
        let result = InstanceLevelResult {
            instance: id,
            checked,
            summary,
            known,
            gaps,
            coverage,
            correct,
        };
        self.active_instances.remove(&id);
        self.out.instance_levels.insert(id, result.clone());
        result
    }
}
