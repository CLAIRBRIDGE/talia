use super::instance_levels::{InstanceLevelResult, ModuleLevelFacts, ObligationGap};
use super::{graph::*, signatures::*, source::SourceGraph};
use crate::tla_input::raw::SourceSpan;
use std::collections::{BTreeMap, BTreeSet};

pub use super::graph::ScopeRule as LevelRule;
pub type LevelDiagnostic = SemanticDiagnostic;
#[derive(Clone, Debug)]
pub struct LevelGap {
    pub id: GapId,
    pub subject: LevelSubject,
    pub span: SourceSpan,
    pub reason: String,
}
#[derive(Clone, Debug)]
pub struct RecursiveRound {
    pub section: usize,
    pub round: u8,
    pub summaries: Vec<(SymbolId, SourceLevel)>,
}
#[derive(Clone, Debug, Default)]
pub struct LevelGraph {
    pub expressions: Vec<SourceLevel>,
    pub definitions: Vec<SourceLevel>,
    pub known_level_facts: Vec<KnownLevelFacts>,
    pub diagnostics: Vec<LevelDiagnostic>,
    pub gaps: Vec<LevelGap>,
    pub internal_faults: Vec<String>,
    pub expression_correct: Vec<bool>,
    pub definition_correct: Vec<bool>,
    pub recursive_rounds: Vec<RecursiveRound>,
    pub pending_instances: Vec<PendingLevelObligation>,
    pub module_levels: BTreeMap<super::source::ModuleId, ModuleLevelFacts>,
    pub instance_levels: BTreeMap<InstanceId, InstanceLevelResult>,
    pub obligation_gaps: Vec<ObligationGap>,
    pub instance_bodies: BTreeMap<SymbolId, SourceLevel>,
    pub instance_body_facts: BTreeMap<SymbolId, LevelSummary>,
}
impl LevelGraph {
    pub fn produce(source: &SourceGraph, scope: &ScopeGraph) -> Self {
        Self::produce_stage(source, scope, false)
    }
    pub fn produce_obligations(source: &SourceGraph, scope: &ScopeGraph) -> Self {
        Self::produce_stage(source, scope, true)
    }
    fn produce_stage(source: &SourceGraph, scope: &ScopeGraph, compose_instances: bool) -> Self {
        let mut pass = LevelPass {
            source,
            scope,
            out: Self::default(),
            expressions: vec![None; scope.expressions.len()],
            definitions: vec![None; scope.symbols.len()],
            active_definitions: BTreeSet::new(),
            active_sections: BTreeSet::new(),
            complete_sections: BTreeSet::new(),
            at_context: Vec::new(),
            diagnostic_span: None,
            compose_instances,
            active_modules: BTreeSet::new(),
            active_instances: BTreeSet::new(),
            next_gap: scope.gaps.len(),
            copies: Default::default(),
            sections: Default::default(),
        };
        super::cost::visit(scope.instance_copies.len() + scope.symbols.len());
        for (index, copy) in scope.instance_copies.iter().enumerate() {
            pass.copies.entry(copy.copy).or_insert(index);
        }
        for symbol in &scope.symbols {
            if let Some(section) = symbol.recursive_section
                && !pass.copies.contains_key(&symbol.id)
            {
                pass.sections.entry(section).or_default().push(symbol.id);
            }
        }
        pass.out.expression_correct = vec![true; scope.expressions.len()];
        pass.out.definition_correct = vec![true; scope.symbols.len()];
        if !compose_instances {
            pass.out.pending_instances = scope
                .checked_instances
                .iter()
                .flat_map(|i| i.pending_levels.clone())
                .collect();
        }
        if compose_instances {
            for symbol in &scope.symbols {
                if let Some(section) = symbol.recursive_section
                    && !pass.complete_sections.contains(&section)
                    && !pass.is_copy(symbol.id)
                {
                    pass.section(section);
                }
            }
            pass.reset_instance_summaries();
            for module in &scope.modules {
                pass.module_level(module.id);
            }
            for instance in &scope.checked_instances {
                pass.instance_level(instance.id);
            }
        }
        for symbol in &scope.symbols {
            pass.definition(symbol.id);
        }
        for expr in &scope.expressions {
            pass.expression(expr.id);
        }
        for statement in &scope.statements {
            if statement.assumption
                && let Some(expr) = statement.expression
                && let Some(s) = pass.expression(expr).exact()
                && s.level != Level::Constant
            {
                pass.diagnostic(LevelRule::L13, format!("Level error: assumptions must be level 0 (Constant), \nbut this one has level {}.", s.level), &statement.span);
            }
        }
        pass.out.expressions = pass.expressions.into_iter().map(Option::unwrap).collect();
        pass.out.definitions = pass.definitions.into_iter().map(Option::unwrap).collect();
        for (index, level) in pass.out.expressions.iter().enumerate() {
            if let SourceLevel::Exact(summary) = level {
                pass.out.known_level_facts.push(KnownLevelFacts {
                    subject: LevelSubject::Expression(ExprId(index)),
                    summary: summary.clone(),
                    span: scope.expressions[index].span.clone(),
                    derivation: "L1-L6/L12 expression algebra",
                });
            }
        }
        for (index, level) in pass.out.definitions.iter().enumerate() {
            if let SourceLevel::Exact(summary) = level {
                pass.out.known_level_facts.push(KnownLevelFacts {
                    subject: LevelSubject::Definition(SymbolId(index)),
                    summary: summary.clone(),
                    span: scope.symbols[index].original.span.clone(),
                    derivation: "L3/L14 definition signature",
                });
            }
        }
        pass.out.gate_diagnostics(source, scope);
        if source.diagnostics.is_empty() && scope.errors().next().is_none() {
            pass.out.audit_flags();
        }
        pass.out
    }
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty() || !self.internal_faults.is_empty()
    }
    pub(super) fn audit_flags(&mut self) {
        if self.diagnostics.is_empty()
            && (self.expression_correct.contains(&false)
                || self.definition_correct.contains(&false))
        {
            self.internal_faults
                .push("A false level-correctness flag has no diagnostic.".into());
        }
    }
}
pub(super) struct LevelPass<'a> {
    pub source: &'a SourceGraph,
    pub scope: &'a ScopeGraph,
    pub out: LevelGraph,
    pub expressions: Vec<Option<SourceLevel>>,
    pub definitions: Vec<Option<SourceLevel>>,
    pub active_definitions: BTreeSet<SymbolId>,
    pub active_sections: BTreeSet<usize>,
    pub complete_sections: BTreeSet<usize>,
    pub at_context: Vec<Option<LevelSummary>>,
    pub diagnostic_span: Option<SourceSpan>,
    pub compose_instances: bool,
    pub active_modules: BTreeSet<super::source::ModuleId>,
    pub active_instances: BTreeSet<InstanceId>,
    pub next_gap: usize,
    pub copies: std::collections::BTreeMap<SymbolId, usize>,
    pub sections: std::collections::BTreeMap<usize, Vec<SymbolId>>,
}
impl LevelPass<'_> {
    pub(super) fn is_copy(&self, id: SymbolId) -> bool {
        super::cost::visit(1);
        self.copies.contains_key(&id)
    }
    pub(super) fn diagnostic(&mut self, rule: LevelRule, message: String, span: &SourceSpan) {
        if !self
            .out
            .diagnostics
            .iter()
            .any(|d| d.rule == rule && d.message == message && d.span == *span)
        {
            self.out.diagnostics.push(LevelDiagnostic {
                severity: Severity::Error,
                rule,
                message,
                span: span.clone(),
                kept: None,
                ignored: None,
                path: self
                    .source
                    .modules
                    .iter()
                    .find(|m| m.raw.file.as_str() == span.at.file.as_ref())
                    .map(|m| vec![m.id])
                    .unwrap_or_default(),
            });
        }
    }
    pub(super) fn gap(
        &mut self,
        subject: LevelSubject,
        span: &SourceSpan,
        reason: &str,
    ) -> SourceLevel {
        if let Some(gap) = self
            .out
            .gaps
            .iter()
            .find(|g| g.subject == subject && g.reason == reason)
        {
            return SourceLevel::RetainedGap(gap.id);
        }
        let id = GapId(self.next_gap);
        self.next_gap += 1;
        self.out.gaps.push(LevelGap {
            id,
            subject,
            span: span.clone(),
            reason: reason.into(),
        });
        SourceLevel::RetainedGap(id)
    }
    pub(super) fn definition(&mut self, id: SymbolId) -> SourceLevel {
        crate::stack::maybe_grow(|| self.definition_inner(id))
    }
    fn definition_inner(&mut self, id: SymbolId) -> SourceLevel {
        if let Some(level) = &self.definitions[id.0] {
            return level.clone();
        }
        let symbol = self.scope.symbol(id).clone();
        if let Some(section) = symbol.recursive_section
            && !self.active_sections.contains(&section)
            && !self.complete_sections.contains(&section)
            && !self.is_copy(id)
        {
            self.section(section);
            if let Some(level) = &self.definitions[id.0] {
                return level.clone();
            }
        }
        let result = if self.compose_instances && self.is_copy(id) {
            self.copied_definition(id)
        } else if self.is_copy(id) {
            self.gap(
                LevelSubject::Definition(id),
                &symbol.binding_span,
                "L7-L11 instance signature composition is pending.",
            )
        } else if !self.active_definitions.insert(id) {
            self.gap(
                LevelSubject::Definition(id),
                &symbol.original.span,
                "Unseeded recursive dependency.",
            )
        } else {
            let result = if let Some(body) = symbol.body {
                let value = self.expression(body);
                self.out.definition_correct[id.0] = self.out.expression_correct[body.0];
                match value {
                    SourceLevel::Exact(s) => {
                        SourceLevel::Exact(self.abstract_definition(s, &symbol.formals))
                    }
                    gap => {
                        if self.compose_instances {
                            let known = self
                                .out
                                .known_level_facts
                                .iter()
                                .rev()
                                .find(|f| f.subject == LevelSubject::Expression(body))
                                .map(|f| f.summary.clone());
                            if let Some(known) = known {
                                let summary = self.abstract_definition(known, &symbol.formals);
                                self.out.known_level_facts.push(KnownLevelFacts {
                                    subject: LevelSubject::Definition(id),
                                    summary,
                                    span: symbol.original.span.clone(),
                                    derivation: "L3 abstraction of independently proved body facts",
                                });
                            }
                        }
                        gap
                    }
                }
            } else if let Some(level) = symbol.declared_level {
                let mut s = LevelSummary::constant();
                s.level = if level == DeclaredLevel::State {
                    Level::State
                } else {
                    Level::Constant
                };
                if symbol.kind != SymbolKind::Variable {
                    s.contributing.insert(id);
                    s.all_parameters.insert(id);
                }
                SourceLevel::Exact(s)
            } else {
                self.gap(
                    LevelSubject::Definition(id),
                    &symbol.original.span,
                    "Symbol has no checked expression body.",
                )
            };
            self.active_definitions.remove(&id);
            result
        };
        self.definitions[id.0] = Some(result.clone());
        result
    }
    pub(super) fn ceiling(&mut self, id: ExprId, name: &str, position: usize) {
        self.out.expression_correct[id.0] = false;
        let span = self
            .diagnostic_span
            .clone()
            .unwrap_or_else(|| self.scope.expressions[id.0].span.clone());
        self.diagnostic(LevelRule::L2, format!("Level error in applying operator {name}:\nThe level of argument {} exceeds the maximum level allowed by the operator.", position + 1), &span);
    }
    pub(super) fn abstract_definition(
        &self,
        summary: LevelSummary,
        formals: &[SymbolId],
    ) -> LevelSummary {
        let mut summary = summary.definition(formals);
        for operator in formals {
            for argument in 0..self.scope.symbol(*operator).arity {
                summary
                    .parameter_minima
                    .entry(ParameterPosition {
                        operator: *operator,
                        argument,
                    })
                    .or_insert(Level::Constant);
            }
        }
        summary
    }
}
