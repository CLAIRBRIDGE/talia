use super::{
    graph::*,
    instance_levels::ModuleLevelFacts,
    levels::LevelPass,
    signatures::*,
    source::{DependencyKind, EdgeResolution, ModuleId},
};

impl LevelPass<'_> {
    pub(super) fn module_level(&mut self, id: ModuleId) -> ModuleLevelFacts {
        crate::stack::maybe_grow(|| self.module_level_inner(id))
    }
    fn module_level_inner(&mut self, id: ModuleId) -> ModuleLevelFacts {
        if let Some(facts) = self.out.module_levels.get(&id) {
            return facts.clone();
        }
        let module = self.scope.module(id).unwrap().clone();
        let span = self.source.module(id).raw.modules[0].span.clone();
        if !self.active_modules.insert(id) {
            let gap = self.obligation_gap(&span, "Cyclic module-level context.", Vec::new());
            return ModuleLevelFacts {
                constancy: ModuleConstancy::RetainedGap(gap),
                known: LevelSummary::constant(),
                gaps: vec![gap],
                correct: true,
            };
        }
        let mut known = LevelSummary::constant();
        let mut gaps = Vec::new();
        let mut nonconstant = false;
        let mut correct = true;
        for (_, symbol) in self.scope.context(module.context).entries.clone() {
            let record = self.scope.symbol(symbol).clone();
            match record.kind {
                SymbolKind::Variable => nonconstant = true,
                SymbolKind::Constant => {
                    known.contributing.insert(symbol);
                    known.all_parameters.insert(symbol);
                }
                SymbolKind::Operator => {
                    match self.definition(symbol) {
                        SourceLevel::Exact(s) => {
                            nonconstant |= s.level > Level::Constant;
                            let mut outward = s.clone();
                            outward.links.retain(|l| {
                                !record.formals.contains(&l.position.operator)
                                    && !record.formals.contains(&l.parameter)
                            });
                            known.constraints(&outward);
                        }
                        SourceLevel::RetainedGap(g) => {
                            gaps.push(g);
                            if let Some(fact) = self
                                .out
                                .known_level_facts
                                .iter()
                                .rev()
                                .find(|f| f.subject == LevelSubject::Definition(symbol))
                            {
                                nonconstant |= fact.summary.level > Level::Constant;
                                let mut outward = fact.summary.clone();
                                outward.links.retain(|l| {
                                    !record.formals.contains(&l.position.operator)
                                        && !record.formals.contains(&l.parameter)
                                });
                                known.constraints(&outward);
                            }
                        }
                    }
                    correct &= self.out.definition_correct[symbol.0];
                }
                _ => {}
            }
        }
        let mut statements = module.statements.clone();
        let mut instances: Vec<_> = module
            .instances
            .iter()
            .copied()
            .filter(|i| {
                module
                    .units
                    .iter()
                    .any(|unit| unit.span == self.scope.instances[i.0].span)
            })
            .collect();
        let mut pending = vec![id];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(owner) = pending.pop() {
            if !seen.insert(owner) {
                continue;
            }
            for edge in self
                .source
                .edges
                .iter()
                .filter(|e| e.owner == owner && e.kind == DependencyKind::Extends)
            {
                if let EdgeResolution::Module(target) = edge.resolution {
                    pending.push(target);
                    if let Some(extendee) = self.scope.module(target) {
                        for instance in &extendee.instances {
                            if !instances.contains(instance)
                                && extendee
                                    .units
                                    .iter()
                                    .any(|unit| unit.span == self.scope.instances[instance.0].span)
                            {
                                instances.push(*instance);
                            }
                        }
                        for statement in &extendee.statements {
                            if !statements.contains(statement) {
                                statements.push(*statement);
                            }
                        }
                    }
                }
            }
        }
        for statement in &statements {
            let statement = self.scope.statements[statement.0].clone();
            if let Some(expr) = statement.expression {
                match self.expression(expr) {
                    SourceLevel::Exact(s) => {
                        if !statement.assumption {
                            nonconstant |= s.level > Level::Constant;
                        }
                        known.constraints(&s);
                    }
                    SourceLevel::RetainedGap(g) => gaps.push(g),
                }
                correct &= self.out.expression_correct[expr.0];
            } else if let Coverage::RetainedGap(g) = statement.coverage {
                gaps.push(g);
            }
        }
        for instance in &instances {
            if self
                .scope
                .checked_instances
                .iter()
                .any(|i| i.id == *instance)
            {
                let facts = self.instance_level(*instance);
                known.constraints(&facts.known);
                gaps.extend(&facts.gaps);
                correct &= facts.correct;
            } else if let Coverage::RetainedGap(g) = self.scope.instances[instance.0].coverage {
                gaps.push(g);
            }
        }
        for gap in &self.scope.gaps {
            if gap.rule != ScopeRule::InstanceBoundary
                && gap.span.at.file == span.at.file
                && span.bytes.start <= gap.span.bytes.start
                && gap.span.bytes.end <= span.bytes.end
            {
                gaps.push(gap.id);
            }
        }
        gaps.sort();
        gaps.dedup();
        let constancy = if nonconstant {
            ModuleConstancy::Nonconstant
        } else if gaps.is_empty() {
            ModuleConstancy::Constant
        } else {
            ModuleConstancy::RetainedGap(self.obligation_gap(
                &span,
                "Original module context has unknown constancy premises.",
                gaps.clone(),
            ))
        };
        if nonconstant {
            for (_, s) in &self.scope.context(module.context).entries {
                if self.scope.symbol(*s).kind == SymbolKind::Constant {
                    known.bound(*s, Level::Constant);
                }
            }
        }
        let result = ModuleLevelFacts {
            constancy,
            known,
            gaps,
            correct,
        };
        self.active_modules.remove(&id);
        self.out.module_levels.insert(id, result.clone());
        result
    }
}
