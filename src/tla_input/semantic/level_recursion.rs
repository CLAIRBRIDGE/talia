use super::{
    graph::*,
    levels::{LevelPass, LevelRule, RecursiveRound},
    signatures::*,
};

impl LevelPass<'_> {
    pub(super) fn section(&mut self, section: usize) {
        let mut members = self.sections.get(&section).cloned().unwrap_or_default();
        super::cost::visit(1 + members.len());
        members.sort_by_key(|id| self.scope.symbol(*id).recursive_section_order);
        self.active_sections.insert(section);
        for id in &members {
            let symbol = self.scope.symbol(*id);
            if symbol.recursive {
                let mut summary = LevelSummary::constant();
                for p in &symbol.formals {
                    summary.maxima.insert(*p, Level::Action);
                    summary.weights.insert(*p, true);
                    summary.leibniz.insert(*p, true);
                }
                self.definitions[id.0] = Some(SourceLevel::Exact(summary));
            }
        }
        if self.compose_instances {
            self.reset_instance_summaries();
        }
        self.expressions.fill(None);
        for id in &members {
            self.section_definition(*id);
        }
        self.record_round(section, 1, &members);
        let mut union = LevelSummary::constant();
        let mut pending = None;
        for id in &members {
            let symbol = self.scope.symbol(*id).clone();
            if !symbol.recursive {
                continue;
            }
            match self.definitions[id.0].clone().unwrap() {
                SourceLevel::Exact(summary) => {
                    for (i, p) in symbol.formals.iter().enumerate() {
                        if summary.maxima.get(p).is_some_and(|l| *l < Level::Action) {
                            self.diagnostic(
                                LevelRule::L14,
                                format!(
                                    "Argument {} of recursive operator {} is primed",
                                    i + 1,
                                    symbol.name
                                ),
                                &symbol.original.span,
                            );
                        }
                    }
                    let summary = self.definitions[id.0].as_ref().unwrap().exact().unwrap();
                    union.level = union.level.max(summary.level);
                    union.contributing.extend(&summary.contributing);
                    union.all_parameters.extend(&summary.all_parameters);
                }
                SourceLevel::RetainedGap(gap) => pending = Some(gap),
            }
        }
        for id in &members {
            if let Some(gap) = pending {
                self.definitions[id.0] = Some(SourceLevel::RetainedGap(gap));
            } else if let Some(SourceLevel::Exact(s)) = &mut self.definitions[id.0] {
                s.level = s.level.max(union.level);
                s.contributing.extend(&union.contributing);
                s.all_parameters.extend(&union.all_parameters);
            }
        }
        if self.compose_instances {
            self.reset_instance_summaries();
        }
        self.expressions.fill(None);
        for id in &members {
            if self.scope.symbol(*id).recursive_recheck {
                self.section_definition(*id);
            }
        }
        self.record_round(section, 2, &members);
        self.active_sections.remove(&section);
        self.complete_sections.insert(section);
    }
    fn section_definition(&mut self, id: SymbolId) {
        let symbol = self.scope.symbol(id).clone();
        let Some(body) = symbol.body else {
            self.definitions[id.0] = Some(self.gap(
                LevelSubject::Definition(id),
                &symbol.original.span,
                "Recursive body is unavailable.",
            ));
            return;
        };
        let old = self.definitions[id.0].clone();
        let level = self.expression(body);
        self.out.definition_correct[id.0] = self.out.expression_correct[body.0];
        let level = match level {
            SourceLevel::Exact(s) => {
                let mut s = self.abstract_definition(s, &symbol.formals);
                if let Some(SourceLevel::Exact(previous)) = old {
                    s.level = s.level.max(previous.level);
                    s.contributing.extend(previous.contributing);
                    s.all_parameters.extend(previous.all_parameters);
                    s.non_leibniz.extend(previous.non_leibniz);
                    for (p, value) in previous.maxima {
                        s.maxima
                            .entry(p)
                            .and_modify(|l| *l = (*l).min(value))
                            .or_insert(value);
                    }
                    for (p, value) in previous.weights {
                        s.weights
                            .entry(p)
                            .and_modify(|v| *v |= value)
                            .or_insert(value);
                    }
                    for (p, value) in previous.leibniz {
                        s.leibniz
                            .entry(p)
                            .and_modify(|v| *v &= value)
                            .or_insert(value);
                    }
                }
                s.non_leibniz_positions = symbol
                    .formals
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| (!s.leibniz.get(p).copied().unwrap_or(true)).then_some(i))
                    .collect();
                SourceLevel::Exact(s)
            }
            gap => gap,
        };
        self.definitions[id.0] = Some(level);
    }
    fn record_round(&mut self, section: usize, round: u8, members: &[SymbolId]) {
        self.out.recursive_rounds.push(RecursiveRound {
            section,
            round,
            summaries: members
                .iter()
                .filter_map(|id| self.definitions[id.0].clone().map(|s| (*id, s)))
                .collect(),
        });
    }
}
