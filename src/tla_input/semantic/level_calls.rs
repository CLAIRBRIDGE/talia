use super::{
    graph::*,
    level_language,
    levels::{LevelPass, LevelRule},
    signatures::*,
};

#[derive(Clone)]
pub(super) struct CallSignature {
    pub name: String,
    pub summary: LevelSummary,
    pub formals: Vec<SymbolId>,
    pub ceilings: Vec<Level>,
    pub weights: Vec<bool>,
    pub leibniz: Vec<bool>,
    pub correct: bool,
}
#[derive(Clone)]
pub(super) struct Operand {
    pub summary: LevelSummary,
    pub signature: Option<CallSignature>,
    pub parameter: Option<SymbolId>,
    pub correct: bool,
}
impl LevelPass<'_> {
    pub(super) fn signature(
        &mut self,
        callee: ResolvedCallee,
        arity: usize,
    ) -> Option<CallSignature> {
        match callee {
            ResolvedCallee::Language(id) => {
                let s = level_language::signature(id, arity);
                let mut summary = LevelSummary::constant();
                summary.level = s.base;
                summary.non_leibniz_positions = s
                    .weights
                    .iter()
                    .enumerate()
                    .filter_map(|(i, weight)| (!*weight).then_some(i))
                    .collect();
                Some(CallSignature {
                    name: s.name.into(),
                    summary,
                    formals: Vec::new(),
                    ceilings: s.ceilings,
                    leibniz: s.weights.clone(),
                    weights: s.weights,
                    correct: true,
                })
            }
            ResolvedCallee::Source(id) => {
                let symbol = self.scope.symbol(id);
                symbol.body?;
                let formals = symbol.formals.clone();
                let name = symbol.name.clone();
                let summary = self.definition(id).exact()?.clone();
                Some(CallSignature {
                    name,
                    ceilings: formals
                        .iter()
                        .map(|p| summary.maxima.get(p).copied().unwrap_or(Level::Temporal))
                        .collect(),
                    weights: formals
                        .iter()
                        .map(|p| summary.weights.get(p).copied().unwrap_or(false))
                        .collect(),
                    leibniz: formals
                        .iter()
                        .map(|p| summary.leibniz.get(p).copied().unwrap_or(true))
                        .collect(),
                    summary,
                    formals,
                    correct: self.out.definition_correct[id.0],
                })
            }
        }
    }
    pub(super) fn operand(&mut self, id: ExprId) -> Option<Operand> {
        let summary = self.expression(id).exact()?.clone();
        let e = self.scope.expressions[id.0].clone();
        let mut parameter = None;
        let signature = if e.constructor == "LAMBDA" {
            let formals = e.binders.clone();
            let body = self.abstract_definition(summary.clone(), &formals);
            Some(CallSignature {
                name: "LAMBDA".into(),
                ceilings: formals.iter().map(|p| body.maxima[p]).collect(),
                weights: formals.iter().map(|p| body.weights[p]).collect(),
                leibniz: formals.iter().map(|p| body.leibniz[p]).collect(),
                summary: body,
                formals,
                correct: self.out.expression_correct[id.0],
            })
        } else if e.children.is_empty() {
            match e.occurrence {
                Some(OccurrenceBinding::Bound(callee)) => {
                    let arity = match callee {
                        ResolvedCallee::Language(l) => super::language::arity(l),
                        ResolvedCallee::Source(s) => {
                            if self.scope.symbol(s).arity > 0 && self.scope.symbol(s).body.is_none()
                            {
                                parameter = Some(s);
                            }
                            self.scope.symbol(s).arity
                        }
                    };
                    if arity > 0 && arity != usize::MAX {
                        self.signature(callee, arity)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        } else {
            None
        };
        let summary = signature.as_ref().map_or(summary, |s| s.summary.clone());
        Some(Operand {
            summary,
            signature,
            parameter,
            correct: self.out.expression_correct[id.0],
        })
    }
    pub(super) fn declared_call(
        &mut self,
        operator: SymbolId,
        operands: &[Operand],
    ) -> Option<LevelSummary> {
        let mut out = self.definition(operator).exact()?.clone();
        out.contributing.insert(operator);
        out.all_parameters.insert(operator);
        for (argument, arg) in operands.iter().enumerate() {
            out.merge(&arg.summary);
            let position = ParameterPosition { operator, argument };
            out.minimum(position, arg.summary.level);
            out.links
                .extend(arg.summary.contributing.iter().map(|p| ParameterLink {
                    position,
                    parameter: *p,
                }));
        }
        Some(out)
    }
    pub(super) fn apply(
        &mut self,
        id: ExprId,
        sig: &CallSignature,
        operands: &[Operand],
    ) -> LevelSummary {
        self.out.expression_correct[id.0] &= operands.iter().all(|a| a.correct);
        let mut out = sig.summary.clone();
        out.weights.clear();
        out.maxima.clear();
        out.leibniz.clear();
        out.non_leibniz_positions.clear();
        out.parameter_minima.clear();
        out.parameter_links.clear();
        out.links.clear();
        for (i, arg) in operands.iter().enumerate() {
            let ceiling = sig.ceilings.get(i).copied().unwrap_or(Level::Temporal);
            if arg.summary.level > ceiling {
                if sig.correct && arg.correct {
                    self.ceiling(id, &sig.name, i);
                }
                self.out.expression_correct[id.0] = false;
            }
            if sig.weights.get(i).copied().unwrap_or(false) {
                out.level = out.level.max(arg.summary.level);
                out.contributing.extend(&arg.summary.contributing);
            }
            out.all_parameters.extend(&arg.summary.all_parameters);
            out.non_leibniz.extend(&arg.summary.non_leibniz);
            if !sig.leibniz.get(i).copied().unwrap_or(true) {
                out.non_leibniz.extend(&arg.summary.all_parameters);
            }
            out.constraints(&arg.summary);
            for p in &arg.summary.contributing {
                out.bound(*p, ceiling);
            }
        }
        for (position, required) in sig
            .summary
            .parameter_minima
            .iter()
            .chain(&sig.summary.minima)
        {
            let actual = sig
                .formals
                .iter()
                .position(|p| *p == position.operator)
                .and_then(|i| operands.get(i));
            if let Some(actual) = actual {
                if let Some(operator) = &actual.signature {
                    if operator
                        .ceilings
                        .get(position.argument)
                        .is_some_and(|max| max < required)
                    {
                        self.out.expression_correct[id.0] = false;
                        if sig.correct && actual.correct {
                            let index = sig
                                .formals
                                .iter()
                                .position(|p| *p == position.operator)
                                .unwrap();
                            self.diagnostic(LevelRule::L4, format!("Level error in applying operator {}:\nThe permitted level of argument {} of the operator argument {} \nmust be at least {}.", sig.name, position.argument + 1, index + 1, required), &self.scope.expressions[id.0].span);
                        }
                    }
                } else if let Some(operator) = actual.parameter {
                    out.minimum(
                        ParameterPosition {
                            operator,
                            argument: position.argument,
                        },
                        *required,
                    );
                }
            } else {
                out.minimum(*position, *required);
            }
        }
        for link in &sig.summary.parameter_links {
            let op_actual = sig
                .formals
                .iter()
                .position(|p| *p == link.position.operator)
                .and_then(|i| operands.get(i));
            let param_index = sig.formals.iter().position(|p| *p == link.parameter);
            let parameter = param_index
                .and_then(|i| operands.get(i))
                .map(|a| a.summary.clone())
                .unwrap_or_else(|| {
                    let mut s = LevelSummary::constant();
                    s.contributing.insert(link.parameter);
                    s.all_parameters.insert(link.parameter);
                    s
                });
            if let Some(operator) = op_actual.and_then(|a| a.signature.as_ref()) {
                if let Some(ceiling) = operator.ceilings.get(link.position.argument) {
                    if parameter.level > *ceiling {
                        let actual_correct = param_index
                            .and_then(|i| operands.get(i))
                            .is_none_or(|a| a.correct);
                        if operator.correct
                            && actual_correct
                            && let Some(index) = param_index
                        {
                            self.ceiling(id, &sig.name, index);
                        }
                        self.out.expression_correct[id.0] = false;
                    }
                    for p in &parameter.contributing {
                        out.bound(*p, *ceiling);
                    }
                    if !operator
                        .leibniz
                        .get(link.position.argument)
                        .copied()
                        .unwrap_or(true)
                    {
                        out.non_leibniz.extend(&parameter.all_parameters);
                    }
                }
            } else {
                let operator = op_actual
                    .and_then(|a| a.parameter)
                    .unwrap_or(link.position.operator);
                let position = ParameterPosition {
                    operator,
                    argument: link.position.argument,
                };
                out.minimum(position, parameter.level);
                out.links
                    .extend(parameter.contributing.iter().map(|p| ParameterLink {
                        position,
                        parameter: *p,
                    }));
            }
        }
        for link in &sig.summary.links {
            let op_actual = sig
                .formals
                .iter()
                .position(|p| *p == link.position.operator)
                .and_then(|i| operands.get(i));
            let param_actual = sig
                .formals
                .iter()
                .position(|p| *p == link.parameter)
                .and_then(|i| operands.get(i));
            if let Some(actual) = op_actual {
                out.minimum(link.position, actual.summary.level);
                if let Some(operator) = &actual.signature {
                    if let Some(ceiling) = operator.ceilings.get(link.position.argument) {
                        out.bound(link.parameter, *ceiling);
                    }
                } else if let Some(operator) = actual.parameter {
                    out.links.insert(ParameterLink {
                        position: ParameterPosition {
                            operator,
                            argument: link.position.argument,
                        },
                        parameter: link.parameter,
                    });
                }
            } else if let Some(actual) = param_actual {
                out.links
                    .extend(actual.summary.contributing.iter().map(|p| ParameterLink {
                        position: link.position,
                        parameter: *p,
                    }));
            } else {
                out.links.insert(*link);
            }
        }
        out
    }
}
