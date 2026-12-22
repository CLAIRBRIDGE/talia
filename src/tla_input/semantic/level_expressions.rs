use super::{
    graph::*,
    level_calls::{CallSignature, Operand},
    levels::{LevelPass, LevelRule},
    signatures::*,
};
use crate::tla_input::ast::{Kind, Pattern};

impl LevelPass<'_> {
    pub(super) fn expression(&mut self, id: ExprId) -> SourceLevel {
        crate::stack::maybe_grow(|| self.expression_inner(id))
    }
    fn expression_inner(&mut self, id: ExprId) -> SourceLevel {
        if let Some(level) = &self.expressions[id.0] {
            return level.clone();
        }
        let e = self.scope.expressions[id.0].clone();
        let result = self.expression_value(id);
        self.out
            .known_level_facts
            .retain(|f| f.subject != LevelSubject::Expression(id));
        let result = match e.coverage {
            Coverage::Exact => result,
            Coverage::RetainedGap(gap) => {
                if let SourceLevel::Exact(summary) = result {
                    self.out.known_level_facts.push(KnownLevelFacts { subject: LevelSubject::Expression(id), summary,
                        span: e.span, derivation: "Independent constructor facts; lexical coverage remains retained" });
                }
                SourceLevel::RetainedGap(gap)
            }
        };
        self.expressions[id.0] = Some(result.clone());
        result
    }
    fn expression_value(&mut self, id: ExprId) -> SourceLevel {
        let e = self.scope.expressions[id.0].clone();
        if matches!(e.syntax.as_ref().map(|s| &s.kind), Some(Kind::At)) {
            return self
                .at_context
                .last()
                .cloned()
                .flatten()
                .map(SourceLevel::Exact)
                .unwrap_or_else(|| {
                    self.gap(
                        LevelSubject::Expression(id),
                        &e.span,
                        "EXCEPT @ has no preceding-component context.",
                    )
                });
        }
        if matches!(e.syntax.as_ref().map(|s| &s.kind), Some(Kind::Except(..))) {
            return self.except(id);
        }
        let children: Vec<_> = e.children.iter().map(|c| self.operand(*c)).collect();
        self.out.expression_correct[id.0] &=
            e.children.iter().all(|c| self.out.expression_correct[c.0]);
        let Some(operands) = children.into_iter().collect::<Option<Vec<_>>>() else {
            return self.gap(
                LevelSubject::Expression(id),
                &e.span,
                "A child signature is pending.",
            );
        };
        if e.constructor == "Label" || e.constructor == "LAMBDA" {
            return operands
                .last()
                .map(|s| SourceLevel::Exact(s.summary.clone()))
                .unwrap_or_else(|| {
                    self.gap(
                        LevelSubject::Expression(id),
                        &e.span,
                        "Wrapper body is unavailable.",
                    )
                });
        }
        if e.constructor == "LET" {
            let Some(last) = operands.last() else {
                return self.gap(
                    LevelSubject::Expression(id),
                    &e.span,
                    "LET IN body is unavailable.",
                );
            };
            let mut out = last.summary.clone();
            out.non_leibniz.clear();
            for body in e.children.iter().take(e.children.len() - 1) {
                if let Some(symbol) = self.scope.symbols.iter().find(|s| s.body == Some(*body)) {
                    let formals = symbol.formals.clone();
                    if let Some(summary) = self.definition(symbol.id).exact() {
                        let mut summary = summary.clone();
                        summary.links.retain(|l| {
                            !formals.contains(&l.position.operator)
                                && !formals.contains(&l.parameter)
                        });
                        out.constraints(&summary);
                    }
                }
            }
            let instances: Vec<_> = self
                .scope
                .checked_instances
                .iter()
                .filter(|i| {
                    self.scope.context(i.insertion_scope).parent == Some(e.scope)
                        && i.span.at.file == e.span.at.file
                        && e.span.bytes.contains(&i.span.bytes.start)
                })
                .map(|i| i.id)
                .collect();
            if self.compose_instances {
                let mut gaps = Vec::new();
                for instance in instances {
                    let facts = self.instance_level(instance);
                    out.constraints(&facts.known);
                    gaps.extend(facts.gaps);
                }
                if !gaps.is_empty() {
                    return SourceLevel::RetainedGap(self.obligation_gap(
                        &e.span,
                        "LET instance constraints retain unknown premises.",
                        gaps,
                    ));
                }
            } else if !instances.is_empty() {
                return self.gap(
                    LevelSubject::Expression(id),
                    &e.span,
                    "LET instance constraints await L7-L11.",
                );
            }
            return SourceLevel::Exact(out);
        }
        if matches!(
            e.syntax.as_ref().map(|s| &s.kind),
            Some(Kind::Num(_) | Kind::Str(_))
        ) {
            return SourceLevel::Exact(LevelSummary::constant());
        }
        if let Some(OccurrenceBinding::SelectorView { selected, .. }) = e.occurrence {
            return self.expression(selected);
        }
        let Some(OccurrenceBinding::Bound(callee)) = e.occurrence else {
            return self.gap(
                LevelSubject::Expression(id),
                &e.span,
                "Operator or syntax signature is unresolved.",
            );
        };
        if let ResolvedCallee::Source(symbol) = callee {
            let s = self.scope.symbol(symbol);
            if s.body.is_none() && s.kind != SymbolKind::Instance {
                return self
                    .declared_call(symbol, &operands)
                    .map(SourceLevel::Exact)
                    .unwrap_or_else(|| {
                        self.gap(
                            LevelSubject::Expression(id),
                            &e.span,
                            "Declared operator level is unresolved.",
                        )
                    });
            }
            if s.arity > 0 && e.children.is_empty() {
                return self.definition(symbol);
            }
        }
        if let ResolvedCallee::Language(language) = callee {
            let arity = super::language::arity(language);
            if e.children.is_empty()
                && arity > 0
                && arity != usize::MAX
                && let Some(signature) = self.signature(callee, arity)
            {
                return SourceLevel::Exact(signature.summary);
            }
        }
        let range_count = if !e.binders.is_empty() && e.constructor != "TemporalQuantifier" {
            e.children.len().saturating_sub(1)
        } else {
            0
        };
        let mut args = operands[range_count..].to_vec();
        if matches!(e.syntax.as_ref().map(|s| &s.kind), Some(Kind::Apply(..))) && args.len() > 2 {
            let tuple = self.synthetic(id, "$Tuple", &args[1..], Level::Action);
            args = vec![
                args[0].clone(),
                Operand {
                    summary: tuple,
                    signature: None,
                    parameter: None,
                    correct: args[1..].iter().all(|a| a.correct),
                },
            ];
        }
        let Some(sig) = self.signature(callee, args.len()) else {
            return self.gap(
                LevelSubject::Expression(id),
                &e.span,
                "A source operator signature awaits instance composition.",
            );
        };
        let mut out = self.apply(id, &sig, &args);
        for (index, range) in operands[..range_count].iter().enumerate() {
            if range.summary.level > Level::Action {
                if range.correct {
                    self.out.expression_correct[id.0] = false;
                    let name = self.range_name(id, index);
                    self.diagnostic(LevelRule::L2, format!("Level error in applying operator {}:\nThe level of the range for the bounded variable {name} \nexceeds the maximum level allowed by the operator.", sig.name), &e.span);
                }
                self.out.expression_correct[id.0] = false;
            }
            out.merge(&range.summary);
        }
        self.shapes(id, &sig.name, &args, &operands[..range_count], &mut out);
        out.hide(&e.binders);
        SourceLevel::Exact(out)
    }
    fn range_name(&self, id: ExprId, index: usize) -> String {
        let e = &self.scope.expressions[id.0];
        let binders = e.syntax.as_ref().and_then(|s| match &s.kind {
            Kind::Quant(_, bs, _) | Kind::FnCons(bs, _) | Kind::SetMap(_, bs) => {
                Some(bs.as_slice())
            }
            Kind::Choose(b, _) | Kind::SetFilter(b, _) => Some(std::slice::from_ref(b.as_ref())),
            _ => None,
        });
        if let Some(bs) = binders {
            let domain = &self.scope.expressions[e.children[index].0];
            if let Some(b) = bs.iter().find(|b| {
                b.domain
                    .as_ref()
                    .is_some_and(|d| domain.syntax.as_ref().is_some_and(|s| s.at == d.at))
            }) {
                let name = match &b.pattern {
                    Pattern::Name(n) => n,
                    Pattern::Tuple(ns) => &ns[0],
                };
                if let Some(symbol) = e
                    .binders
                    .iter()
                    .find(|id| self.scope.symbol(**id).name == *name)
                {
                    return self.range_location(*symbol);
                }
            }
        }
        e.binders
            .get(index)
            .map(|s| self.range_location(*s))
            .unwrap_or_else(|| "?".into())
    }
    fn range_location(&self, id: SymbolId) -> String {
        let s = self.scope.symbol(id);
        let module = self.source.module(s.owner);
        let span = &s.name_span;
        let before = &module.raw.text[..span.bytes.end];
        let line = before.bytes().filter(|b| *b == b'\n').count() + 1;
        let column = crate::tla_input::raw::parser_column(&module.raw.text, span.bytes.end) - 1;
        format!(
            "line {}, col {} to line {line}, col {column} of module {}",
            span.at.line, span.at.col, module.name
        )
    }
    pub(super) fn synthetic(
        &mut self,
        id: ExprId,
        name: &str,
        args: &[Operand],
        ceiling: Level,
    ) -> LevelSummary {
        self.apply(
            id,
            &CallSignature {
                name: name.into(),
                summary: LevelSummary::constant(),
                formals: Vec::new(),
                ceilings: vec![ceiling; args.len()],
                weights: vec![true; args.len()],
                leibniz: vec![true; args.len()],
                correct: true,
            },
            args,
        )
    }
}
