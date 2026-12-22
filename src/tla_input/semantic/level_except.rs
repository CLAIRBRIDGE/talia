use super::{graph::*, level_calls::Operand, levels::LevelPass, signatures::*};
use crate::tla_input::{
    ast::{Kind, PathStep},
    raw::SourceSpan,
};

impl LevelPass<'_> {
    pub(super) fn except(&mut self, id: ExprId) -> SourceLevel {
        let e = self.scope.expressions[id.0].clone();
        let Some(Kind::Except(_, updates)) = e.syntax.as_ref().map(|s| &s.kind) else {
            unreachable!()
        };
        let base = self.operand(e.children[0]);
        let mut pending = base.is_none();
        let mut reference_index_gap = false;
        let mut preceding = base.as_ref().map(|a| a.summary.clone()).unwrap_or_default();
        let mut args: Vec<_> = base.into_iter().collect();
        let spans = self.except_spans(id);
        let mut cursor = 1;
        for (index, (path, _)) in updates.iter().enumerate() {
            let span = spans.get(index).unwrap_or(&e.span);
            let path_spans = self.path_spans(id, span);
            let value_index = cursor
                + path
                    .iter()
                    .map(|step| match step {
                        PathStep::Index(es) => es.len(),
                        PathStep::Field(_) => 0,
                    })
                    .sum::<usize>();
            let value_span = self.scope.expressions[e.children[value_index].0]
                .span
                .clone();
            let mut steps = Vec::new();
            let mut path_pending = false;
            for (step, item) in path.iter().enumerate() {
                let parts = match item {
                    PathStep::Index(es) => {
                        let parts: Option<Vec<_>> = e.children[cursor..cursor + es.len()]
                            .iter()
                            .map(|c| self.operand(*c))
                            .collect();
                        cursor += es.len();
                        parts
                    }
                    PathStep::Field(_) => Some(vec![Operand {
                        summary: LevelSummary::constant(),
                        signature: None,
                        parameter: None,
                        correct: true,
                    }]),
                };
                if let Some(mut parts) = parts {
                    if parts.len() == 1 {
                        steps.push(parts.remove(0));
                    } else {
                        let tuple_span = if 2 * step < path.len() {
                            path_spans.get(2 * step).cloned()
                        } else if 2 * step == path.len() {
                            self.path_equals(id, span)
                        } else if 2 * step == path.len() + 1 {
                            Some(value_span.clone())
                        } else {
                            None
                        };
                        if let Some(tuple_span) = tuple_span {
                            steps.push(self.synthetic_at(
                                id,
                                "$Tuple",
                                &parts,
                                Level::Action,
                                &tuple_span,
                            ));
                        } else {
                            path_pending = true;
                            reference_index_gap = true;
                        }
                    }
                } else {
                    path_pending = true;
                }
            }
            let mut at = preceding.clone();
            at.non_leibniz.clear();
            self.at_context.push((!pending).then_some(at));
            let value = self.operand(e.children[cursor]);
            self.at_context.pop();
            cursor += 1;
            if let Some(value) = value.filter(|_| !path_pending) {
                let path = self.synthetic_at(id, "$Seq", &steps, Level::Action, span);
                let component =
                    self.synthetic_at(id, "$Pair", &[path, value], Level::Temporal, span);
                preceding.merge(&component.summary);
                args.push(component);
            } else {
                pending = true;
            }
        }
        self.out.expression_correct[id.0] &=
            e.children.iter().all(|c| self.out.expression_correct[c.0]);
        if pending {
            return self.gap(
                LevelSubject::Expression(id),
                &e.span,
                if reference_index_gap {
                    "The reference EXCEPT tuple-location index exceeds the component tree."
                } else {
                    "EXCEPT component signature is pending."
                },
            );
        }
        SourceLevel::Exact(self.synthetic(id, "$Except", &args, Level::Action))
    }
    fn synthetic_at(
        &mut self,
        id: ExprId,
        name: &str,
        args: &[Operand],
        ceiling: Level,
        span: &SourceSpan,
    ) -> Operand {
        let previous_span = self.diagnostic_span.replace(span.clone());
        let previous_correct = self.out.expression_correct[id.0];
        self.out.expression_correct[id.0] = args.iter().all(|a| a.correct);
        let summary = self.synthetic(id, name, args, ceiling);
        let correct = self.out.expression_correct[id.0];
        self.out.expression_correct[id.0] &= previous_correct;
        self.diagnostic_span = previous_span;
        Operand {
            summary,
            signature: None,
            parameter: None,
            correct,
        }
    }
    fn except_spans(&self, id: ExprId) -> Vec<SourceSpan> {
        let e = &self.scope.expressions[id.0];
        let raw = &self.source.module(e.written_module).raw;
        let tokens = raw.index().plain_within(&raw.tokens, &e.span.bytes);
        let mut nesting = 0;
        let mut start = None;
        for (index, token) in tokens.iter().enumerate() {
            if token.token.is_op("[") {
                nesting += 1;
            }
            if token.token.is_op("]") {
                nesting -= 1;
            }
            if nesting == 1 && token.token.is_word("EXCEPT") {
                start = Some(index);
                break;
            }
        }
        let Some(start) = start else {
            return Vec::new();
        };
        let mut spans = Vec::new();
        let mut stack = Vec::new();
        let mut first = None;
        for (index, token) in tokens.iter().enumerate().skip(start + 1) {
            let close = [("(", ")"), ("[", "]"), ("{", "}"), ("<<", ">>")]
                .iter()
                .find_map(|(open, close)| token.token.is_op(open).then_some(*close));
            if stack.is_empty() {
                if token.token.is_op("!") {
                    first = Some(index);
                }
                if token.token.is_op(",") || token.token.is_op("]") {
                    if let Some(begin) = first.take() {
                        spans.push(SourceSpan {
                            bytes: tokens[begin].span.bytes.start..tokens[index - 1].span.bytes.end,
                            at: tokens[begin].span.at.clone(),
                        });
                    }
                    if token.token.is_op("]") {
                        break;
                    }
                }
            }
            if let Some(close) = close {
                stack.push(close);
            } else if stack.last().is_some_and(|close| token.token.is_op(close)) {
                stack.pop();
            }
        }
        spans
    }
    fn path_spans(&self, id: ExprId, span: &SourceSpan) -> Vec<SourceSpan> {
        let e = &self.scope.expressions[id.0];
        let raw = &self.source.module(e.written_module).raw;
        let tokens = raw.index().plain_within(&raw.tokens, &span.bytes);
        let mut result = Vec::new();
        let mut depth = 0;
        let mut first = 0;
        for (index, token) in tokens.iter().enumerate() {
            if depth == 0 && token.token.is_op("=") {
                break;
            }
            if token.token.is_op("[") {
                if depth == 0 {
                    first = index;
                }
                depth += 1;
            }
            if token.token.is_op("]") {
                depth -= 1;
                if depth == 0 {
                    result.push(SourceSpan {
                        bytes: tokens[first].span.bytes.start..token.span.bytes.end,
                        at: tokens[first].span.at.clone(),
                    });
                }
            }
            if depth == 0
                && token.token.is_op(".")
                && let Some(field) = tokens.get(index + 1)
            {
                result.push(SourceSpan {
                    bytes: token.span.bytes.start..field.span.bytes.end,
                    at: token.span.at.clone(),
                });
            }
        }
        result
    }
    fn path_equals(&self, id: ExprId, span: &SourceSpan) -> Option<SourceSpan> {
        let e = &self.scope.expressions[id.0];
        let raw = &self.source.module(e.written_module).raw;
        let mut depth = 0;
        for token in raw.index().plain_within(&raw.tokens, &span.bytes) {
            if depth == 0 && token.token.is_op("=") {
                return Some(token.span.clone());
            }
            if token.token.is_op("[") {
                depth += 1;
            }
            if token.token.is_op("]") {
                depth -= 1;
            }
        }
        None
    }
}
