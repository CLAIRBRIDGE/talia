use super::{bind::BinderPass, graph::*};
use crate::tla_input::{ast::Kind, raw::SourceSpan};

impl BinderPass<'_> {
    pub(super) fn selector(
        &mut self,
        scope: ScopeId,
        name: &str,
        span: &SourceSpan,
    ) -> OccurrenceBinding {
        let (base_name, step) = name.split_once('!').expect("selector has a base and step");
        let Some(base) = self.out.lookup(scope, base_name) else {
            let pending = self.pending(scope);
            if !pending.is_empty() {
                return OccurrenceBinding::PendingInstances(pending);
            }
            self.error(
                ScopeRule::S1,
                format!("Unknown operator: `{base_name}'."),
                span,
            );
            return OccurrenceBinding::Missing;
        };
        let symbol = self.out.symbol(base);
        if let Some(body) = symbol.body {
            if step == ":" && symbol.kind == SymbolKind::Statement {
                return OccurrenceBinding::SelectorView {
                    base,
                    selected: body,
                };
            }
            if symbol.arity == 0 && symbol.kind == SymbolKind::Operator {
                let expression = &self.out.expressions[body.0];
                let raw = &self.source.module(symbol.owner).raw;
                let first = raw.tokens.iter().find(|t| {
                    t.span.bytes.start >= expression.span.bytes.start && t.token.comment().is_none()
                });
                let bullet = first.is_some_and(|t| {
                    (t.token.is_op("/\\") || t.token.is_op("\\/"))
                        && expression
                            .syntax
                            .as_ref()
                            .is_some_and(|e| e.at == t.span.at)
                });
                if bullet
                    && matches!(
                        expression.syntax.as_ref().map(|e| &e.kind),
                        Some(Kind::Junction(..))
                    )
                    && let Ok(position) = step.parse::<usize>()
                    && let Some(selected) = position
                        .checked_sub(1)
                        .and_then(|i| expression.children.get(i))
                {
                    return OccurrenceBinding::SelectorView {
                        base,
                        selected: *selected,
                    };
                }
            }
        }
        self.gap(
            ScopeRule::S14,
            span,
            "Selector shape exceeds the retained numbered/statement view subset.",
        );
        OccurrenceBinding::RetainedSelector { base: Some(base) }
    }
}
