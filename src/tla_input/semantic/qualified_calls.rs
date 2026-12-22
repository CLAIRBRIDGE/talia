use super::{
    bind::BinderPass, calls::ArgumentPosition, graph::*, labels::LabelState, source::ModuleId,
    syntax,
};
use crate::tla_input::ast::Expr;

impl BinderPass<'_> {
    pub(super) fn qualified_call(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        expr: &Expr,
        state: &mut LabelState,
        expected: ArgumentPosition,
    ) -> Option<(OccurrenceBinding, Vec<ExprId>)> {
        let raw = &self.source.module(owner).raw;
        let selector = syntax::selector_at(raw, &expr.at)?;
        let segments = std::iter::once((
            selector.base.text.as_str(),
            &selector.base.span,
            selector.arguments.as_ref(),
        ))
        .chain(
            selector
                .steps
                .iter()
                .map(|s| (s.spelling.as_str(), &s.span, s.arguments.as_ref())),
        );
        let mut name = String::new();
        let mut offset = 0;
        let mut children = Vec::new();
        let mut binding = OccurrenceBinding::Missing;
        for (index, (part, name_span, arguments)) in segments.enumerate() {
            if index > 0 {
                name.push('!');
            }
            name.push_str(part);
            let symbol = self.out.lookup(scope, &name)?;
            if self.assume_prove(symbol) {
                self.error(
                    ScopeRule::S5,
                    "ASSUME/PROVE used where an expression is required.".into(),
                    &selector.span,
                );
                return Some((OccurrenceBinding::Missing, children));
            }
            binding = OccurrenceBinding::Bound(ResolvedCallee::Source(symbol));
            let symbol = self.out.symbol(symbol);
            let arity = symbol.arity;
            let formals: Vec<_> = symbol
                .formals
                .iter()
                .map(|p| self.out.symbol(*p).arity)
                .collect();
            if matches!(
                expected,
                ArgumentPosition::Expression | ArgumentPosition::Pending
            ) {
                let args = match arguments {
                    Some(span) => syntax::arguments(raw, span)?,
                    None => Vec::new(),
                };
                if offset + args.len() != arity {
                    self.error(
                        ScopeRule::S5,
                        format!(
                            "The operator {name} requires {} arguments.",
                            arity as isize - offset as isize
                        ),
                        arguments.unwrap_or(&selector.span),
                    );
                    return Some((binding, children));
                }
                children.extend(self.application_arguments(
                    owner,
                    scope,
                    &name,
                    &args,
                    state,
                    &formals,
                    offset,
                    name_span,
                    &selector.span,
                ));
            }
            offset = arity;
        }
        Some((binding, children))
    }
}
