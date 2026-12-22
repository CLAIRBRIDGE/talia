use super::{bind::BinderPass, graph::*, labels::LabelState, language, source::ModuleId, syntax};
use crate::tla_input::{
    ast::{Binder, Expr},
    raw::RawDefinition,
};

impl BinderPass<'_> {
    pub(super) fn function_body(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        binders: &[Binder],
        body: &Expr,
        def: &RawDefinition,
        self_binding: Option<SymbolId>,
        outer: Option<&mut LabelState>,
    ) -> ExprId {
        let labels = syntax::definition_labels(&self.source.module(owner).raw, def);
        let mut domains_state = LabelState::new(labels.clone(), false, self.label_set());
        domains_state.except = self.except_depth;
        let mut state = LabelState::new(labels, true, self.label_set());
        state.except = self.except_depth;
        let first_expr = self.out.expressions.len();
        let (body, bound, mut domains) = self.bound_body(
            owner,
            scope,
            binders,
            body,
            &mut state,
            self_binding,
            Some(outer.unwrap_or(&mut domains_state)),
        );
        let coverage = domains
            .iter()
            .chain(std::iter::once(&body))
            .map(|id| self.out.expressions[id.0].coverage)
            .find(|c| *c != Coverage::Exact)
            .unwrap_or(Coverage::Exact);
        let result = self.node(
            owner,
            scope,
            syntax::definition_span(def),
            "FunctionDefinition".into(),
            None,
            coverage,
        );
        domains.push(body);
        self.out.expressions[result.0].children = domains;
        self.out.expressions[result.0].binders = bound;
        let self_span = syntax::definition_span(def);
        let recursive = self.out.expressions[first_expr..]
            .iter()
            .any(|e| match e.occurrence {
                Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id))) => {
                    let s = self.out.symbol(id);
                    s.name == def.name.text
                        && (s.recursive
                            || (s.kind == SymbolKind::Formal && s.original.span == self_span))
                }
                _ => false,
            });
        if recursive
            && let Some(symbol) = self.out.symbols.iter().find(|s| {
                s.kind == SymbolKind::Formal
                    && s.name == def.name.text
                    && s.original.span == self_span
            })
        {
            self.out.expressions[result.0].binders.push(symbol.id);
        }
        self.out.expressions[result.0].occurrence = language::lookup(if recursive {
            "$RecursiveFcnSpec"
        } else {
            "$NonRecursiveFcnSpec"
        })
        .map(|(id, _)| OccurrenceBinding::Bound(ResolvedCallee::Language(id)));
        result
    }
}
