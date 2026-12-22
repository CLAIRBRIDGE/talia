use super::*;

impl Resolver<'_> {
    pub(super) fn add(
        &mut self,
        e: &ast::Expr,
        kind: ExprKind,
        ty: ValueType,
        effect: Effect,
    ) -> ExprId {
        self.add_at(&e.span, kind, ty, effect)
    }

    pub(super) fn add_at(
        &mut self,
        span: &ast::Span,
        kind: ExprKind,
        ty: ValueType,
        effect: Effect,
    ) -> ExprId {
        let id = ExprId(self.output.expressions.len());
        self.output.expressions.push(Expression {
            kind,
            ty,
            effect,
            origin: span.clone(),
        });
        id
    }

    pub(super) fn local_name(&mut self, symbol: SymbolId, span: &ast::Span) -> ExprId {
        let local = self.output.symbol(symbol).clone();
        self.add_at(
            span,
            ExprKind::Name(symbol),
            local.ty.expect("typed local"),
            local.effect,
        )
    }

    pub(super) fn name_expression(&mut self, symbol: SymbolId, origin: &ast::Span) -> ExprId {
        let info = self.output.symbol(symbol).clone();
        let id = ExprId(self.output.expressions.len());
        self.output.expressions.push(Expression {
            kind: ExprKind::Name(symbol),
            ty: info.ty.expect("typed local"),
            effect: info.effect,
            origin: origin.clone(),
        });
        id
    }

    pub(super) fn map_key(
        &mut self,
        literal: &ast::Span,
        index: usize,
        key: &ast::Expr,
        env: &Scope,
    ) -> ast::Result<ExprId> {
        let id = self.expr(key, env)?;
        if let Some(place) = self
            .checked
            .map_key_spans
            .get(literal)
            .and_then(|places| places.get(index))
            && id.0 + 1 == self.output.expressions.len()
            && matches!(self.output.expressions[id.0].kind, ExprKind::Name(_))
        {
            self.output.expressions[id.0].origin = place.clone();
        }
        Ok(id)
    }
}
