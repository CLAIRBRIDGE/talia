use super::*;
use std::sync::Arc;

impl Resolver<'_> {
    pub(super) fn lambda(
        &mut self,
        e: &ast::Expr,
        parameters: &[ast::Param],
        result: Option<&ast::TypeSyntax>,
        body: &ast::Block,
        env: &Scope,
    ) -> ast::Result<ExprId> {
        let Type::Function(argument_types, result_type) = self
            .checked
            .types
            .get(
                self.checked
                    .source_type(e)
                    .ok_or_else(|| e.span.error("lambda lost its inferred type"))?,
            )
            .clone()
        else {
            unreachable!("checked lambda type")
        };
        let mut inner = env.clone();
        let mut ids = Vec::with_capacity(parameters.len());
        for (parameter, ty) in parameters.iter().zip(argument_types) {
            let ty = self.value_type(ty, &parameter.span)?;
            let id = self.local(&parameter.name, ty, true, &parameter.span);
            inner.insert(parameter.name.clone(), id);
            ids.push(id);
        }
        let body = self.block(body, &inner)?;
        let ty = ValueType::function(
            ids.iter()
                .map(|id| self.output.symbol(*id).ty.clone().unwrap())
                .collect(),
            Arc::new(self.value_type(result_type, &e.span)?),
        );
        let mut effect = self.output.expression(body).effect.clone();
        for parameter in &ids {
            effect.parameters.remove(parameter);
        }
        let kind = ExprKind::Lambda {
            parameters: ids.clone(),
            body,
        };
        let lambda = self.finish_expression(e, kind, ty, effect)?;
        self.lambda_refinements(lambda, parameters, &ids, result)?;
        Ok(lambda)
    }

    pub(super) fn lambda_refinements(
        &mut self,
        lambda: ExprId,
        parameters: &[ast::Param],
        ids: &[SymbolId],
        result: Option<&ast::TypeSyntax>,
    ) -> ast::Result<()> {
        for (parameter, id) in parameters.iter().zip(ids) {
            let refinement = self.refinement(parameter.annotation.as_ref())?;
            if !refinement.is_none() {
                self.output.refinements.insert(*id, refinement);
            }
        }
        let refinement = self.refinement(result)?;
        if !refinement.is_none() {
            self.output.lambda_results.insert(lambda, refinement);
        }
        Ok(())
    }
}
