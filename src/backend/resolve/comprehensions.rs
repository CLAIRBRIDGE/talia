use super::*;
use std::sync::Arc;

impl Resolver<'_> {
    pub(super) fn block(&mut self, b: &ast::Block, env: &Scope) -> ast::Result<ExprId> {
        if !b.bindings.is_empty() {
            return Err(b.span.error("expected normalized local definitions"));
        }
        self.expr(&b.value, env)
    }

    pub(super) fn comprehension_binders(
        &mut self,
        binders: &[ast::Binder],
        env: &Scope,
        span: &ast::Span,
    ) -> ast::Result<(Vec<(SymbolId, ExprId)>, Scope, Vec<ValueType>, Effect)> {
        let mut inner = env.clone();
        let mut resolved = Vec::with_capacity(binders.len());
        let mut keys = Vec::with_capacity(binders.len());
        let mut effect = Effect::at(Level::Constant);
        for ast::Binder {
            name,
            pattern,
            domain,
            ..
        } in binders
        {
            if pattern.is_some() {
                return Err(span.error("binder pattern survived normalization"));
            }
            let domain = self.expr(domain, &inner)?;
            let info = self.output.expression(domain).clone();
            let ValueType::Set(key) = info.ty else {
                return Err(span.error("expected finite set domain"));
            };
            let key = key.as_ref().clone();
            let binder = self.local(name, key.clone(), false, span);
            inner.insert(name.clone(), binder);
            effect = effect.join(&info.effect);
            keys.push(key);
            resolved.push((binder, domain));
        }
        Ok((resolved, inner, keys, effect))
    }

    pub(super) fn list_comprehension_binders(
        &mut self,
        binders: &[ast::Binder],
        env: &Scope,
        span: &ast::Span,
    ) -> ast::Result<(Vec<(SymbolId, ExprId)>, Scope, Vec<ValueType>, Effect)> {
        let mut inner = env.clone();
        let mut resolved = Vec::with_capacity(binders.len());
        let mut elements = Vec::with_capacity(binders.len());
        let mut effect = Effect::at(Level::Constant);
        for ast::Binder {
            name,
            pattern,
            domain,
            ..
        } in binders
        {
            if pattern.is_some() {
                return Err(span.error("binder pattern survived normalization"));
            }
            let domain = self.expr(domain, &inner)?;
            let info = self.output.expression(domain).clone();
            let ValueType::List(element) = info.ty else {
                return Err(span.error("expected list domain"));
            };
            let element = element.as_ref().clone();
            let binder = self.local(name, element.clone(), false, span);
            inner.insert(name.clone(), binder);
            effect = effect.join(&info.effect);
            elements.push(element);
            resolved.push((binder, domain));
        }
        Ok((resolved, inner, elements, effect))
    }

    pub(super) fn lambda_expression(
        &mut self,
        parameters: Vec<SymbolId>,
        body: ExprId,
        span: &ast::Span,
    ) -> ExprId {
        let result = self.output.expression(body).clone();
        let mut effect = result.effect;
        for parameter in &parameters {
            effect.parameters.remove(parameter);
        }
        let ty = ValueType::function(
            parameters
                .iter()
                .map(|parameter| {
                    self.output
                        .symbol(*parameter)
                        .ty
                        .clone()
                        .expect("typed local")
                })
                .collect(),
            Arc::new(result.ty),
        );
        self.add_at(span, ExprKind::Lambda { parameters, body }, ty, effect)
    }

    pub(super) fn list_fold_comprehension(
        &mut self,
        binders: &[(SymbolId, ExprId)],
        position: usize,
        base: ExprId,
        value: ExprId,
        predicate: Option<ExprId>,
        list_type: &ValueType,
        span: &ast::Span,
    ) -> ExprId {
        let (binder, domain) = binders[position];
        let accumulator = self.local("list comprehension", list_type.clone(), false, span);
        let accumulator_value = self.local_name(accumulator, span);
        let body = if position + 1 < binders.len() {
            self.list_fold_comprehension(
                binders,
                position + 1,
                accumulator_value,
                value,
                predicate,
                list_type,
                span,
            )
        } else {
            let value_type = self.output.expression(value).ty.clone();
            let append_effect = self
                .output
                .expression(accumulator_value)
                .effect
                .clone()
                .join(&self.output.expression(value).effect);
            let appended = self.add_at(
                span,
                ExprKind::Builtin(Builtin::ListAppend, vec![accumulator_value, value]),
                ValueType::List(Arc::new(value_type)),
                append_effect,
            );
            if let Some(predicate) = predicate {
                let effect = self
                    .output
                    .expression(predicate)
                    .effect
                    .clone()
                    .join(&self.output.expression(appended).effect)
                    .join(&self.output.expression(accumulator_value).effect);
                self.add_at(
                    span,
                    ExprKind::Case {
                        value: predicate,
                        arms: vec![
                            (Pattern::Bool(true), appended),
                            (Pattern::Otherwise, accumulator_value),
                        ],
                    },
                    list_type.clone(),
                    effect,
                )
            } else {
                appended
            }
        };
        let callback = self.lambda_expression(vec![accumulator, binder], body, span);
        let effect = self
            .output
            .expression(domain)
            .effect
            .clone()
            .join(&self.output.expression(callback).effect)
            .join(&self.output.expression(base).effect);
        self.add_at(
            span,
            ExprKind::Builtin(Builtin::FoldList, vec![domain, callback, base]),
            list_type.clone(),
            effect,
        )
    }

    pub(super) fn list_comprehension(
        &mut self,
        expression: &ast::Expr,
        binders: &[ast::Binder],
        value: Option<&ast::Expr>,
        predicate: Option<&ast::Block>,
        env: &Scope,
    ) -> ast::Result<ExprId> {
        let filter = value.is_none();
        let (binders, inner, elements, mut effect) =
            self.list_comprehension_binders(binders, env, &expression.span)?;
        let predicate = predicate
            .map(|predicate| self.block(predicate, &inner))
            .transpose()?;
        if let Some(predicate) = predicate {
            effect = effect.join(&self.output.expression(predicate).effect);
        }
        let value = if let Some(value) = value {
            let value = self.expr(value, &inner)?;
            effect = effect.join(&self.output.expression(value).effect);
            value
        } else if binders.len() == 1 {
            self.local_name(binders[0].0, &expression.span)
        } else {
            let values = binders
                .iter()
                .map(|(binder, _)| self.local_name(*binder, &expression.span))
                .collect::<Vec<_>>();
            self.add_at(
                &expression.span,
                ExprKind::Tuple(values),
                ValueType::tuple(elements),
                Effect::at(Level::Constant),
            )
        };
        let list_type = ValueType::List(Arc::new(self.output.expression(value).ty.clone()));
        if binders.len() == 1 {
            let (binder, domain) = binders[0];
            if filter {
                let callback = self.lambda_expression(
                    vec![binder],
                    predicate.expect("list filter predicate"),
                    &expression.span,
                );
                return Ok(self.add_at(
                    &expression.span,
                    ExprKind::Builtin(Builtin::ListFilter, vec![domain, callback]),
                    list_type,
                    effect,
                ));
            }
            let kind = if let Some(predicate) = predicate {
                let callback = self.lambda_expression(vec![binder], predicate, &expression.span);
                let filtered = self.add_at(
                    &expression.span,
                    ExprKind::Builtin(Builtin::ListFilter, vec![domain, callback]),
                    self.output.expression(domain).ty.clone(),
                    effect.clone(),
                );
                let callback = self.lambda_expression(vec![binder], value, &expression.span);
                ExprKind::Builtin(Builtin::ListMap, vec![filtered, callback])
            } else {
                let callback = self.lambda_expression(vec![binder], value, &expression.span);
                ExprKind::Builtin(Builtin::ListMap, vec![domain, callback])
            };
            return Ok(self.add_at(&expression.span, kind, list_type, effect));
        }
        let empty = self.add_at(
            &expression.span,
            ExprKind::Builtin(Builtin::ListEmpty, vec![]),
            list_type.clone(),
            Effect::at(Level::Constant),
        );
        Ok(self.list_fold_comprehension(
            &binders,
            0,
            empty,
            value,
            predicate,
            &list_type,
            &expression.span,
        ))
    }
}
