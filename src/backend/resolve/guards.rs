use super::*;

impl Resolver<'_> {
    pub(super) fn guard_instance(
        &mut self,
        name: &str,
        arguments: &[ast::Expr],
        env: &Scope,
        span: &ast::Span,
    ) -> ast::Result<ExprId> {
        let symbol = *self
            .globals
            .get(name)
            .ok_or_else(|| span.error("unknown guard helper"))?;
        let key = (symbol, format!("{arguments:?}"), env.clone());
        if let Some(value) = self.guard_instances.get(&key) {
            return Ok(*value);
        }
        let values = arguments
            .iter()
            .map(|argument| self.expr(argument, env))
            .collect::<ast::Result<Vec<_>>>()?;
        self.guard_template_requests.insert(symbol);
        let result = self.declaration(symbol);
        self.guard_template_requests.remove(&symbol);
        result?;
        let (parameters, body) = self.guard_templates[&symbol].clone();
        let substitutions = parameters
            .into_iter()
            .zip(values)
            .collect::<BTreeMap<_, _>>();
        let start = self.output.expressions.len();
        let value = self.substitute_expression(body, &substitutions);
        for index in start..self.output.expressions.len() {
            let original = self.output.expressions[index].effect.clone();
            let mut effect = Effect::at(original.base);
            for parameter in original.parameters {
                if let Some(argument) = substitutions.get(&parameter) {
                    effect = effect.join(&self.output.expression(*argument).effect);
                } else {
                    effect.parameters.insert(parameter);
                }
            }
            self.output.expressions[index].effect = effect;
        }
        self.guard_instances.insert(key, value);
        Ok(value)
    }
}
