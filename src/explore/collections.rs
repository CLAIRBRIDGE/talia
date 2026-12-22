use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn eval_set(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<ValueSet<'a>, RuntimeError> {
        self.eval_set_shared(id, state, environment)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_set_shared(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<ValueSet<'a>, RuntimeError> {
        self.eval_set_cached(id, state, environment, &mut eval_cache::CacheLease::new())
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_set_cached(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
    ) -> Result<ValueSet<'a>, RuntimeError> {
        let value = self.eval_cached(id, state, environment, cache)?;
        let Value::Set(values) = value else {
            return Err(RuntimeError {
                stop: None,
                message: "expected a set value".into(),
                source: self.model.expression(id).origin.clone(),
            });
        };
        Ok(values)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn set_value<'b>(
        &self,
        value: &'b Value<'a>,
        source: &Span,
    ) -> Result<&'b ValueSet<'a>, RuntimeError> {
        let Value::Set(value) = value else {
            return Err(RuntimeError {
                stop: None,
                message: "expected a set value".into(),
                source: source.clone(),
            });
        };
        Ok(value)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn map_value<'b>(
        &self,
        value: &'b Value<'a>,
        source: &Span,
    ) -> Result<&'b ValueMap<'a>, RuntimeError> {
        let Value::Map(value) = value else {
            return Err(RuntimeError {
                stop: None,
                message: "expected a map value".into(),
                source: source.clone(),
            });
        };
        Ok(value)
    }
}
