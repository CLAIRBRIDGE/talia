use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn eval(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        self.eval_cached(id, state, environment, &mut eval_cache::CacheLease::new())
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_step_bool(
        &self,
        id: ExprId,
        before: &State<'a>,
        after: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<bool, RuntimeError> {
        let mark = environment.mark();
        for (symbol, value) in self.model.states.iter().zip(&after.0) {
            environment.bind(symbol.0, Some(*value));
        }
        let result = self.eval_bool(id, Some(before), environment);
        environment.truncate(mark);
        result
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_cached(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        self.compiled[id.0]
            .as_ref()
            .expect("compiled expression")
            .eval(self, state, environment, cache)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_bool(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<bool, RuntimeError> {
        self.eval_bool_cached(id, state, environment, &mut eval_cache::CacheLease::new())
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_bool_cached(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
    ) -> Result<bool, RuntimeError> {
        if let Some(compiled_eval::Node::Bool(f)) = &self.compiled[id.0] {
            return f(self, state, environment, cache);
        }
        let read = self.eval_read(id, state, environment, cache)?;
        let Value::Bool(value) = read.get(self, state, environment) else {
            unreachable!("typed Boolean expression")
        };
        Ok(*value)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_int_cached(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
    ) -> Result<i64, RuntimeError> {
        if let Some(compiled_eval::Node::Int(f)) = &self.compiled[id.0] {
            return f(self, state, environment, cache);
        }
        let read = self.eval_read(id, state, environment, cache)?;
        let Value::Int(value) = read.get(self, state, environment) else {
            unreachable!("typed integer expression")
        };
        Ok(*value)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn comprehension_key(&self, values: &[Value<'a>]) -> Value<'a> {
        if values.len() == 1 {
            values[0]
        } else {
            Value::Tuple(self.arena.values_from_slice(values))
        }
    }
}
