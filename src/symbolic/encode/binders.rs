use super::*;

impl Encoder<'_> {
    pub(super) fn binder_key(&self, id: ExprId) -> String {
        match self.unroll {
            None => id.0.to_string(),
            Some(call) => format!("{}r{call}", id.0),
        }
    }

    pub(super) fn with_symbolic_binder<T>(
        &mut self,
        environment: &mut Environment,
        bindings: &[(SymbolId, Term)],
        encode: impl FnOnce(&mut Self, &mut Environment) -> Result<T, String>,
    ) -> Result<T, String> {
        let mut saved = Vec::with_capacity(bindings.len());
        for (symbol, term) in bindings {
            saved.push((*symbol, environment[symbol.0].replace(term.clone())));
        }
        self.symbolic_binder_depth += 1;
        let result = encode(self, environment);
        self.symbolic_binder_depth -= 1;
        for (symbol, term) in saved.into_iter().rev() {
            environment[symbol.0] = term;
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_symbolic_binders_restore_bindings_and_depth_on_error() {
        let (checked, compilation) = super::super::tests::compile(
            "state n: Int\ninit { n = 0 }\nstep { next {} }\ninvariant safe { n >= 0 }\nspec main {}\n",
        );
        let bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1)).unwrap();
        let mut encoder = Encoder::new(&compilation.source, &checked, "", &bounds).unwrap();
        let mut environment = encoder.base_environment();
        let symbol = compilation.source.states[0];
        let term = |text: &str| Term {
            text: text.into(),
            ty: ValueType::Int,
        };
        environment[symbol.0] = Some(term("outer"));
        let result = encoder.with_symbolic_binder(
            &mut environment,
            &[(symbol, term("middle"))],
            |encoder, environment| {
                assert_eq!(encoder.symbolic_binder_depth, 1);
                let result = encoder.with_symbolic_binder(
                    environment,
                    &[(symbol, term("inner"))],
                    |encoder, environment| {
                        assert_eq!(encoder.symbolic_binder_depth, 2);
                        assert_eq!(environment[symbol.0].as_ref().unwrap().text, "inner");
                        Err::<(), _>("predicate encoding failed".into())
                    },
                );
                assert_eq!(encoder.symbolic_binder_depth, 1);
                assert_eq!(environment[symbol.0].as_ref().unwrap().text, "middle");
                result
            },
        );
        assert_eq!(result, Err("predicate encoding failed".into()));
        assert_eq!(encoder.symbolic_binder_depth, 0);
        assert_eq!(environment[symbol.0].as_ref().unwrap().text, "outer");
    }
}
