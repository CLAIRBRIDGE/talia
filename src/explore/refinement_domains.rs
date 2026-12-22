use super::*;

impl<'a> Explorer<'a> {
    pub(in crate::explore) fn check_fixed_domain(
        &self,
        symbol: SymbolId,
        value: &Value<'a>,
        source: &Span,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<(), RuntimeError> {
        let Some((_, domain)) = self
            .model
            .fixed_domains
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
        else {
            return Ok(());
        };
        let expected = self.fixed_domain_value(*domain, state, environment)?;
        let Value::Map(entries) = value else {
            return Err(RuntimeError {
                stop: None,
                message: "expected a map value".into(),
                source: source.clone(),
            });
        };
        if entries.has_key_set(&expected) {
            Ok(())
        } else {
            Err(RuntimeError {
                stop: None,
                message: format!(
                    "{} does not have its declared fixed key set",
                    self.model.symbol(symbol).source_name
                ),
                source: source.clone(),
            })
        }
    }
}
