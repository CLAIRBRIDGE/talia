use super::*;
use std::sync::OnceLock;

pub(super) struct Bindings<'a> {
    expressions: Vec<(SymbolId, &'a ast::Expr)>,
    values: OnceLock<Result<Vec<(SymbolId, Value<'a>)>, RuntimeError>>,
}

impl<'a> Bindings<'a> {
    pub(super) fn parked_bytes(&self) -> usize {
        let result = match self.values.get() {
            Some(Ok(values)) => memory::vec_bytes(values),
            Some(Err(error)) => memory::runtime_error_heap_bytes(error),
            None => 0,
        };
        memory::vec_bytes(&self.expressions).saturating_add(result)
    }

    pub(super) fn mark(&self, epoch: u64) {
        if let Some(Ok(values)) = self.values.get() {
            for (_, value) in values {
                value.mark(epoch);
            }
        }
    }
    pub(super) fn collect(model: &core::Model, checked: &'a Checked) -> HashMap<&'a str, Self> {
        checked
            .declarations
            .iter()
            .filter_map(|declaration| {
                let DeclKind::Scenario { values, .. } = &declaration.kind else {
                    return None;
                };
                let expressions = values
                    .iter()
                    .map(|(name, expression)| {
                        let symbol = model
                            .parameters
                            .iter()
                            .copied()
                            .find(|symbol| model.symbol(*symbol).source_name == *name)
                            .expect("checked scenario parameter");
                        (symbol, expression)
                    })
                    .collect();
                Some((
                    declaration.name.as_str(),
                    Self {
                        expressions,
                        values: OnceLock::new(),
                    },
                ))
            })
            .collect()
    }

    pub(super) fn populate(
        &self,
        explorer: &Explorer<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<(), RuntimeError> {
        if self.values.get().is_none() {
            let values: Result<Vec<_>, RuntimeError> = self
                .expressions
                .iter()
                .map(|(symbol, expression)| Ok((*symbol, explorer.scenario_value(expression)?)))
                .collect();
            if let Err(error) = &values
                && error.stop.is_some()
            {
                return Err(error.clone());
            }
            let _ = self.values.set(values);
        }
        match self.values.get().unwrap() {
            Ok(values) => {
                for (symbol, value) in values {
                    explorer.poll_work()?;
                    environment[symbol.0] = Some(*value);
                }
                Ok(())
            }
            Err(error) => Err(error.clone()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scenario_parameters_are_lazy_isolated_and_not_mutated_by_evaluation() {
        let source = r#"
param n: Int
param items: Set(Int)
state x: Int
init { x = n }
step { next {} }
invariant member { x in items }
scenario small {
  n = 2
  items = set.of(1, 2)
}
scenario large {
  n = 4
  items = set.of(3, 4)
}
spec main { allow Deadlock }
"#;
        let checked =
            crate::check::check(crate::parser::parse("scenario-cache.tal", source).unwrap())
                .unwrap();
        let compilation = crate::backend::compile(&checked, "Model").unwrap();
        let arena = crate::explore::ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        assert!(
            explorer
                .scenario_bindings
                .values()
                .all(|b| b.values.get().is_none())
        );
        let n = compilation
            .source
            .parameters
            .iter()
            .find(|symbol| compilation.source.symbol(**symbol).source_name == "n")
            .unwrap();
        let mut small = explorer.scenario_environment("small").unwrap();
        assert_eq!(small[n.0], Some(Value::Int(2)));
        small[n.0] = Some(Value::Int(99));
        assert!(explorer.scenario_bindings["large"].values.get().is_none());
        assert_eq!(
            explorer.scenario_environment("large").unwrap()[n.0],
            Some(Value::Int(4))
        );
        assert_eq!(
            explorer.scenario_environment("small").unwrap()[n.0],
            Some(Value::Int(2))
        );
        let report = check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::Holds),
            "{report:#?}"
        );
    }
}
