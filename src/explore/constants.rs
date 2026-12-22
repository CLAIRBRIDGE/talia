use super::*;
use std::sync::RwLock;

#[path = "derived_values.rs"]
pub(super) mod derived_values;

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Key<'a> {
    symbol: SymbolId,
    parameters: Parameters<'a>,
}

const INLINE_PARAMETERS: usize = 4;

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Parameters<'a> {
    Inline(u8, [Option<Value<'a>>; INLINE_PARAMETERS]),
    Heap(Vec<Option<Value<'a>>>),
}

impl<'a> Parameters<'a> {
    pub(super) fn new(model: &core::Model, environment: &Environment<'a>) -> Self {
        let parameters = &model.parameters;
        if parameters.len() <= INLINE_PARAMETERS {
            let mut values = [None; INLINE_PARAMETERS];
            for (slot, parameter) in values.iter_mut().zip(parameters) {
                *slot = environment[parameter.0];
            }
            Self::Inline(parameters.len() as u8, values)
        } else {
            Self::Heap(
                parameters
                    .iter()
                    .map(|parameter| environment[parameter.0])
                    .collect(),
            )
        }
    }

    pub(super) fn heap_bytes(&self) -> usize {
        match self {
            Self::Inline(..) => 0,
            Self::Heap(values) => memory::vec_bytes(values),
        }
    }

    pub(super) fn as_slice(&self) -> &[Option<Value<'a>>] {
        match self {
            Self::Inline(len, values) => &values[..*len as usize],
            Self::Heap(values) => values,
        }
    }
}

#[derive(Default)]
pub(super) struct Constants<'a> {
    values: RwLock<HashMap<Key<'a>, Value<'a>>>,
    pub(super) derived: derived_values::Owner<'a>,
}

impl<'a> Constants<'a> {
    pub(super) fn parked_bytes(&self) -> usize {
        let values = self.values.read().unwrap();
        values
            .keys()
            .fold(memory::eval_map_bytes(&values), |sum, key| {
                sum.saturating_add(key.parameters.heap_bytes())
            })
    }

    pub(super) fn mark(&self, epoch: u64) {
        for (key, value) in self.values.read().unwrap().iter() {
            for value in key.parameters.as_slice().iter().flatten() {
                value.mark(epoch);
            }
            value.mark(epoch);
        }
    }
    pub(super) fn key(
        model: &core::Model,
        symbol: SymbolId,
        environment: &Environment<'a>,
    ) -> Option<Key<'a>> {
        (model.symbol(symbol).kind == SymbolKind::Constant).then(|| Key {
            symbol,
            parameters: Parameters::new(model, environment),
        })
    }

    pub(super) fn get(&self, key: &Key<'a>) -> Option<Value<'a>> {
        self.values.read().unwrap().get(key).cloned()
    }

    pub(super) fn insert(&self, key: Key<'a>, value: Value<'a>) {
        self.values.write().unwrap().entry(key).or_insert(value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constants_are_lazy_and_separated_by_scenario() {
        let source = r#"
param n: Int
const values = 0..n
const unused = 1 // (n - n)
state x: Int
init { x = 0 }
step { next {} }
invariant member { x in values }
scenario small { n = 2 }
scenario large { n = 4 }
spec main { allow Deadlock }
"#;
        let checked =
            crate::check::check(crate::parser::parse("cache.tal", source).unwrap()).unwrap();
        let compilation = crate::backend::compile(&checked, "Model").unwrap();
        let arena = crate::explore::ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let symbol = compilation
            .source
            .symbols
            .iter()
            .position(|s| s.source_name == "values")
            .unwrap();
        let id = compilation
            .source
            .expressions
            .iter()
            .position(|e| matches!(e.kind, ExprKind::Name(s) if s.0 == symbol))
            .unwrap();
        for (scenario, size) in [("small", 3), ("large", 5), ("small", 3)] {
            let mut environment = explorer.scenario_environment(scenario).unwrap();
            let Value::Set(values) = explorer.eval(ExprId(id), None, &mut environment).unwrap()
            else {
                panic!()
            };
            assert_eq!(values.len(), size);
        }
        assert_eq!(explorer.constants.values.read().unwrap().len(), 2);
        let report = check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::Holds),
            "{report:#?}"
        );
    }
}
