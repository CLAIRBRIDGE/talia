use super::*;

pub(super) enum Root<'a> {
    State(usize),
    Binding(usize),
    Literal(usize),
    Owned(Value<'a>),
}

pub(super) struct ReadValue<'a> {
    root: Root<'a>,
    index: Option<usize>,
}

impl<'a> ReadValue<'a> {
    pub(super) fn new(root: Root<'a>) -> Self {
        Self { root, index: None }
    }

    pub(super) fn project(&mut self, parent: Value<'a>, index: usize, eager: bool) {
        if eager {
            let value = match parent {
                Value::Map(map) => *map.value_at(index),
                Value::Tuple(values) | Value::Record(_, values) | Value::Message(_, _, values) => {
                    values[index]
                }
                _ => unreachable!("resolved projection"),
            };
            self.root = Root::Owned(value);
            self.index = None;
            return;
        }
        self.root = Root::Owned(parent);
        self.index = Some(index);
    }

    pub fn get<'v>(
        &'v self,
        explorer: &'v Explorer<'a>,
        state: Option<&'v State<'a>>,
        environment: &'v Environment<'a>,
    ) -> &'v Value<'a> {
        let mut value = match &self.root {
            Root::State(index) => &state.expect("current state").0[*index],
            Root::Binding(index) => environment[*index].as_ref().expect("resolved binding"),
            Root::Literal(index) => explorer.literal_values[*index].as_ref().unwrap(),
            Root::Owned(value) => value,
        };
        if let Some(index) = self.index {
            #[cfg(test)]
            PROJECTION_READS.with(|count| count.set(count.get() + 1));
            value = match value {
                Value::Map(map) => map.value_at(index),
                Value::Tuple(values) | Value::Record(_, values) | Value::Message(_, _, values) => {
                    &values[index]
                }
                _ => unreachable!("resolved projection"),
            };
        }
        value
    }

    pub fn into_owned(
        self,
        explorer: &Explorer<'a>,
        state: Option<&State<'a>>,
        environment: &Environment<'a>,
    ) -> Value<'a> {
        if self.index.is_none()
            && let Root::Owned(value) = self.root
        {
            return value;
        }
        *self.get(explorer, state, environment)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn eval_read(
        &self,
        id: ExprId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
    ) -> Result<ReadValue<'a>, RuntimeError> {
        self.compiled.reads[id.0].as_ref().expect("compiled read")(self, state, environment, cache)
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static PROJECTION_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
