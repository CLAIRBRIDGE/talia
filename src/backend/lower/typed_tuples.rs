use super::*;

impl Lowering<'_> {
    pub(super) fn typed_tuple(&mut self, values: Vec<TlaId>, ty: &ValueType) -> TlaId {
        let ValueType::Tuple(types) = ty else {
            unreachable!("checked tuple type")
        };
        if !self.apalache || values.is_empty() || !one_type(types) {
            return self.node(tla::Kind::Tuple(values));
        }
        let arity = values.len();
        let operator = match self.tuple_operators.get(&arity) {
            Some(operator) => *operator,
            None => {
                let operator = self.special(&format!("TaliaTuple_{arity}"), None);
                let parameters = (0..arity)
                    .map(|index| self.fresh(ValueType::Variable(index)))
                    .collect::<Vec<_>>();
                self.module.symbols[operator.0].signature = Some(source::Signature {
                    parameters: parameters.clone(),
                    result: ValueType::tuple((0..arity).map(ValueType::Variable).collect()),
                    effect: source::Effect::at(source::Level::Constant),
                    type_parameters: (0..arity).collect(),
                });
                let names = parameters
                    .iter()
                    .map(|parameter| self.name(*parameter))
                    .collect();
                let body = self.node(tla::Kind::Tuple(names));
                self.define(operator, parameters, body, false, false);
                self.tuple_operators.insert(arity, operator);
                operator
            }
        };
        let function = self.name(operator);
        self.node(tla::Kind::Call(function, values))
    }
}

fn one_type(types: &[ValueType]) -> bool {
    types
        .iter()
        .enumerate()
        .all(|(index, left)| types[..index].iter().all(|right| same_type(left, right)))
}

fn same_type(left: &ValueType, right: &ValueType) -> bool {
    use ValueType as T;
    match (left, right) {
        (T::Variable(_), _) | (_, T::Variable(_)) => true,
        (T::Int, T::Int) | (T::Bool, T::Bool) => true,
        (T::String | T::Enum(_), T::String | T::Enum(_)) => true,
        (T::Set(left), T::Set(right)) | (T::List(left), T::List(right)) => same_type(left, right),
        (T::Map(left_key, left_value), T::Map(right_key, right_value)) => {
            same_type(left_key, right_key) && same_type(left_value, right_value)
        }
        (T::Tuple(left), T::Tuple(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| same_type(left, right))
        }
        (T::Record(_), T::Record(_)) | (T::Function(..), T::Function(..)) => true,
        _ => false,
    }
}
