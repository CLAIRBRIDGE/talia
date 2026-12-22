use super::*;

impl ArenaStorage {
    pub(in crate::explore) fn cache_context(&self) -> (u64, u64) {
        (self.id, self.epoch.load(Ordering::Relaxed))
    }
}

impl<'a> Value<'a> {
    pub(in crate::explore) fn storage_arena(&self) -> Option<&'a ArenaStorage> {
        match self {
            Value::Record(_, v) | Value::Message(_, _, v) | Value::Tuple(v) | Value::List(v) => {
                Some(v.arena())
            }
            Value::Set(v) => Some(v.arena()),
            Value::Map(v) => Some(v.arena()),
            Value::String(s) => Some(s.0.arena()),
            Value::Function(FunctionValue::Lambda(v, _)) => Some(v.arena()),
            Value::Int(_)
            | Value::Bool(_)
            | Value::Enum(..)
            | Value::Function(FunctionValue::Named(..)) => None,
        }
    }
}

impl Value<'_> {
    pub(in crate::explore) fn cache_identity(self) -> [u64; 4] {
        match self {
            Value::Int(n) => [0, n as u64, 0, 0],
            Value::Bool(b) => [1, b as u64, 0, 0],
            Value::String(s) => [2, s.0.identity() as u64, 0, 0],
            Value::Enum(s, v) => [3, s.0 as u64, v as u64, 0],
            Value::Record(s, v) => [4, s.0 as u64, v.identity() as u64, 0],
            Value::Message(s, n, v) => [5, s.0 as u64, n.0.identity() as u64, v.identity() as u64],
            Value::Tuple(v) => [6, v.identity() as u64, 0, 0],
            Value::Set(v) => [7, v.identity() as u64, 0, 0],
            Value::List(v) => [8, v.identity() as u64, 0, 0],
            Value::Map(v) => {
                let (k, v) = v.identity();
                [9, k as u64, v as u64, 0]
            }
            Value::Function(FunctionValue::Named(s, site)) => [10, s.0 as u64, site.0 as u64, 0],
            Value::Function(FunctionValue::Lambda(v, lambda)) => {
                [11, v.identity() as u64, lambda.0 as u64, 0]
            }
        }
    }
}
