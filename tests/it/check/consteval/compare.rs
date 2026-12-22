use super::generate::string_literal;
use super::types::Ty;
use talia::trace::Value;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Value(String),
    Refused(String),
    Error(String),
    Panic(String),
}

impl Outcome {
    pub fn short(&self) -> String {
        match self {
            Outcome::Value(value) => value.clone(),
            Outcome::Refused(reason) => format!("refused: {reason}"),
            Outcome::Error(message) => format!("error: {message}"),
            Outcome::Panic(message) => format!("PANIC: {message}"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    SameValue,
    NoValue,
    Refused,
    DifferentValue,
    ValueWhereError,
    ErrorWhereValue,
    Panic,
}

impl Class {
    pub fn fault(self) -> bool {
        self >= Class::DifferentValue
    }
}

pub fn classify(native: &Outcome, other: &Outcome) -> Class {
    use Outcome as O;
    match (native, other) {
        (O::Panic(_), _) | (_, O::Panic(_)) => Class::Panic,
        (O::Value(a), O::Value(b)) if a == b => Class::SameValue,
        (O::Value(_), O::Value(_)) => Class::DifferentValue,
        (O::Value(_), O::Refused(_)) => Class::Refused,
        (O::Value(_), O::Error(_)) => Class::ErrorWhereValue,
        (_, O::Value(_)) => Class::ValueWhereError,
        _ => Class::NoValue,
    }
}

pub fn canon(value: &Value) -> String {
    let all = |values: &[Value]| values.iter().map(canon).collect::<Vec<_>>();
    match value {
        Value::Bool(true) => "True".into(),
        Value::Bool(false) => "False".into(),
        Value::Int(value) => value.clone(),
        Value::String(value) => string_literal(value),
        Value::Atom(name) => name.rsplit('.').next().unwrap_or(name).to_string(),
        Value::Record(name, fields) if fields.is_empty() => {
            name.rsplit('.').next().unwrap_or(name).to_string()
        }
        Value::Record(name, fields) => {
            let mut fields = fields
                .iter()
                .map(|(field, value)| format!("{field}: {}", canon(value)))
                .collect::<Vec<_>>();
            fields.sort();
            format!(
                "{}({})",
                name.rsplit('.').next().unwrap_or(name),
                fields.join(", ")
            )
        }
        Value::Set(values) => {
            let mut items = all(values);
            items.sort();
            format!("{{{}}}", items.join(", "))
        }
        Value::List(values) | Value::Sequence(values) => format!("[{}]", all(values).join(", ")),
        Value::Tuple(values) => format!("({})", all(values).join(", ")),
        Value::Map(entries) => {
            let mut items = entries
                .iter()
                .map(|(key, value)| format!("{}: {}", canon(key), canon(value)))
                .collect::<Vec<_>>();
            items.sort();
            format!("{{{}}}", items.join(", "))
        }
    }
}

pub fn literal(value: &Value, ty: &Ty) -> String {
    let items = |values: &[Value], element: &Ty| {
        values
            .iter()
            .map(|value| literal(value, element))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match (value, ty) {
        (Value::Int(text), _) if text == "-9223372036854775808" => {
            "(-9223372036854775807 - 1)".into()
        }
        (Value::Int(text), _) if text.starts_with('-') => format!("({text})"),
        (Value::Set(values), Ty::Set(element)) => format!("{{{}}}", items(values, element)),
        (Value::List(values) | Value::Sequence(values), Ty::List(element)) => {
            format!("[{}]", items(values, element))
        }
        (Value::Tuple(values), Ty::Pair(left, right)) => format!(
            "({}, {})",
            literal(&values[0], left),
            literal(&values[1], right)
        ),
        (Value::Map(entries), Ty::Map(..)) if entries.is_empty() => "{:}".into(),
        (Value::Map(entries), Ty::Map(key, value_ty)) => format!(
            "{{{}}}",
            entries
                .iter()
                .map(|(k, v)| format!("{}: {}", literal(k, key), literal(v, value_ty)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        (Value::Record(name, fields), Ty::Rec | Ty::Shape) if !fields.is_empty() => format!(
            "{}({})",
            name.rsplit('.').next().unwrap_or(name),
            fields
                .iter()
                .map(|(field, value)| format!("{field}: {}", literal(value, &Ty::Int)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => canon(value),
    }
}
