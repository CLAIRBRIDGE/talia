use super::*;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    Int(String),
    String(String),
    Atom(String),
    Map(Vec<(Value, Value)>),
    Record(String, Vec<(String, Value)>),
    Set(Vec<Value>),
    List(Vec<Value>),
    Tuple(Vec<Value>),
    Sequence(Vec<Value>),
}

impl Value {
    pub fn human(&self) -> String {
        match self {
            Self::Bool(value) => if *value { "True" } else { "False" }.into(),
            Self::Int(value) | Self::Atom(value) => value.clone(),
            Self::String(value) => key_text::string_literal(value),
            Self::Map(entries) if entries.is_empty() => "{:}".into(),
            Self::Map(entries) => format!(
                "{{{}}}",
                entries
                    .iter()
                    .map(|(key, value)| format!("{}: {}", key.human(), value.human()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Record(name, fields) if fields.is_empty() => name.clone(),
            Self::Record(name, fields) if name == "Some" && fields.len() == 1 => {
                format!("Some({})", fields[0].1.human())
            }
            Self::Record(name, fields) => format!(
                "{}({})",
                name,
                fields
                    .iter()
                    .map(|(field, value)| format!("{field}: {}", value.human()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Set(values) => format!(
                "{{{}}}",
                values
                    .iter()
                    .map(Self::human)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::List(values) | Self::Sequence(values) => format!(
                "[{}]",
                values
                    .iter()
                    .map(Self::human)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Tuple(values) => format!(
                "({})",
                values
                    .iter()
                    .map(Self::human)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

pub fn translate_value_names(value: &mut Value, names: &crate::modules::NameTable) {
    translate_value(value, names);
}

impl Serialize for Value {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        match self {
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Int(value) => value
                .parse::<serde_json::Number>()
                .map_err(serde::ser::Error::custom)?
                .serialize(serializer),
            Self::String(value) | Self::Atom(value) => serializer.serialize_str(value),
            Self::Map(entries) => {
                #[derive(Serialize)]
                struct Entry<'a> {
                    key: &'a Value,
                    value: &'a Value,
                }
                let entries = entries
                    .iter()
                    .map(|(key, value)| Entry { key, value })
                    .collect::<Vec<_>>();
                let mut object = serializer.serialize_map(Some(1))?;
                object.serialize_entry("map", &entries)?;
                object.end()
            }
            Self::Record(name, fields) => {
                struct Fields<'a>(&'a [(String, Value)]);
                impl Serialize for Fields<'_> {
                    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
                    where
                        S: serde::Serializer,
                    {
                        let mut map = serializer.serialize_map(Some(self.0.len()))?;
                        for (name, value) in self.0 {
                            map.serialize_entry(name, value)?;
                        }
                        map.end()
                    }
                }
                let mut object = serializer.serialize_struct("Record", 2)?;
                object.serialize_field("record", name)?;
                object.serialize_field("fields", &Fields(fields))?;
                object.end()
            }
            Self::Set(values) => serialize_tagged("set", values, serializer),
            Self::List(values) => serialize_tagged("list", values, serializer),
            Self::Tuple(values) => serialize_tagged("tuple", values, serializer),
            Self::Sequence(values) => serialize_tagged("sequence", values, serializer),
        }
    }
}

fn serialize_tagged<S>(tag: &str, values: &[Value], serializer: S) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    let mut object = serializer.serialize_map(Some(1))?;
    object.serialize_entry(tag, values)?;
    object.end()
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Change {
    pub path: String,
    pub before: Option<Value>,
    pub after: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
}

impl Change {
    pub(super) fn human(&self, paint: Paint) -> String {
        let change = match &self.before {
            Some(before) => format!(
                "{}: {} → {}",
                self.path,
                before.human(),
                paint.bold(&self.after.human())
            ),
            None => format!("{}: {}", self.path, self.after.human()),
        };
        match &self.via {
            Some(update) => format!("{change}  via {update}"),
            None => change,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Argument {
    pub name: String,
    pub value: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Action {
    pub name: String,
    pub arguments: Vec<Argument>,
    pub source: Option<Span>,
}

impl Action {
    pub(super) fn human(&self) -> String {
        if self.arguments.is_empty() {
            self.name.clone()
        } else {
            format!(
                "{}({})",
                self.name,
                self.arguments
                    .iter()
                    .map(|argument| argument.value.human())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Step {
    pub index: usize,
    pub initial: bool,
    pub action: Action,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub branch: Option<String>,
    pub changes: Vec<Change>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mapped: Option<BTreeMap<String, BTreeMap<String, Value>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fits: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum TraceEnd {
    Loop { step: usize },
    Stuttering { step: usize },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Trace {
    pub steps: Vec<Step>,
    pub end: Option<TraceEnd>,
    #[serde(skip)]
    pub stored: StoredStates,
}

#[derive(Clone, Debug, Default)]
pub struct StoredStates(pub Option<Vec<Option<usize>>>);

impl PartialEq for StoredStates {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for StoredStates {}

pub(super) fn translate_value(value: &mut Value, names: &crate::modules::NameTable) {
    match value {
        Value::Atom(name) => *name = names.display(name).into(),
        Value::Map(entries) => {
            for (key, value) in entries {
                translate_value(key, names);
                translate_value(value, names);
            }
        }
        Value::Record(constructor, fields) => {
            *constructor = names.display(constructor).into();
            for (_, value) in fields {
                translate_value(value, names);
            }
        }
        Value::Set(values)
        | Value::List(values)
        | Value::Tuple(values)
        | Value::Sequence(values) => {
            for value in values {
                translate_value(value, names);
            }
        }
        Value::Bool(_) | Value::Int(_) | Value::String(_) => {}
    }
}
