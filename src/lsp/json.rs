use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{MapAccess, SeqAccess, Visitor},
    ser::{SerializeMap, SerializeSeq},
};
use std::{collections::BTreeMap, fmt};

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Value>),
    Object(BTreeMap<String, Value>),
}

impl Value {
    pub fn parse(input: &str) -> Result<Self, String> {
        let mut deserializer = serde_json::Deserializer::from_str(input);
        let value = Self::deserialize(&mut deserializer).map_err(|error| error.to_string())?;
        deserializer.end().map_err(|error| error.to_string())?;
        Ok(value)
    }

    pub fn object(&self) -> Option<&BTreeMap<String, Value>> {
        match self {
            Self::Object(value) => Some(value),
            _ => None,
        }
    }

    pub fn array(&self) -> Option<&[Value]> {
        match self {
            Self::Array(value) => Some(value),
            _ => None,
        }
    }

    #[cfg(feature = "native")]
    pub fn string(&self) -> Option<&str> {
        match self {
            Self::String(value) => Some(value),
            _ => None,
        }
    }

    pub fn member(&self, name: &str) -> Option<&Value> {
        self.object()?.get(name)
    }

    #[cfg(test)]
    fn json(&self) -> String {
        serde_json::to_string(self).expect("LSP values are JSON serializable")
    }
}

impl Serialize for Value {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        match self {
            Self::Null => serializer.serialize_none(),
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Number(value) => value
                .parse::<serde_json::Number>()
                .map_err(serde::ser::Error::custom)?
                .serialize(serializer),
            Self::String(value) => serializer.serialize_str(value),
            Self::Array(values) => {
                let mut sequence = serializer.serialize_seq(Some(values.len()))?;
                for value in values {
                    sequence.serialize_element(value)?;
                }
                sequence.end()
            }
            Self::Object(values) => {
                let mut object = serializer.serialize_map(Some(values.len()))?;
                for (name, value) in values {
                    object.serialize_entry(name, value)?;
                }
                object.end()
            }
        }
    }
}

struct ValueVisitor;

impl<'de> Visitor<'de> for ValueVisitor {
    type Value = Value;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }

    fn visit_none<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }

    fn visit_bool<E>(self, value: bool) -> Result<Value, E> {
        Ok(Value::Bool(value))
    }

    fn visit_i64<E>(self, value: i64) -> Result<Value, E> {
        Ok(Value::Number(value.to_string()))
    }

    fn visit_u64<E>(self, value: u64) -> Result<Value, E> {
        Ok(Value::Number(value.to_string()))
    }

    fn visit_f64<E>(self, value: f64) -> Result<Value, E>
    where
        E: serde::de::Error,
    {
        let number = serde_json::Number::from_f64(value)
            .ok_or_else(|| E::custom("non-finite JSON number"))?;
        Ok(Value::Number(number.to_string()))
    }

    fn visit_str<E>(self, value: &str) -> Result<Value, E> {
        Ok(Value::String(value.into()))
    }

    fn visit_string<E>(self, value: String) -> Result<Value, E> {
        Ok(Value::String(value))
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut values = Vec::new();
        while let Some(value) = sequence.next_element()? {
            values.push(value);
        }
        Ok(Value::Array(values))
    }

    fn visit_map<A>(self, mut map: A) -> Result<Value, A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut values = BTreeMap::new();
        while let Some((name, value)) = map.next_entry::<String, Value>()? {
            if values.insert(name.clone(), value).is_some() {
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON object key {name:?}"
                )));
            }
        }
        if values.len() == 1
            && let Some(Value::String(number)) = values.remove("$serde_json::private::Number")
        {
            return Ok(Value::Number(number));
        }
        Ok(Value::Object(values))
    }
}

impl<'de> Deserialize<'de> for Value {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_any(ValueVisitor)
    }
}

#[cfg(test)]
mod tests {
    use super::Value;

    #[test]
    fn parses_and_writes_nested_json_and_unicode() {
        let input = r#" { "jsonrpc": "2.0", "id": 3, "ok": true, "value": [null, "caf\u00e9 \ud83d\ude80", -1.25e+2] } "#;
        let parsed = Value::parse(input).unwrap();
        assert_eq!(parsed.member("id").unwrap(), &Value::Number("3".into()));
        assert_eq!(
            parsed.member("value").unwrap().array().unwrap()[1],
            Value::String("café 🚀".into())
        );
        assert_eq!(
            parsed.member("value").unwrap().array().unwrap()[2],
            Value::Number("-1.25e+2".into())
        );
        assert_eq!(Value::parse(&parsed.json()).unwrap(), parsed);
    }

    #[test]
    fn rejects_trailing_invalid_and_duplicate_input() {
        assert!(Value::parse("true false").is_err());
        assert!(Value::parse(r#""\uD800""#).is_err());
        assert!(Value::parse(r#"{"a":1,"a":2}"#).is_err());
        assert!(Value::parse("[1,]").is_err());
    }
}
