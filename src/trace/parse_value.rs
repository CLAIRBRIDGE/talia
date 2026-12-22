use super::*;

pub(super) fn decode_value(value: Value, enums: &BTreeMap<String, String>) -> Value {
    match value {
        Value::String(value) if enums.contains_key(&value) => Value::Atom(enums[&value].clone()),
        Value::Atom(value) if enums.contains_key(&value) => Value::Atom(enums[&value].clone()),
        Value::Map(entries) => Value::Map(
            entries
                .into_iter()
                .map(|(key, value)| (decode_value(key, enums), decode_value(value, enums)))
                .collect(),
        ),
        Value::Record(name, fields) => Value::Record(
            name,
            fields
                .into_iter()
                .map(|(field, value)| (field, decode_value(value, enums)))
                .collect(),
        ),
        Value::Set(values) => Value::Set(
            values
                .into_iter()
                .map(|value| decode_value(value, enums))
                .collect(),
        ),
        Value::Sequence(values) => Value::Sequence(
            values
                .into_iter()
                .map(|value| decode_value(value, enums))
                .collect(),
        ),
        Value::List(values) => Value::List(
            values
                .into_iter()
                .map(|value| decode_value(value, enums))
                .collect(),
        ),
        Value::Tuple(values) => Value::Tuple(
            values
                .into_iter()
                .map(|value| decode_value(value, enums))
                .collect(),
        ),
        other => other,
    }
}

pub(super) fn parse_value(text: &str) -> Value {
    let text = text.trim();
    if let Some(map) = override_map(text) {
        return Value::Map(map);
    }
    let mut parser = ValueParser { text, offset: 0 };
    parser.value().unwrap_or_else(|| Value::Atom(text.into()))
}

fn override_map(text: &str) -> Option<Vec<(Value, Value)>> {
    let inner = strip_outer(text, '(', ')').unwrap_or(text);
    let entries = split_top_level_str(inner, "@@");
    if entries.len() == 1 && !entries[0].contains(":>") {
        return None;
    }
    let mut map = vec![];
    for entry in entries {
        let entry = strip_outer(entry.trim(), '(', ')').unwrap_or(entry.trim());
        let parts = split_top_level_str(entry, ":>");
        if parts.len() != 2 {
            return None;
        }
        map.push((parse_value(parts[0]), parse_value(parts[1])));
    }
    Some(map)
}

struct ValueParser<'a> {
    pub(super) text: &'a str,
    pub(super) offset: usize,
}

impl ValueParser<'_> {
    pub(super) fn value(&mut self) -> Option<Value> {
        self.space();
        if self.take("TRUE") {
            return Some(Value::Bool(true));
        }
        if self.take("FALSE") {
            return Some(Value::Bool(false));
        }
        if self.take("<<") {
            return self.values(">>").map(Value::Sequence);
        }
        if self.take("{") {
            return self.values("}").map(Value::Set);
        }
        if self.take("[") {
            return self.map();
        }
        if self.peek() == Some('(') {
            let start = self.offset;
            let mut depth = 0;
            let mut quoted = false;
            let mut escaped = false;
            while let Some(character) = self.peek() {
                self.offset += character.len_utf8();
                if quoted {
                    if escaped {
                        escaped = false;
                    } else if character == '\\' {
                        escaped = true;
                    } else if character == '"' {
                        quoted = false;
                    }
                    continue;
                }
                match character {
                    '"' => quoted = true,
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 {
                            let group = &self.text[start..self.offset];
                            return Some(
                                override_map(group)
                                    .map(Value::Map)
                                    .unwrap_or_else(|| Value::Atom(group.into())),
                            );
                        }
                    }
                    _ => {}
                }
            }
            return None;
        }
        if self.peek() == Some('"') {
            return self.string().map(Value::String);
        }
        let start = self.offset;
        if self.peek() == Some('-') {
            self.offset += 1;
        }
        while self.peek().is_some_and(|value| value.is_ascii_digit()) {
            self.offset += 1;
        }
        if self.offset > start
            && self.text[start..self.offset]
                .chars()
                .any(|value| value.is_ascii_digit())
        {
            return Some(Value::Int(self.text[start..self.offset].into()));
        }
        let atom = self.until(&[',', '}', ']', '|', '>', ')']);
        (!atom.is_empty()).then(|| Value::Atom(atom.trim().into()))
    }
    pub(super) fn values(&mut self, end: &str) -> Option<Vec<Value>> {
        let mut values = vec![];
        self.space();
        if self.take(end) {
            return Some(values);
        }
        loop {
            values.push(self.value()?);
            self.space();
            if self.take(end) {
                return Some(values);
            }
            if !self.take(",") {
                return None;
            }
        }
    }
    pub(super) fn map(&mut self) -> Option<Value> {
        let mut entries = vec![];
        self.space();
        if self.take("]") {
            return Some(Value::Map(entries));
        }
        loop {
            let key = self.value()?;
            self.space();
            if !self.take("|->") {
                return None;
            }
            let value = self.value()?;
            entries.push((key, value));
            self.space();
            if self.take("]") {
                return Some(Value::Map(entries));
            }
            if !self.take(",") {
                return None;
            }
        }
    }
    pub(super) fn string(&mut self) -> Option<String> {
        if !self.take("\"") {
            return None;
        }
        let mut out = String::new();
        while let Some(character) = self.peek() {
            self.offset += character.len_utf8();
            match character {
                '"' => return Some(out),
                '\\' => {
                    let escaped = self.peek()?;
                    self.offset += escaped.len_utf8();
                    out.push(match escaped {
                        'n' => '\n',
                        'r' => '\r',
                        't' => '\t',
                        other => other,
                    });
                }
                other => out.push(other),
            }
        }
        None
    }
    pub(super) fn until(&mut self, stops: &[char]) -> &'_ str {
        let start = self.offset;
        while self.peek().is_some_and(|value| !stops.contains(&value)) {
            self.offset += self.peek().unwrap().len_utf8();
        }
        &self.text[start..self.offset]
    }
    pub(super) fn space(&mut self) {
        while self.peek().is_some_and(char::is_whitespace) {
            self.offset += self.peek().unwrap().len_utf8();
        }
    }
    pub(super) fn take(&mut self, value: &str) -> bool {
        if self.text[self.offset..].starts_with(value) {
            self.offset += value.len();
            true
        } else {
            false
        }
    }
    pub(super) fn peek(&self) -> Option<char> {
        self.text[self.offset..].chars().next()
    }
}

fn strip_outer(value: &str, open: char, close: char) -> Option<&str> {
    let value = value.trim();
    if value.starts_with(open) && value.ends_with(close) && balanced(&value[1..value.len() - 1]) {
        Some(&value[1..value.len() - 1])
    } else {
        None
    }
}

fn balanced(value: &str) -> bool {
    let mut depth = 0i32;
    let mut quoted = false;
    let mut escaped = false;
    for character in value.chars() {
        if quoted {
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == '"' {
                quoted = false;
            }
            continue;
        }
        match character {
            '"' => quoted = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0 && !quoted
}

pub(super) fn split_top_level(value: &str, separator: char) -> Vec<&str> {
    split_at(value, |text, index, depth, quoted| {
        !quoted && depth == 0 && text[index..].starts_with(separator)
    })
}

fn split_top_level_str<'a>(value: &'a str, separator: &str) -> Vec<&'a str> {
    split_at(value, |text, index, depth, quoted| {
        !quoted && depth == 0 && text[index..].starts_with(separator)
    })
}

fn split_at(value: &str, separator: impl Fn(&str, usize, i32, bool) -> bool) -> Vec<&str> {
    let mut parts = vec![];
    let mut start = 0;
    let mut depth = 0i32;
    let mut quoted = false;
    let mut escaped = false;
    let mut index = 0;
    while index < value.len() {
        let character = value[index..].chars().next().unwrap();
        if quoted {
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == '"' {
                quoted = false;
            }
        } else {
            match character {
                '"' => quoted = true,
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
        }
        if separator(value, index, depth, quoted) {
            parts.push(value[start..index].trim());
            let skip = if value[index..].starts_with("@@") || value[index..].starts_with(":>") {
                2
            } else {
                character.len_utf8()
            };
            index += skip;
            start = index;
            continue;
        }
        index += character.len_utf8();
    }
    parts.push(value[start..].trim());
    parts
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atoms(names: &[&str]) -> Vec<Value> {
        names
            .iter()
            .map(|name| Value::Atom((*name).into()))
            .collect()
    }

    #[test]
    fn a_model_value_ends_at_each_closing_delimiter() {
        assert_eq!(
            parse_value("<<Value_V, Value_W>>"),
            Value::Sequence(atoms(&["Value_V", "Value_W"]))
        );
        assert_eq!(
            parse_value("{<<Value_V>>, Value_W}"),
            Value::Set(vec![
                Value::Sequence(atoms(&["Value_V"])),
                Value::Atom("Value_W".into())
            ])
        );
        assert_eq!(
            parse_value("[f |-> <<Value_V>>, g |-> Value_W]"),
            Value::Map(vec![
                (
                    Value::Atom("f".into()),
                    Value::Sequence(atoms(&["Value_V"]))
                ),
                (Value::Atom("g".into()), Value::Atom("Value_W".into())),
            ])
        );
        assert_eq!(
            parse_value("(1 :> <<Value_V, Value_W>> @@ 2 :> Value_V)"),
            Value::Map(vec![
                (
                    Value::Int("1".into()),
                    Value::Sequence(atoms(&["Value_V", "Value_W"]))
                ),
                (Value::Int("2".into()), Value::Atom("Value_V".into())),
            ])
        );
    }
}
