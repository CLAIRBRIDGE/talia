use super::*;

pub fn string_literal(value: &str) -> String {
    let mut text = String::with_capacity(value.len() + 2);
    text.push('"');
    for character in value.chars() {
        match character {
            '\\' => text.push_str("\\\\"),
            '"' => text.push_str("\\\""),
            '\n' => text.push_str("\\n"),
            '\r' => text.push_str("\\r"),
            '\t' => text.push_str("\\t"),
            other => text.push(other),
        }
    }
    text.push('"');
    text
}

pub fn split_path(path: &str) -> Option<(&str, Vec<&str>)> {
    let root_end = path.find('[').unwrap_or(path.len());
    if root_end == 0 {
        return None;
    }
    let mut keys = Vec::new();
    let mut rest = &path[root_end..];
    while !rest.is_empty() {
        let inner = rest.strip_prefix('[')?;
        let end = key_end(inner)?;
        keys.push(&inner[..end]);
        rest = &inner[end + 1..];
    }
    Some((&path[..root_end], keys))
}

fn key_end(text: &str) -> Option<usize> {
    let mut depth = 0usize;
    let mut quoted = false;
    let mut escaped = false;
    for (offset, character) in text.char_indices() {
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
            '[' | '(' | '{' => depth += 1,
            ']' if depth == 0 => return Some(offset),
            ']' | ')' | '}' => depth = depth.checked_sub(1)?,
            _ => {}
        }
    }
    None
}

pub fn parse_key(text: &str) -> Option<Value> {
    let mut parser = KeyParser { text, offset: 0 };
    let value = parser.value()?;
    parser.space();
    (parser.offset == text.len()).then_some(value)
}

pub fn translate_path(path: &str, names: &crate::modules::NameTable) -> String {
    let Some((root, keys)) = split_path(path) else {
        return names.translate_text(path);
    };
    let mut text = names.translate_text(root);
    for key in keys {
        text.push('[');
        match parse_key(key) {
            Some(mut value) => {
                translate_value(&mut value, names);
                text.push_str(&value.human());
            }
            None => text.push_str(&names.translate_text(key)),
        }
        text.push(']');
    }
    text
}

struct KeyParser<'a> {
    text: &'a str,
    offset: usize,
}

impl<'a> KeyParser<'a> {
    fn value(&mut self) -> Option<Value> {
        self.space();
        match self.peek()? {
            '"' => self.string().map(Value::String),
            '(' => {
                self.offset += 1;
                let values = self.list(')')?;
                (values.len() > 1).then_some(Value::Tuple(values))
            }
            '[' => {
                self.offset += 1;
                self.list(']').map(Value::List)
            }
            '{' => {
                self.offset += 1;
                self.braced()
            }
            '-' | '0'..='9' => self.integer(),
            _ => self.named(),
        }
    }

    fn list(&mut self, close: char) -> Option<Vec<Value>> {
        let mut values = Vec::new();
        loop {
            self.space();
            if self.take(close) {
                return Some(values);
            }
            values.push(self.value()?);
            self.space();
            if !self.take(',') {
                self.space();
                return self.take(close).then_some(values);
            }
        }
    }

    fn braced(&mut self) -> Option<Value> {
        self.space();
        if self.take(':') {
            self.space();
            return self.take('}').then(|| Value::Map(vec![]));
        }
        if self.take('}') {
            return Some(Value::Set(vec![]));
        }
        let first = self.value()?;
        self.space();
        if !self.take(':') {
            let mut values = vec![first];
            if self.take(',') {
                values.extend(self.list('}')?);
            } else if !self.take('}') {
                return None;
            }
            return Some(Value::Set(values));
        }
        let mut entries = vec![(first, self.value()?)];
        loop {
            self.space();
            if self.take('}') {
                return Some(Value::Map(entries));
            }
            if !self.take(',') {
                return None;
            }
            let key = self.value()?;
            self.space();
            if !self.take(':') {
                return None;
            }
            entries.push((key, self.value()?));
        }
    }

    fn integer(&mut self) -> Option<Value> {
        let start = self.offset;
        self.take('-');
        let digits = self.offset;
        while self
            .peek()
            .is_some_and(|character| character.is_ascii_digit())
        {
            self.offset += 1;
        }
        (self.offset > digits).then(|| Value::Int(self.text[start..self.offset].into()))
    }

    fn named(&mut self) -> Option<Value> {
        let name = match self.name()? {
            "True" => return Some(Value::Bool(true)),
            "False" => return Some(Value::Bool(false)),
            name => name.to_string(),
        };
        if !self.take('(') {
            return Some(Value::Atom(name));
        }
        let start = self.offset;
        self.space();
        let field = self.name();
        self.space();
        if field.is_some() && self.take(':') {
            self.offset = start;
            let mut fields = Vec::new();
            loop {
                self.space();
                let field = self.name()?.to_string();
                self.space();
                if !self.take(':') {
                    return None;
                }
                fields.push((field, self.value()?));
                self.space();
                if self.take(')') {
                    return Some(Value::Record(name, fields));
                }
                if !self.take(',') {
                    return None;
                }
            }
        }
        self.offset = start;
        let payload = self.value()?;
        self.space();
        self.take(')')
            .then(|| Value::Record(name, vec![("value".into(), payload)]))
    }

    fn name(&mut self) -> Option<&'a str> {
        let start = self.offset;
        if !self
            .peek()
            .is_some_and(|character| character.is_ascii_alphabetic() || character == '_')
        {
            return None;
        }
        while self.peek().is_some_and(|character| {
            character.is_ascii_alphanumeric() || character == '_' || character == '.'
        }) {
            self.offset += 1;
        }
        let text: &'a str = self.text;
        Some(&text[start..self.offset])
    }

    fn string(&mut self) -> Option<String> {
        self.offset += 1;
        let text: &'a str = self.text;
        let mut value = String::new();
        let mut characters = text[self.offset..].char_indices();
        while let Some((index, character)) = characters.next() {
            match character {
                '"' => {
                    self.offset += index + 1;
                    return Some(value);
                }
                '\\' => value.push(match characters.next()?.1 {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '"' => '"',
                    '\\' => '\\',
                    _ => return None,
                }),
                other => value.push(other),
            }
        }
        None
    }

    fn space(&mut self) {
        while self.peek() == Some(' ') {
            self.offset += 1;
        }
    }

    fn take(&mut self, character: char) -> bool {
        if self.peek() == Some(character) {
            self.offset += character.len_utf8();
            true
        } else {
            false
        }
    }

    fn peek(&self) -> Option<char> {
        self.text[self.offset..].chars().next()
    }
}
