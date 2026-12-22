use super::tla;
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Written {
    pub(crate) name: String,
    pub(crate) string: bool,
}

pub(crate) fn first_written(text: &str) -> Vec<Written> {
    let bytes = text.as_bytes();
    let mut seen = HashSet::new();
    let mut names = vec![];
    let mut intern = |name: String, string: bool| {
        if seen.insert(name.clone()) {
            names.push(Written { name, string });
        }
    };
    let mut at = 0;
    while at < bytes.len() {
        let byte = bytes[at];
        if text[at..].starts_with("\\*") {
            at += text[at..].find('\n').unwrap_or(text.len() - at);
        } else if text[at..].starts_with("(*") {
            at += text[at..].find("*)").map_or(text.len() - at, |end| end + 2);
        } else if byte == b'"' {
            let mut name = String::new();
            at += 1;
            while at < bytes.len() && bytes[at] != b'"' {
                if bytes[at] == b'\\' && at + 1 < bytes.len() {
                    at += 1;
                }
                let character = text[at..].chars().next().unwrap();
                name.push(character);
                at += character.len_utf8();
            }
            at += 1;
            intern(name, true);
        } else if byte == b'\\' {
            at += 1;
            while at < bytes.len() && bytes[at].is_ascii_alphabetic() {
                at += 1;
            }
        } else if byte.is_ascii_alphabetic() || byte == b'_' {
            let start = at;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
            intern(text[start..at].to_owned(), false);
        } else if byte.is_ascii_digit() {
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
        } else {
            at += 1;
        }
    }
    names
}

pub(super) fn compared_names(module: &tla::Module) -> BTreeSet<String> {
    let mut messages = HashSet::new();
    for node in &module.expressions {
        if let tla::Kind::Call(function, arguments) = &node.kind
            && matches!(
                module.expressions[function.0].kind,
                tla::Kind::Builtin(tla::Builtin::Assert)
            )
            && let Some(message) = arguments.get(1)
        {
            messages.insert(message.0);
            if let tla::Kind::Tuple(parts) = &module.expressions[message.0].kind {
                messages.extend(parts.iter().map(|part| part.0));
            }
        }
    }
    let mut names = BTreeSet::new();
    for (index, node) in module.expressions.iter().enumerate() {
        match &node.kind {
            tla::Kind::Literal(tla::Literal::String(name)) if !messages.contains(&index) => {
                names.insert(name.clone());
            }
            tla::Kind::Field(_, name) => {
                names.insert(name.clone());
            }
            tla::Kind::Record(fields)
            | tla::Kind::RecordSet(fields)
            | tla::Kind::Except { fields, .. } => {
                names.extend(fields.iter().map(|(name, _)| name.clone()));
            }
            _ => {}
        }
    }
    for fields in module.records.values() {
        names.extend(fields.iter().map(|(name, _)| name.clone()));
    }
    for constructors in module.record_constructors.values() {
        for fields in constructors.values() {
            names.extend(fields.iter().map(|(name, _)| name.clone()));
        }
    }
    names
}

pub(super) fn keep(
    target: &mut tla::Module,
    baseline: &tla::Module,
    baseline_text: &str,
    text: &str,
) -> bool {
    let compared = compared_names(baseline);
    let wanted = first_written(baseline_text)
        .into_iter()
        .filter(|written| compared.contains(&written.name))
        .collect::<Vec<_>>();
    let names = wanted
        .iter()
        .map(|written| written.name.as_str())
        .collect::<HashSet<_>>();
    let actual = first_written(text)
        .into_iter()
        .filter(|written| names.contains(written.name.as_str()))
        .map(|written| written.name)
        .collect::<Vec<_>>();
    if wanted.iter().map(|written| &written.name).eq(actual.iter()) {
        return false;
    }
    let origin = target.expressions[0].origin.clone();
    let values = wanted
        .into_iter()
        .map(|written| {
            if written.string {
                target.push(
                    tla::Kind::Literal(tla::Literal::String(written.name)),
                    &origin,
                )
            } else {
                let zero = target.push(tla::Kind::Literal(tla::Literal::Int("0".into())), &origin);
                target.push(tla::Kind::Record(vec![(written.name, zero)]), &origin)
            }
        })
        .collect();
    let value = target.push(tla::Kind::Tuple(values), &origin);
    let name = super::core::SymbolId(target.symbols.len());
    target.symbols.push(tla::Symbol {
        source_name: "TaliaNameOrder".into(),
        generated_name: "TaliaNameOrder".into(),
        origin,
        ty: None,
        signature: None,
    });
    target.definitions.insert(
        0,
        tla::Definition {
            name,
            parameters: vec![],
            value,
            authored: false,
            assume: false,
        },
    );
    true
}

pub(super) fn before_tag(text: &str, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    for written in first_written(text) {
        if written.name == "tag" {
            return false;
        }
        if names.contains(&written.name) {
            return true;
        }
    }
    false
}
