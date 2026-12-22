use super::*;

pub(super) fn is_block_word(value: &str) -> bool {
    matches!(
        value,
        "action"
            | "all"
            | "any"
            | "case"
            | "choose"
            | "else"
            | "fn"
            | "if"
            | "init"
            | "invariant"
            | "maps"
            | "next"
            | "reach"
            | "scenario"
            | "spec"
            | "temporal"
            | "type"
            | "when"
    )
}

pub(super) fn matching_open(value: &str) -> Option<char> {
    match value {
        "}" => Some('{'),
        ")" => Some('('),
        "]" => Some('['),
        _ => None,
    }
}

pub(super) fn split_lines(source: &str) -> Vec<String> {
    source.split_inclusive('\n').map(str::to_owned).collect()
}

pub(super) fn trim_end_horizontal(value: &str) -> &str {
    value.trim_end_matches([' ', '\t'])
}

pub(super) fn trim_start_horizontal(value: &str) -> &str {
    value.trim_start_matches([' ', '\t'])
}

pub(super) fn entries(
    source: &str,
    tokens: &[Token],
) -> Result<(Vec<String>, BTreeMap<usize, Entry>), FormatError> {
    let lines = split_lines(source);
    let mut opaque = std::collections::BTreeSet::new();
    let mut by_line: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (identity, token) in tokens.iter().enumerate() {
        if token.end_line != token.line {
            opaque.extend(token.line..=token.end_line);
        }
        if token.kind != TokenKind::Comment {
            by_line.entry(token.line).or_default().push(identity);
        }
    }

    let mut stack: Vec<Frame> = Vec::new();
    let mut header: Vec<String> = Vec::new();
    let mut found = BTreeMap::new();
    for (identity, token) in tokens.iter().enumerate() {
        if matches!(token.kind, TokenKind::Comment | TokenKind::String) {
            continue;
        }
        let value = token.text.as_str();
        if let Some(open) = matching_open(value) {
            if stack.last().is_none_or(|frame| frame.symbol != open) {
                return Err(FormatError::new(format!(
                    "line {}: unmatched {value}",
                    token.line + 1
                )));
            }
            stack.pop();
            if value == "}" {
                header.clear();
            }
            continue;
        }
        if matches!(value, "{" | "(" | "[") {
            let symbol = value.chars().next().unwrap();
            let kind = if symbol == '{' {
                let kind = header
                    .iter()
                    .rev()
                    .find(|word| is_block_word(word))
                    .cloned()
                    .unwrap_or_default();
                header.clear();
                kind
            } else {
                String::new()
            };
            stack.push(Frame {
                symbol,
                kind,
                identity,
                line: token.line,
            });
            continue;
        }

        let curly: Vec<_> = stack.iter().filter(|frame| frame.symbol == '{').collect();
        let block = curly.last().copied();
        let code = &by_line[&token.line];
        let role = if value == "="
            && (matches!(tokens[code[0]].text.as_str(), "let" | "const" | "derived")
                || block.is_some_and(|frame| {
                    matches!(frame.kind.as_str(), "maps" | "next" | "scenario")
                        || curly.iter().any(|frame| frame.kind == "init")
                })) {
            Some(
                if matches!(tokens[code[0]].text.as_str(), "let" | "const" | "derived") {
                    Role::Binding
                } else {
                    Role::StateValue
                },
            )
        } else if value == "|->" && curly.iter().any(|frame| frame.kind == "init") {
            Some(Role::StateValue)
        } else if value == "->"
            && block.is_some_and(|frame| frame.kind == "case")
            && block.is_some_and(|frame| {
                stack
                    .last()
                    .is_some_and(|top| top.identity == frame.identity)
            })
            && !code.iter().any(|index| {
                let candidate = &tokens[*index];
                candidate.text == "fn" && candidate.column < token.column
            })
        {
            Some(Role::Case)
        } else if value == "-->" {
            Some(Role::Transition)
        } else {
            None
        };

        if let Some(role) = role
            && !found.contains_key(&token.line)
            && !opaque.contains(&token.line)
            && code[0] != identity
            && *code.last().unwrap() != identity
            && block.is_none_or(|frame| frame.line < token.line)
            && !code.iter().any(|index| {
                let candidate = &tokens[*index];
                matches!(candidate.text.as_str(), "{" | "}") && candidate.column < token.column
            })
        {
            let line = &lines[token.line];
            let prefix = trim_end_horizontal(&line[..token.byte_column]).to_string();
            let suffix =
                trim_start_horizontal(&line[token.byte_column + value.len()..]).to_string();
            let indent =
                line[..line.len() - line.trim_start_matches([' ', '\t']).len()].to_string();
            found.insert(
                token.line,
                Entry {
                    line: token.line,
                    key: EntryKey {
                        curly: curly.iter().map(|frame| frame.identity).collect(),
                        depth: stack
                            .iter()
                            .filter(|frame| frame.symbol != '{')
                            .map(|frame| frame.symbol)
                            .collect(),
                        indent,
                        role,
                    },
                    prefix,
                    operator: value.into(),
                    suffix,
                },
            );
        }
        header.push(value.into());
    }

    if let Some(frame) = stack.last() {
        return Err(FormatError::new(format!(
            "line {}: unclosed {}",
            frame.line + 1,
            frame.symbol
        )));
    }
    Ok((lines, found))
}

pub(super) fn expanded_width(value: &str) -> usize {
    let mut width = 0;
    for character in value.chars() {
        if character == '\t' {
            width += 8 - width % 8;
        } else {
            width += 1;
        }
    }
    width
}

pub(super) fn flush_group(lines: &mut [String], group: &mut Vec<Entry>) {
    if group.is_empty() {
        return;
    }
    let width = group
        .iter()
        .map(|entry| expanded_width(&entry.prefix))
        .max()
        .unwrap();
    for entry in group.drain(..) {
        let padding = " ".repeat(width - expanded_width(&entry.prefix) + 1);
        lines[entry.line] = format!(
            "{}{}{} {}",
            entry.prefix, padding, entry.operator, entry.suffix
        );
    }
}

pub(super) fn indent_function_clauses(lines: &mut [String]) {
    for line in lines {
        let trimmed = line.trim_start_matches([' ', '\t']);
        if trimmed.starts_with("requires ") || trimmed.starts_with("decreases ") {
            *line = format!("  {trimmed}");
        }
    }
}

pub(super) fn format_pass(source: &str) -> Result<String, FormatError> {
    let tokens = lex(source)?;
    let (mut lines, found) = entries(source, &tokens)?;
    let mut group = Vec::new();
    for row in 0..lines.len() {
        let entry = found.get(&row);
        if entry.is_none()
            || group
                .last()
                .is_some_and(|last: &Entry| entry.unwrap().key != last.key)
        {
            flush_group(&mut lines, &mut group);
        }
        if let Some(entry) = entry {
            group.push(entry.clone());
        }
    }
    flush_group(&mut lines, &mut group);
    indent_function_clauses(&mut lines);
    indent_blocks(&wrap_tuples(&wrap_binder_lists(&lines.concat())))
}
