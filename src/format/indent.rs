use super::*;

pub(super) fn is_expression_block_word(value: &str) -> bool {
    matches!(value, "all" | "any" | "else" | "fn" | "if" | "maps")
}

pub(super) fn is_continuation_operator(value: &str) -> bool {
    matches!(
        value,
        "|->"
            | "<=>"
            | "=>"
            | "->"
            | "=="
            | "!="
            | "<="
            | ">="
            | "&&"
            | "||"
            | "??"
            | "="
            | "|"
            | "<"
            | ">"
            | "+"
            | "-"
            | "*"
            | "//"
            | "%"
            | "^"
            | "union"
            | "intersect"
            | "subseteq"
            | "in"
    )
}

pub(super) fn line_indent(line: &str) -> usize {
    expanded_width(&line[..line.len() - line.trim_start_matches([' ', '\t']).len()])
}

pub(super) fn set_line_indent(line: &mut String, indent: usize) {
    let content = line.len() - line.trim_start_matches([' ', '\t']).len();
    line.replace_range(..content, &" ".repeat(indent));
}

pub(super) fn indent_blocks(source: &str) -> Result<String, FormatError> {
    let tokens = lex(source)?;
    let mut lines = split_lines(source);
    let mut indents = lines
        .iter()
        .map(|line| line_indent(line))
        .collect::<Vec<_>>();
    let mut stack: Vec<IndentFrame> = Vec::new();
    let mut header: Vec<String> = Vec::new();
    let mut previous_line = None;
    let mut previous_code = None;

    for token in &tokens {
        let value = token.text.as_str();
        if previous_line != Some(token.line) {
            let continuation = token.kind != TokenKind::Comment
                && previous_code
                    .as_deref()
                    .is_some_and(is_continuation_operator);
            let desired = if continuation {
                None
            } else if value == "}" {
                stack
                    .last()
                    .filter(|frame| frame.symbol == '{' && frame.block)
                    .map(|frame| frame.indent)
            } else {
                stack
                    .last()
                    .filter(|frame| frame.symbol == '{' && frame.block)
                    .map(|frame| frame.indent + INDENT_WIDTH)
            };
            if let Some(indent) = desired {
                set_line_indent(&mut lines[token.line], indent);
                indents[token.line] = indent;
            }
            previous_line = Some(token.line);
        }

        if matches!(token.kind, TokenKind::Comment | TokenKind::String) {
            continue;
        }
        previous_code = Some(value.to_string());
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
            let block = symbol == '{'
                && (header
                    .last()
                    .is_some_and(|word| matches!(word.as_str(), "|" | "|->" | "->"))
                    || header
                        .iter()
                        .rev()
                        .any(|word| is_expression_block_word(word)));
            stack.push(IndentFrame {
                symbol,
                block,
                indent: indents[token.line],
            });
            if symbol == '{' {
                header.clear();
            }
            continue;
        }
        header.push(value.into());
    }

    if let Some(frame) = stack.last() {
        return Err(FormatError::new(format!("unclosed {}", frame.symbol)));
    }
    Ok(lines.concat())
}
