use super::*;

pub(super) fn render_actions(out: &mut String, actions: &[ActionSummary]) {
    for (index, action) in actions.iter().enumerate() {
        if index > 0 {
            out.push('\n');
        }
        let mut name = action.name.clone();
        if !action.parameters.is_empty() {
            name.push_str(&format!("({})", action.parameters.join(", ")));
        }
        if action.env {
            name.push_str(" (env)");
        }
        out.push_str(&format!("  {name}\n"));
        let mut rows = card_rows(&action.card);
        if !action.reads.is_empty() {
            rows.push(Row::Rows(
                "reads",
                vec![Line::plain(&action.reads.join(", "))],
            ));
        }
        render_rows(out, "  ", &rows);
    }
}

pub(super) fn card_rows(items: &[CardItem]) -> Vec<Row> {
    let mut rows = Vec::<Row>::new();
    let mut writes = Vec::<&CardWrite>::new();
    let flush = |rows: &mut Vec<Row>, writes: &mut Vec<&CardWrite>| {
        if writes.is_empty() {
            return;
        }
        let target_width = writes
            .iter()
            .map(|write| width(&write.target))
            .max()
            .unwrap_or(0);
        let lines = writes
            .iter()
            .map(|write| Line {
                lead: format!(
                    "{}{} {} ",
                    write.target,
                    " ".repeat(target_width - width(&write.target)),
                    write.operator
                ),
                value: write.value.clone(),
                suffix: write
                    .via
                    .as_ref()
                    .map(|name| format!("  via {name}"))
                    .unwrap_or_default(),
                base: target_width + 1,
            })
            .collect();
        rows.push(Row::Rows("Δ", lines));
        writes.clear();
    };
    for item in items {
        if let CardItem::Write(write) = item {
            writes.push(write);
            continue;
        }
        flush(&mut rows, &mut writes);
        let label = match item {
            CardItem::Takes(_) => "takes",
            CardItem::Let(..) => "let",
            CardItem::Requires(_) => "requires",
            CardItem::Runs(_) => "runs",
            CardItem::Branch(label, items) => {
                rows.push(Row::Branch(format!("[{label}]"), card_rows(items)));
                continue;
            }
            CardItem::Write(_) => unreachable!(),
        };
        let text = item.text();
        match rows.last_mut() {
            Some(Row::Rows(last, lines)) if *last == label => lines.push(Line::plain(&text)),
            _ => rows.push(Row::Rows(label, vec![Line::plain(&text)])),
        }
    }
    flush(&mut rows, &mut writes);
    rows
}

pub(super) fn render_rows(out: &mut String, prefix: &str, rows: &[Row]) {
    for (index, row) in rows.iter().enumerate() {
        let last = index + 1 == rows.len();
        let connector = if last { "└─ " } else { "├─ " };
        let inner = format!("{prefix}{}", if last { "   " } else { "│  " });
        match row {
            Row::Rows(label, lines) => {
                let room = LINE_LIMIT.saturating_sub(width(&inner) + LABEL + 1);
                let mut first = true;
                for line in lines {
                    for content in layout(line, room) {
                        let text = if first {
                            format!(
                                "{prefix}{connector}{label}{}{content}",
                                " ".repeat(LABEL + 1 - width(label))
                            )
                        } else {
                            format!("{inner}{}{content}", " ".repeat(LABEL + 1))
                        };
                        first = false;
                        out.push_str(fit(&text).trim_end());
                        out.push('\n');
                    }
                }
            }
            Row::Branch(label, rows) => {
                out.push_str(&fit(&format!("{prefix}{connector}{label}")));
                out.push('\n');
                render_rows(out, &inner, rows);
            }
        }
    }
}

pub(super) fn layout(line: &Line, room: usize) -> Vec<String> {
    let whole = format!("{}{}{}", line.lead, line.value, line.suffix);
    if width(&whole) <= room {
        return vec![whole];
    }
    let Some((head, arguments)) = argument_list(&line.value) else {
        return vec![whole];
    };
    let indent = " ".repeat(line.base + 2);
    let mut lines = vec![format!("{}{head}(", line.lead)];
    for argument in arguments.iter().take(WRAPPED_ARGUMENTS) {
        lines.push(format!("{indent}{argument},"));
    }
    if arguments.len() > WRAPPED_ARGUMENTS {
        lines.push(format!(
            "{indent}… {} more",
            arguments.len() - WRAPPED_ARGUMENTS
        ));
    }
    lines.push(format!("{})", " ".repeat(line.base)) + &line.suffix);
    lines
}

pub(super) fn argument_list(value: &str) -> Option<(&str, Vec<&str>)> {
    let open = value.find('(')?;
    let head = &value[..open];
    if head.is_empty() || head.contains([' ', '{', '[', '"']) || !value.ends_with(')') {
        return None;
    }
    let inner = &value[open + 1..value.len() - 1];
    let mut arguments = Vec::new();
    let mut depth = 0i32;
    let mut quoted = false;
    let mut escaped = false;
    let mut start = 0;
    for (index, character) in inner.char_indices() {
        if quoted && escaped {
            escaped = false;
            continue;
        }
        if quoted && character == '\\' {
            escaped = true;
            continue;
        }
        match character {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => {
                depth -= 1;
                if depth < 0 {
                    return None;
                }
            }
            ',' if !quoted && depth == 0 => {
                arguments.push(inner[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    if depth != 0 || quoted {
        return None;
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        arguments.push(tail);
    }
    (!arguments.is_empty()).then_some((head, arguments))
}

#[cfg(test)]
mod tests {
    use super::argument_list;

    #[test]
    fn call_arguments_respect_escaped_quotes_and_backslashes() {
        for (call, expected) in [
            (r#"f("a\",b", c)"#, vec![r#""a\",b""#, "c"]),
            (r#"f("a\\", c)"#, vec![r#""a\\""#, "c"]),
            (
                r#"f("a\",[b]", g(1, 2), [3, 4])"#,
                vec![r#""a\",[b]""#, "g(1, 2)", "[3, 4]"],
            ),
        ] {
            assert_eq!(argument_list(call), Some(("f", expected)), "{call}");
        }
        assert!(argument_list(r#"f("unterminated\")"#).is_none());
    }
}
