use super::*;

pub(super) fn binder_range(line: &str) -> Option<(usize, usize)> {
    let candidates = ["all ", "any "]
        .into_iter()
        .filter_map(|marker| line.find(marker).map(|offset| (offset + marker.len(), '{')))
        .chain(
            line.find("choose ")
                .map(|offset| (offset + "choose ".len(), '{')),
        )
        .chain(
            line.find(" for ")
                .map(|offset| (offset + " for ".len(), '|')),
        );
    for (start, wanted) in candidates {
        let mut stack = Vec::new();
        for (relative, character) in line[start..].char_indices() {
            match character {
                '{' if stack.is_empty() && wanted == '{' => {
                    let end = start + relative;
                    if line[start..end].contains(" in ") {
                        return Some((start, end));
                    }
                    break;
                }
                '(' | '[' | '{' => stack.push(character),
                ')' | ']' | '}' if !stack.is_empty() => {
                    stack.pop();
                }
                '|' if stack.is_empty() && wanted == '|' => {
                    let end = start + relative;
                    if line[start..end].contains(" in ") {
                        return Some((start, end));
                    }
                    break;
                }
                '}' if stack.is_empty() && wanted == '|' && line[..start].contains(" for ") => {
                    let end = start + relative;
                    if line[start..end].contains(" in ") {
                        return Some((start, end));
                    }
                    break;
                }
                _ => {}
            }
        }
    }
    None
}

pub(super) fn binder_commas(value: &str) -> Vec<usize> {
    let mut stack = Vec::new();
    let mut commas = Vec::new();
    for (offset, character) in value.char_indices() {
        match character {
            '(' | '[' | '{' => stack.push(character),
            ')' | ']' | '}' => {
                stack.pop();
            }
            ',' if stack.is_empty() => commas.push(offset),
            _ => {}
        }
    }
    commas
}

pub(super) fn wrap_binder_line(line: &str) -> String {
    if expanded_width(line.trim_end_matches(['\r', '\n'])) <= LINE_WIDTH || line.contains('#') {
        return line.into();
    }
    let Some((start, end)) = binder_range(line) else {
        return line.into();
    };
    let binders = &line[start..end];
    let commas = binder_commas(binders);
    if commas.is_empty() {
        return line.into();
    }
    let newline = if line.ends_with("\r\n") { "\r\n" } else { "\n" };
    let indent = " ".repeat(expanded_width(&line[..start]));
    let mut output = line[..start].to_string();
    let mut item_start = 0;
    for comma in commas {
        output.push_str(binders[item_start..comma].trim());
        output.push(',');
        output.push_str(newline);
        output.push_str(&indent);
        item_start = comma + 1;
    }
    output.push_str(binders[item_start..].trim());
    output.push(' ');
    output.push_str(line[end..].trim_start_matches([' ', '\t']));
    output
}

pub(super) fn wrap_binder_lists(source: &str) -> String {
    split_lines(source)
        .into_iter()
        .map(|line| wrap_binder_line(&line))
        .collect()
}

pub(super) fn tuple_range(line: &str) -> Option<(usize, usize, Vec<usize>)> {
    let mut stack = Vec::new();
    for (offset, character) in line.char_indices() {
        match character {
            '(' => stack.push(offset),
            ')' => {
                let open = stack.pop()?;
                let previous = line[..open].trim_end().chars().next_back();
                if previous.is_some_and(|character| {
                    character.is_alphanumeric() || matches!(character, '_' | ')' | ']')
                }) {
                    continue;
                }
                let commas = binder_commas(&line[open + 1..offset]);
                if !commas.is_empty() {
                    return Some((
                        open,
                        offset,
                        commas.into_iter().map(|comma| open + 1 + comma).collect(),
                    ));
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn wrap_tuple_line(line: &str) -> String {
    if expanded_width(line.trim_end_matches(['\r', '\n'])) <= LINE_WIDTH || line.contains('#') {
        return line.into();
    }
    let Some((open, close, commas)) = tuple_range(line) else {
        return line.into();
    };
    let newline = if line.ends_with("\r\n") { "\r\n" } else { "\n" };
    let indent = " ".repeat(expanded_width(&line[..=open]) + 1);
    let closing_indent = " ".repeat(expanded_width(&line[..open]));
    let mut output = line[..=open].to_string();
    output.push_str(newline);
    output.push_str(&indent);
    let mut item_start = open + 1;
    for comma in commas {
        output.push_str(line[item_start..comma].trim());
        output.push(',');
        output.push_str(newline);
        output.push_str(&indent);
        item_start = comma + 1;
    }
    output.push_str(line[item_start..close].trim());
    output.push_str(newline);
    output.push_str(&closing_indent);
    output.push_str(&line[close..]);
    output
}

pub(super) fn wrap_tuples(source: &str) -> String {
    split_lines(source)
        .into_iter()
        .map(|line| wrap_tuple_line(&line))
        .collect()
}
