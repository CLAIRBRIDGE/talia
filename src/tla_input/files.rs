fn header(line: &str) -> Option<&str> {
    let rest = line.trim_start().strip_prefix("----")?;
    let rest = rest.trim_start_matches('-').trim_start();
    let rest = rest.strip_prefix("MODULE")?;
    let name = rest
        .trim_start()
        .split(|c: char| !(c.is_alphanumeric() || c == '_'));
    let name = name.into_iter().next()?;
    (!name.is_empty()).then_some(name)
}

fn end(line: &str) -> bool {
    line.trim_start().starts_with("====")
}

pub fn module_text(text: &str, name: Option<&str>) -> Option<String> {
    let lines: Vec<&str> = text.split('\n').collect();
    let start = lines.iter().position(|line| match (header(line), name) {
        (Some(found), Some(wanted)) => found == wanted,
        (Some(_), None) => true,
        _ => false,
    })?;
    let mut depth = 0usize;
    let mut stop = lines.len();
    for (index, line) in lines.iter().enumerate().skip(start) {
        if header(line).is_some() {
            depth += 1;
        } else if end(line) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                stop = index + 1;
                break;
            }
        }
    }
    let mut out = String::with_capacity(text.len());
    for (index, line) in lines.iter().enumerate() {
        if index > 0 {
            out.push('\n');
        }
        if (start..stop).contains(&index) {
            out.push_str(line);
        }
    }
    Some(out)
}

fn headers(text: &str) -> Vec<(&str, usize)> {
    let mut depth = 0usize;
    let mut out = Vec::new();
    for line in text.split('\n') {
        if let Some(name) = header(line) {
            out.push((name, depth));
            depth += 1;
        } else if end(line) {
            depth = depth.saturating_sub(1);
        }
    }
    out
}

pub fn holds_module(text: &str, name: &str) -> bool {
    headers(text)
        .into_iter()
        .skip(1)
        .any(|(found, depth)| depth == 0 && found == name)
}

pub fn holds_nested(text: &str, name: &str) -> bool {
    headers(text)
        .into_iter()
        .any(|(found, depth)| depth > 0 && found == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn notes_before_the_header_are_blank_and_later_modules_are_found() {
        let text = "notes with `backquotes`\n---- MODULE A ----\nx == 1\n====\n---- MODULE B ----\ny == 2\n====\n";
        assert_eq!(
            module_text(text, None).unwrap(),
            "\n---- MODULE A ----\nx == 1\n====\n\n\n\n"
        );
        assert_eq!(
            module_text(text, Some("B")).unwrap(),
            "\n\n\n\n---- MODULE B ----\ny == 2\n====\n"
        );
        let nested = "---- MODULE A ----\n---- MODULE N ----\n====\nx == 1\n====\nprose ` here\n";
        assert_eq!(
            module_text(nested, None).unwrap(),
            "---- MODULE A ----\n---- MODULE N ----\n====\nx == 1\n====\n\n"
        );
        assert!(holds_module(text, "B"));
        assert!(!holds_module(nested, "N") && holds_nested(nested, "N"));
        assert!(!holds_module(text, "A"));
        assert!(module_text(text, Some("C")).is_none());
    }
}
