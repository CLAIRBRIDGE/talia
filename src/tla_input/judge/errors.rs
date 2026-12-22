use super::*;

const ADMITTED: &[&str] = &[
    "map lookup key is absent",
    "list index is out of range",
    "list.first requires a non-empty list",
    "list.rest requires a non-empty list",
    "list.max requires a non-empty list",
    "list.min requires a non-empty list",
    "list.remove_at index is out of range",
    "list.longest_common_prefix requires a non-empty set",
    "set.max requires a non-empty set",
    "set.min requires a non-empty set",
    "pick has no element to choose (empty set)",
    "choose has no candidates (empty choice)",
    "division requires a positive divisor",
    "modulo requires a positive divisor",
    "power requires a non-negative exponent",
    "0 ^ 0 is undefined",
    crate::explore::NATIVE_INTEGER_LIMIT,
    "assumption is false",
];

pub(super) fn evaluation(detail: &str) -> bool {
    let Some(message) = runtime_message(detail) else {
        return false;
    };
    let located = detail.strip_prefix("ToolError: ").unwrap_or(detail);
    let located = located
        .strip_prefix("the search stopped at a runtime error: ")
        .unwrap_or(located);
    let rest = located.strip_prefix("Talia ").unwrap_or_default();
    let mut parts = rest.splitn(4, ':');
    let file = parts.next().unwrap_or_default();
    let line = parts.next().and_then(|line| line.parse::<u64>().ok());
    let column = parts.next().and_then(|column| column.parse::<u64>().ok());
    let model = message.starts_with("reached unreachable:")
        || ((message.starts_with("call to '") || message.starts_with("recursive call to '"))
            && message.contains("' violates requires"))
        || measure(detail)
        || ADMITTED.iter().any(|text| message.starts_with(text));
    (file.ends_with(".tal") || file.ends_with(".tla"))
        && line.is_some_and(|line| line > 0)
        && column.is_some_and(|column| column > 0)
        && model
}

pub(super) fn measure(detail: &str) -> bool {
    let Some(message) = runtime_message(detail) else {
        return false;
    };
    message.starts_with("recursive call to '")
        && (message.contains("' does not decrease")
            || message.contains("' has a negative decreases measure")
            || message.contains("' does not structurally shrink parameter '"))
}

#[cfg(test)]
mod inventory_tests;

pub(super) fn tlc_recursion(detail: &str) -> bool {
    detail.contains("StackOverflowError")
        || detail.contains("The error probably occurred when evaluating a recursive function")
}

pub(super) fn runtime_message(detail: &str) -> Option<&str> {
    let detail = detail.strip_prefix("ToolError: ").unwrap_or(detail);
    let detail = detail
        .strip_prefix("the search stopped at a runtime error: ")
        .unwrap_or(detail);
    let rest = detail.strip_prefix("Talia ")?;
    let mut parts = rest.splitn(4, ':');
    let _file = parts.next()?;
    parts.next()?.parse::<u64>().ok()?;
    parts.next()?.parse::<u64>().ok()?;
    let message = parts.next()?.strip_prefix(' ')?;
    Some(
        message
            .strip_suffix("; this result is what it found before the stop")
            .unwrap_or(message),
    )
}

fn located<'a>(text: &'a str, extension: &str) -> Option<(Value, &'a str)> {
    let marker = format!(".{extension}:");
    let (file, rest) = text.split_once(&marker)?;
    let (line, rest) = rest.split_once(':')?;
    let line = line.parse::<u64>().ok()?;
    let module = Path::new(file).file_name()?.to_str()?;
    Some((json!({"module": module, "line": line}), rest))
}

pub(super) fn native_place(detail: &str) -> Value {
    for word in detail.split_whitespace() {
        if let Some((place, _)) = located(word.trim_matches('"'), "tla") {
            return place;
        }
    }
    Value::Null
}

pub(super) fn tlc_place(detail: &str) -> Value {
    let mut place = Value::Null;
    for (at, _) in detail.match_indices(['l', 'L']) {
        if !detail[at..].starts_with("line ") && !detail[at..].starts_with("Line ") {
            continue;
        }
        if detail[..at].ends_with("to ") {
            continue;
        }
        let rest = &detail[at + "line ".len()..];
        let Some((line, tail)) = rest.split_once(',') else {
            continue;
        };
        let Ok(line) = line.parse::<u64>() else {
            continue;
        };
        let tail = tail.lines().next().unwrap_or_default();
        let Some((_, tail)) = tail
            .split_once("of module ")
            .or_else(|| tail.split_once("in "))
        else {
            continue;
        };
        let module: String = tail
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        if !module.is_empty() {
            place = json!({"module": module, "line": line});
        }
    }
    place
}
