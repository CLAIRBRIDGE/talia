use super::tlc_output::Message;

const ASSERT: &str = "The first argument of Assert evaluated to FALSE; the second argument was:";

pub(super) fn has_located_error(messages: &[Message<'_>]) -> bool {
    messages
        .iter()
        .any(|message| message.severity == 1 && located_text(message.body).is_some())
}

pub(super) fn located_text(body: &str) -> Option<String> {
    located_text_with(body, &|value| value.to_string())
}

pub(super) fn located_error(
    messages: &[Message<'_>],
    value: &dyn Fn(&str) -> String,
) -> Option<String> {
    messages
        .iter()
        .filter(|message| message.severity == 1)
        .find_map(|message| located_text_with(message.body, value))
}

fn located_text_with(body: &str, value: &dyn Fn(&str) -> String) -> Option<String> {
    let start = body.find(ASSERT)? + ASSERT.len();
    let argument = body[start..].trim_start();
    let text = if argument.starts_with("<<") {
        tuple_text(argument, value)?
    } else {
        string_value(argument)?.0
    };
    let text = text.replace(crate::artifact::TLA_BACKTICK, "`");
    let rest = text.strip_prefix("Talia ")?;
    let fields: Vec<_> = rest.split(':').collect();
    fields
        .windows(3)
        .any(|parts| {
            !parts[0].is_empty()
                && parts[1].parse::<usize>().is_ok()
                && parts[2].parse::<usize>().is_ok()
        })
        .then_some(text)
}

fn string_value(text: &str) -> Option<(String, usize)> {
    let mut characters = text.strip_prefix('"')?.char_indices();
    let mut out = String::new();
    loop {
        match characters.next()? {
            (at, '"') => return Some((out, at + 2)),
            (_, '\\') => out.push(match characters.next()?.1 {
                'n' => '\n',
                't' => '\t',
                'r' => '\r',
                'f' => '\u{c}',
                other => other,
            }),
            (_, other) => out.push(other),
        }
    }
}

fn tuple_text(text: &str, value: &dyn Fn(&str) -> String) -> Option<String> {
    let mut rest = text.strip_prefix("<<")?;
    let mut out = String::new();
    for position in 0.. {
        rest = rest.trim_start();
        let used = if position % 2 == 0 {
            let (text, used) = string_value(rest)?;
            out.push_str(&text);
            used
        } else {
            let used = value_length(rest)?;
            out.push_str(&value(rest[..used].trim_end()));
            used
        };
        rest = rest[used..].trim_start();
        if let Some(after) = rest.strip_prefix(',') {
            rest = after;
        } else {
            rest.strip_prefix(">>")?;
            return (position % 2 == 0).then_some(out);
        }
    }
    None
}

fn value_length(text: &str) -> Option<usize> {
    let mut depth = 0usize;
    let mut at = 0;
    while let Some(rest) = text.get(at..).filter(|rest| !rest.is_empty()) {
        if rest.starts_with('"') {
            at += string_value(rest)?.1;
            continue;
        }
        if rest.starts_with("<<") || rest.starts_with(">>") {
            if rest.starts_with(">>") {
                if depth == 0 {
                    return Some(at);
                }
                depth -= 1;
            } else {
                depth += 1;
            }
            at += 2;
            continue;
        }
        let character = rest.chars().next()?;
        match character {
            '{' | '[' | '(' => depth += 1,
            '}' | ']' | ')' => depth = depth.checked_sub(1)?,
            ',' if depth == 0 => return Some(at),
            _ => {}
        }
        at += character.len_utf8();
    }
    None
}

pub(super) fn plain_text(body: &str) -> String {
    const MARK: &str = "@!@!@";
    let mut out = String::new();
    let mut rest = body;
    while let Some(start) = rest.find(MARK) {
        let after = &rest[start + MARK.len()..];
        let end = (after.starts_with("STARTMSG ") || after.starts_with("ENDMSG "))
            .then(|| after.find(MARK))
            .flatten();
        out.push_str(&rest[..start]);
        match end {
            Some(end) => {
                out.push(' ');
                rest = &after[end + MARK.len()..];
            }
            None => {
                out.push_str(MARK);
                rest = after;
            }
        }
    }
    out.push_str(rest);
    one_line(&out)
}

fn one_line(value: &str) -> String {
    value.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub(super) fn name_generated_modules(text: &str, modules: &[&str]) -> String {
    let mut text = text.to_string();
    for module in modules {
        text = replace_named(
            &text,
            &format!("of module {module}"),
            |_| true,
            |found| found.replacen("of module", "of the generated module", 1),
        );
        text = replace_named(
            &text,
            &format!(" in {module}"),
            |before| {
                let digits = before.trim_end_matches(|c: char| c.is_ascii_digit());
                digits.len() < before.len() && digits.ends_with("column ")
            },
            |found| found.replacen(" in ", " in the generated module ", 1),
        );
    }
    text
}

fn replace_named(
    text: &str,
    pattern: &str,
    before: impl Fn(&str) -> bool,
    replace: impl Fn(&str) -> String,
) -> String {
    let mut out = String::new();
    let mut rest = text;
    let mut seen = 0;
    while let Some(start) = rest.find(pattern) {
        let end = start + pattern.len();
        let ends_name = rest[end..]
            .chars()
            .next()
            .is_none_or(|next| !next.is_alphanumeric() && next != '_');
        out.push_str(&rest[..start]);
        if ends_name && before(&text[..seen + start]) {
            out.push_str(&replace(pattern));
        } else {
            out.push_str(pattern);
        }
        seen += end;
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const ASSUME_BODY: &str = "Evaluating assumption line 4, col 8 to line 4, col 67 of module Model failed.\n@!@!@STARTMSG 2132:0 @!@!@\nThe first argument of Assert evaluated to FALSE; the second argument was:\n\"Talia a\\\"b\\\\c.tal:4:19: assumption is false\"\n@!@!@ENDMSG 2132 @!@!@";
    const INVARIANT_BODY: &str = "Evaluating invariant def_p failed.\n@!@!@STARTMSG 2132:0 @!@!@\nThe first argument of Assert evaluated to FALSE; the second argument was:\n\"Talia f.tal:16:29: division requires a positive divisor\"\n@!@!@ENDMSG 2132 @!@!@";
    const ACTION_BODY: &str = "The first argument of Assert evaluated to FALSE; the second argument was:\n\"Talia talia:dyadic:9:3: division requires a positive divisor\"";
    const OVERFLOW_BODY: &str =
        "@!@!@STARTMSG 2178:0 @!@!@\nOverflow when computing 50000*50000\n@!@!@ENDMSG 2178 @!@!@";
    const FALSE_BODY: &str = "Assumption line 3, col 8 to line 3, col 12 of module Model is false.";
    const EVALUATION_BODY: &str = "Evaluating assumption line 3, col 8 to line 3, col 19 of module Model failed.\nAttempted to apply tuple\n<<1>>\nto integer 3 which is out of domain.";
    const NESTED_BODY: &str = "The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n0. Line 4, column 9 to line 4, column 25 in Model\n1. Line 4, column 13 to line 4, column 25 in Model_b";

    #[test]
    fn a_located_assert_gives_the_talia_text_alone() {
        assert_eq!(
            located_text(ASSUME_BODY).as_deref(),
            Some("Talia a\"b\\c.tal:4:19: assumption is false")
        );
        assert_eq!(
            located_text(INVARIANT_BODY).as_deref(),
            Some("Talia f.tal:16:29: division requires a positive divisor")
        );
        assert_eq!(
            located_text(ACTION_BODY).as_deref(),
            Some("Talia talia:dyadic:9:3: division requires a positive divisor")
        );
        let backtick = ACTION_BODY.replace("talia:dyadic", "a\\fb.tal");
        assert_eq!(
            located_text(&backtick).as_deref(),
            Some("Talia a`b.tal:9:3: division requires a positive divisor")
        );
    }

    const TUPLE_BODY: &str = "Evaluating assumption line 3, col 8 to line 3, col 279 of module Model failed.\nThe first argument of Assert evaluated to FALSE; the second argument was:\n<< \"Talia m.tal:1:1: assumption is false; inst cells[\",\n   0,\n   \"] at main.tal:3:1, then inst inner[\",\n   \"Mode.Idle\",\n   \"] at o.tal:2:1, then assume ok at m.tal:4:1\" >>";

    #[test]
    fn a_tuple_message_joins_its_texts_and_values() {
        assert_eq!(
            located_text(TUPLE_BODY).as_deref(),
            Some(
                "Talia m.tal:1:1: assumption is false; inst cells[0] at main.tal:3:1, then inst inner[\"Mode.Idle\"] at o.tal:2:1, then assume ok at m.tal:4:1"
            )
        );
        let shown = |value: &str| value.trim_matches('"').replace("Mode.", "");
        let messages = [Message {
            code: 2132,
            severity: 1,
            body: TUPLE_BODY,
        }];
        assert_eq!(
            located_error(&messages, &shown).as_deref(),
            Some(
                "Talia m.tal:1:1: assumption is false; inst cells[0] at main.tal:3:1, then inst inner[Idle] at o.tal:2:1, then assume ok at m.tal:4:1"
            )
        );
        assert_eq!(value_length("<<1, {2, 3}>>, \"x\""), Some(13));
        assert_eq!(value_length("[a |-> \">>\"] >>"), Some(13));
        let odd = "The first argument of Assert evaluated to FALSE; the second argument was:\n<<\"Talia m.tal:1:1: x\", 0>>";
        assert_eq!(located_text(odd), None);
        assert_eq!(located_text(&TUPLE_BODY[..TUPLE_BODY.len() - 3]), None);
    }

    #[test]
    fn an_assert_with_no_talia_place_is_not_located() {
        let internal = INVARIANT_BODY.replace("Talia f.tal:16:29: ", "talia internal: ");
        assert_eq!(located_text(&internal), None);
        let unplaced = INVARIANT_BODY.replace("f.tal:16:29: ", "");
        assert_eq!(located_text(&unplaced), None);
        assert_eq!(located_text(OVERFLOW_BODY), None);
        assert_eq!(located_text(EVALUATION_BODY), None);
    }

    #[test]
    fn an_error_with_no_talia_text_keeps_the_words_of_tlc_without_markers() {
        assert_eq!(
            plain_text(OVERFLOW_BODY),
            "Overflow when computing 50000*50000"
        );
        let internal = INVARIANT_BODY.replace("Talia f.tal:16:29: ", "talia internal: ");
        assert_eq!(
            plain_text(&internal),
            "Evaluating invariant def_p failed. The first argument of Assert evaluated to FALSE; the second argument was: \"talia internal: division requires a positive divisor\""
        );
        assert_eq!(plain_text("a @!@!@ b"), "a @!@!@ b");
    }

    #[test]
    fn a_place_in_a_generated_module_says_so() {
        let modules = ["Model", "Model_b"];
        assert_eq!(
            name_generated_modules(FALSE_BODY, &modules),
            "Assumption line 3, col 8 to line 3, col 12 of the generated module Model is false."
        );
        assert_eq!(
            name_generated_modules(&plain_text(EVALUATION_BODY), &modules),
            "Evaluating assumption line 3, col 8 to line 3, col 19 of the generated module Model failed. Attempted to apply tuple <<1>> to integer 3 which is out of domain."
        );
        assert_eq!(
            name_generated_modules(&plain_text(NESTED_BODY), &modules),
            "The error occurred when TLC was evaluating the nested expressions at the following positions: 0. Line 4, column 9 to line 4, column 25 in the generated module Model 1. Line 4, column 13 to line 4, column 25 in the generated module Model_b"
        );
        let other = "line 5, col 1 to line 5, col 9 of module TLC; of module Models; in Model";
        assert_eq!(name_generated_modules(other, &modules), other);
    }
}
