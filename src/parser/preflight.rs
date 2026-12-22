use super::*;

pub(super) fn raw_line_break_in_string(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut string = None;
    let mut escaped = false;
    let mut comment = false;
    for (index, byte) in bytes.iter().copied().enumerate() {
        if comment {
            if byte == b'\n' {
                comment = false;
            }
        } else if let Some(open) = string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                string = None;
            } else if byte == b'\n' {
                return Some(open);
            }
        } else if byte == b'"' {
            string = Some(index);
        } else if byte == b'#' {
            comment = true;
        }
    }
    None
}

pub(super) fn collapse_deep_parentheses(text: &str) -> Cow<'_, str> {
    let bytes = text.as_bytes();
    let mut matching = vec![None; bytes.len()];
    let mut stack = Vec::new();
    let mut string = false;
    let mut escaped = false;
    let mut comment = false;
    let mut index = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        if comment {
            if byte == b'\n' {
                comment = false;
            }
        } else if string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                string = false;
            }
        } else if byte == b'"' {
            string = true;
        } else if byte == b'#' {
            comment = true;
        } else if byte == b'(' {
            stack.push(index);
        } else if byte == b')'
            && let Some(open) = stack.pop()
        {
            matching[open] = Some(index);
        }
        index += 1;
    }

    let mut collapsed = None;
    let mut open = 0;
    while open < bytes.len() {
        if bytes[open] != b'(' || matching[open].is_none() {
            open += 1;
            continue;
        }
        let mut end = open + 1;
        while bytes.get(end) == Some(&b'(') && matching[end].is_some() {
            end += 1;
        }
        let count = end - open;
        if count > 64 {
            let outer_close = matching[open].unwrap();
            let consecutive =
                (0..count).all(|offset| matching[open + offset] == Some(outer_close - offset));
            if consecutive {
                let output = collapsed.get_or_insert_with(|| bytes.to_vec());
                let previous = bytes[..open]
                    .iter()
                    .rposition(|byte| !byte.is_ascii_whitespace())
                    .map(|index| bytes[index]);
                let call_like = previous.is_some_and(|byte| {
                    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b')' | b']' | b'\'')
                });
                let inner_close = outer_close + 1 - count;
                if call_like {
                    output[open + 1..end - 1].fill(b' ');
                    output[inner_close + 1..outer_close].fill(b' ');
                } else {
                    output[open + 1..end].fill(b' ');
                    output[inner_close..outer_close].fill(b' ');
                }
            }
        }
        open = end;
    }
    collapsed.map_or(Cow::Borrowed(text), |bytes| {
        Cow::Owned(String::from_utf8(bytes).expect("parenthesis normalization preserves UTF-8"))
    })
}

pub(super) fn collection_after_case_arrow(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut offset = 0;
    let mut string = false;
    let mut escaped = false;
    let mut comment = false;
    while offset + 1 < bytes.len() {
        let byte = bytes[offset];
        if comment {
            if byte == b'\n' {
                comment = false;
            }
            offset += 1;
            continue;
        }
        if string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                string = false;
            }
            offset += 1;
            continue;
        }
        if byte == b'"' {
            string = true;
            offset += 1;
            continue;
        }
        if byte == b'#' {
            comment = true;
            offset += 1;
            continue;
        }
        if bytes[offset..].starts_with(b"->") {
            let mut open = offset + 2;
            loop {
                while bytes.get(open).is_some_and(u8::is_ascii_whitespace) {
                    open += 1;
                }
                if bytes.get(open) != Some(&b'#') {
                    break;
                }
                open += 1;
                while bytes.get(open).is_some_and(|byte| *byte != b'\n') {
                    open += 1;
                }
            }
            if bytes.get(open) == Some(&b'{') {
                let mut depth = 1usize;
                let mut index = open + 1;
                let mut string = false;
                let mut escaped = false;
                let mut comment = false;
                let mut comma = false;
                while index < bytes.len() && depth > 0 {
                    let byte = bytes[index];
                    if comment {
                        if byte == b'\n' {
                            comment = false;
                        }
                    } else if string {
                        if escaped {
                            escaped = false;
                        } else if byte == b'\\' {
                            escaped = true;
                        } else if byte == b'"' {
                            string = false;
                        }
                    } else if byte == b'"' {
                        string = true;
                    } else if byte == b'#' {
                        comment = true;
                    } else if matches!(byte, b'{' | b'[' | b'(') {
                        depth += 1;
                    } else if matches!(byte, b'}' | b']' | b')') {
                        depth -= 1;
                    } else if byte == b',' && depth == 1 {
                        comma = true;
                    }
                    index += 1;
                }
                let mut after = index;
                while bytes.get(after).is_some_and(u8::is_ascii_whitespace) {
                    after += 1;
                }
                if comma && bytes.get(after) != Some(&b']') {
                    return Some(open);
                }
            }
        }
        offset += 1;
    }
    None
}

pub(super) fn collection_after_pipe(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut offset = 0;
    let mut string = false;
    let mut escaped = false;
    let mut comment = false;
    while offset < bytes.len() {
        let byte = bytes[offset];
        if comment {
            if byte == b'\n' {
                comment = false;
            }
            offset += 1;
            continue;
        }
        if string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                string = false;
            }
            offset += 1;
            continue;
        }
        if byte == b'"' {
            string = true;
            offset += 1;
            continue;
        }
        if byte == b'#' {
            comment = true;
            offset += 1;
            continue;
        }
        if byte == b'|' && bytes.get(offset + 1) == Some(&b'|') {
            offset += 2;
            continue;
        }
        if byte != b'|' {
            offset += 1;
            continue;
        }
        let mut open = offset
            + if bytes.get(offset..offset + 3) == Some(b"|->") {
                3
            } else {
                1
            };
        loop {
            while bytes.get(open).is_some_and(u8::is_ascii_whitespace) {
                open += 1;
            }
            if bytes.get(open) != Some(&b'#') {
                break;
            }
            open += 1;
            while bytes.get(open).is_some_and(|byte| *byte != b'\n') {
                open += 1;
            }
        }
        if bytes.get(open) != Some(&b'{') {
            offset += 1;
            continue;
        }
        let mut depth = 1usize;
        let mut index = open + 1;
        let mut inner_string = false;
        let mut inner_escaped = false;
        let mut inner_comment = false;
        while index < bytes.len() {
            let byte = bytes[index];
            if inner_comment {
                if byte == b'\n' {
                    inner_comment = false;
                }
            } else if inner_string {
                if inner_escaped {
                    inner_escaped = false;
                } else if byte == b'\\' {
                    inner_escaped = true;
                } else if byte == b'"' {
                    inner_string = false;
                }
            } else if byte == b'"' {
                inner_string = true;
            } else if byte == b'#' {
                inner_comment = true;
            } else if matches!(byte, b'{' | b'[' | b'(') {
                depth += 1;
            } else if matches!(byte, b'}' | b']' | b')') {
                depth -= 1;
                if depth == 0 {
                    if text[open + 1..index].trim().is_empty() {
                        return Some(open);
                    }
                    break;
                }
            } else if byte == b',' && depth == 1 {
                return Some(open);
            }
            index += 1;
        }
        offset += 1;
    }
    None
}

pub(super) fn reject_slash(source: &Source<'_>, text: &str) -> Result<()> {
    let bytes = text.as_bytes();
    let mut index = 0;
    let mut string = false;
    let mut escaped = false;
    let mut comment = false;
    let mut line_start = 0;
    while index < bytes.len() {
        let byte = bytes[index];
        if comment {
            if byte == b'\n' {
                comment = false;
                line_start = index + 1;
            }
        } else if string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                string = false;
            }
        } else if byte == b'\n' {
            line_start = index + 1;
        } else if byte == b'"' {
            string = true;
        } else if byte == b'#' {
            comment = true;
        } else if byte == b'/' && bytes.get(index + 1) == Some(&b'/') {
            index += 2;
            continue;
        } else if byte == b'/' && bytes.get(index + 1) != Some(&b'/') {
            if text[line_start..index].trim_start().starts_with("use ") {
                index += 1;
                continue;
            }
            return Err(source
                .range(index, index + 1)
                .error("Talia has no `/`; write `a // b` for division that rounds down"));
        }
        index += 1;
    }
    Ok(())
}
