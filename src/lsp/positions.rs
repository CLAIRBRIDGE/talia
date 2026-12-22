use super::*;

pub(super) fn range_span(source: &SourceFile, span: &Span) -> Range {
    range_offsets(source, span.start, span.end)
}

pub(super) fn range_offsets(source: &SourceFile, start: usize, end: usize) -> Range {
    let index = source.index();
    let (start_line, start_character) = index.position(start);
    let (end_line, end_character) = index.position(end);
    Range {
        start: Position {
            line: start_line,
            character: start_character,
        },
        end: Position {
            line: end_line,
            character: end_character,
        },
    }
}
impl SourceFile {
    pub(super) fn index(&self) -> &TextIndex {
        self.index
            .get_or_init(|| std::rc::Rc::new(TextIndex::new(&self.text)))
    }
}
impl TextIndex {
    pub(super) fn new(text: &str) -> Self {
        let mut line_starts = vec![0];
        let mut offset = 0;
        let mut byte_units = vec![0; text.len() + 1];
        let mut unit_bytes = Vec::new();
        let mut byte_lines = vec![0];
        for (byte, character) in text.char_indices() {
            byte_units[byte] = offset;
            unit_bytes.extend(std::iter::repeat_n(byte, character.len_utf16()));
            if character == '\n' {
                byte_lines.push(byte + 1);
            }
            offset += character.len_utf16();
            if character == '\n' {
                line_starts.push(offset);
            }
        }
        byte_units[text.len()] = offset;
        unit_bytes.push(text.len());
        let mut code = Vec::with_capacity(text.len() + 1);
        let (mut quoted, mut escaped, mut comment) = (false, false, false);
        for byte in text.bytes() {
            code.push(!quoted && !comment);
            if byte == b'\n' {
                quoted = false;
                escaped = false;
                comment = false;
            } else if comment {
            } else if quoted {
                if escaped {
                    escaped = false;
                } else if byte == b'\\' {
                    escaped = true;
                } else if byte == b'"' {
                    quoted = false;
                }
            } else if byte == b'"' {
                quoted = true;
            } else if byte == b'#' {
                comment = true;
            }
        }
        code.push(!quoted && !comment);
        Self {
            byte_units,
            unit_bytes,
            byte_lines,
            code,
            line_starts,
            length: offset,
        }
    }

    pub(super) fn byte(&self, units: usize) -> usize {
        self.unit_bytes
            .get(units)
            .copied()
            .unwrap_or(self.byte_units.len() - 1)
    }
    pub(super) fn units(&self, byte: usize) -> usize {
        self.byte_units[byte]
    }
    pub(super) fn line_start(&self, byte: usize) -> usize {
        self.byte_lines[self.byte_lines.partition_point(|start| *start <= byte) - 1]
    }
    pub(super) fn is_code(&self, byte: usize) -> bool {
        self.code[byte]
    }
    pub(super) fn position(&self, offset: usize) -> (usize, usize) {
        let offset = offset.min(self.length);
        let line = self.line_starts.partition_point(|start| *start <= offset) - 1;
        (line, offset - self.line_starts[line])
    }

    pub(super) fn offset(&self, line: usize, character: usize) -> Option<usize> {
        let start = *self.line_starts.get(line)?;
        let end = self
            .line_starts
            .get(line + 1)
            .copied()
            .unwrap_or(self.length);
        Some((start + character).min(end))
    }
}

pub(super) fn utf16_to_byte(text: &str, target: usize) -> usize {
    let mut offset = 0;
    for (byte, character) in text.char_indices() {
        if offset >= target {
            return byte;
        }
        let next = offset + character.len_utf16();
        if next > target {
            return byte;
        }
        offset = next;
    }
    text.len()
}

pub(super) fn byte_to_utf16(text: &str, byte: usize) -> usize {
    text[..byte].encode_utf16().count()
}

pub(super) fn token_at(text: &str, line: usize, character: usize) -> Option<Token> {
    let index = TextIndex::new(text);
    let offset = index.offset(line, character)?;
    let mut byte = utf16_to_byte(text, offset);
    let bytes = text.as_bytes();
    if (byte == bytes.len() || !bytes[byte].is_ascii_alphanumeric() && bytes[byte] != b'_')
        && byte > 0
        && (bytes[byte - 1].is_ascii_alphanumeric() || bytes[byte - 1] == b'_')
    {
        byte -= 1;
    }
    if byte < bytes.len() && (!bytes[byte].is_ascii_alphanumeric() && bytes[byte] != b'_') {
        for operator in LANGUAGE_OPERATORS {
            let first = byte.saturating_sub(operator.len().saturating_sub(1));
            for candidate in first..=byte {
                if text.get(candidate..candidate + operator.len()) == Some(*operator) {
                    return Some(Token {
                        text: (*operator).into(),
                        start: byte_to_utf16(text, candidate),
                        end: byte_to_utf16(text, candidate + operator.len()),
                    });
                }
            }
        }
        return None;
    }
    if byte >= bytes.len() {
        return None;
    }
    let mut start = byte;
    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        start -= 1;
    }
    let mut end = byte + 1;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    Some(Token {
        text: text[start..end].into(),
        start: byte_to_utf16(text, start),
        end: byte_to_utf16(text, end),
    })
}

pub(super) fn find_word(source: &SourceFile, word: &str, after: usize) -> Option<Token> {
    let bytes = source.text.as_bytes();
    let needle = word.as_bytes();
    let mut at = source.index().byte(after);
    while at + needle.len() <= bytes.len() {
        if &bytes[at..at + needle.len()] == needle
            && (at == 0 || !is_word(bytes[at - 1]))
            && (at + needle.len() == bytes.len() || !is_word(bytes[at + needle.len()]))
            && source.index().is_code(at)
        {
            return Some(Token {
                text: word.into(),
                start: source.index().units(at),
                end: source.index().units(at + needle.len()),
            });
        }
        at += 1;
    }
    None
}

pub(super) fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

pub(super) fn is_code_byte(text: &str, target: usize) -> bool {
    let line_start = text.as_bytes()[..target]
        .iter()
        .rposition(|byte| *byte == b'\n')
        .map_or(0, |position| position + 1);
    let bytes = text.as_bytes();
    let mut quoted = false;
    let mut escaped = false;
    let mut at = line_start;
    while at < target {
        if !quoted && bytes.get(at) == Some(&b'#') {
            return false;
        }
        if quoted {
            if escaped {
                escaped = false;
            } else if bytes[at] == b'\\' {
                escaped = true;
            } else if bytes[at] == b'"' {
                quoted = false;
            }
        } else if bytes[at] == b'"' {
            quoted = true;
        }
        at += 1;
    }
    !quoted
}
