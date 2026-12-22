use super::*;

pub(super) fn is_word_start(character: char) -> bool {
    character == '_' || character.is_alphabetic()
}

pub(super) fn is_word_rest(character: char) -> bool {
    character == '_' || character.is_alphanumeric()
}

pub(super) fn next_character(source: &str, offset: usize) -> Option<(char, usize)> {
    source[offset..]
        .chars()
        .next()
        .map(|character| (character, character.len_utf8()))
}

pub(super) fn position_after(
    text: &str,
    line: usize,
    column: usize,
    byte_column: usize,
) -> (usize, usize, usize) {
    if let Some(last_newline) = text.rfind('\n') {
        (
            line + text.bytes().filter(|byte| *byte == b'\n').count(),
            text[last_newline + 1..].chars().count(),
            text.len() - last_newline - 1,
        )
    } else {
        (
            line,
            column + text.chars().count(),
            byte_column + text.len(),
        )
    }
}

pub(super) fn lex(source: &str) -> Result<Vec<Token>, FormatError> {
    let mut tokens = Vec::new();
    let mut offset = 0;
    let mut line = 0;
    let mut column = 0;
    let mut byte_column = 0;
    while offset < source.len() {
        let start = offset;
        let start_line = line;
        let start_column = column;
        let start_byte_column = byte_column;
        let (first, first_len) = next_character(source, offset).expect("valid source offset");
        let kind = if first.is_whitespace() {
            offset += first_len;
            while offset < source.len() {
                let (character, length) = next_character(source, offset).unwrap();
                if !character.is_whitespace() {
                    break;
                }
                offset += length;
            }
            None
        } else if first == '#' {
            offset += first_len;
            while offset < source.len() {
                let (character, length) = next_character(source, offset).unwrap();
                if character == '\r' || character == '\n' {
                    break;
                }
                offset += length;
            }
            Some(TokenKind::Comment)
        } else if first == '"' {
            offset += first_len;
            let mut closed = false;
            while offset < source.len() {
                let (character, length) = next_character(source, offset).unwrap();
                offset += length;
                if character == '\\' {
                    if offset < source.len() {
                        let (_, escaped_length) = next_character(source, offset).unwrap();
                        offset += escaped_length;
                    }
                } else if character == '"' {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(FormatError::new(format!(
                    "line {}: unterminated string",
                    start_line + 1
                )));
            }
            Some(TokenKind::String)
        } else if is_word_start(first) {
            offset += first_len;
            while offset < source.len() {
                let (character, length) = next_character(source, offset).unwrap();
                if !is_word_rest(character) {
                    break;
                }
                offset += length;
            }
            let word = &source[start..offset];
            Some(if LANGUAGE_KEYWORDS.contains(&word) {
                TokenKind::Keyword
            } else {
                TokenKind::Word
            })
        } else if let Some(operator) = LANGUAGE_OPERATORS
            .iter()
            .find(|operator| source[offset..].starts_with(**operator))
        {
            offset += operator.len();
            Some(TokenKind::Operator)
        } else {
            offset += first_len;
            Some(TokenKind::Other)
        };
        let text = &source[start..offset];
        let (end_line, end_column, end_byte_column) =
            position_after(text, line, column, byte_column);
        if let Some(kind) = kind {
            tokens.push(Token {
                kind,
                text: text.into(),
                line: start_line,
                column: start_column,
                byte_column: start_byte_column,
                end_line,
            });
        }
        line = end_line;
        column = end_column;
        byte_column = end_byte_column;
    }
    Ok(tokens)
}
