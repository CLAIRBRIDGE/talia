use super::super::{Place, Refusal};
use super::error;

type R<T> = Result<T, Refusal>;

#[derive(Clone, Debug, PartialEq)]
pub(super) enum T {
    Name(String),
    Int(i64),
    Str(String),
    Sym(&'static str),
    End,
}

#[derive(Clone, Debug)]
pub(super) struct Tk {
    pub t: T,
    pub start: usize,
    pub end: usize,
    pub at: Place,
}

const SYMBOLS: &[&str] = &[
    "<<>>", "->", "..", "(", ")", "[", "]", ",", ":", "?", "|", "=", "+", "-", "*", ".",
];

pub(super) fn lex(text: &str, from: usize, start: &Place) -> R<Vec<Tk>> {
    let (mut line, mut col) = (start.line, start.col);
    let place = |line, col| Place {
        file: start.file.clone(),
        line,
        col,
    };
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    let step = |c: char, line: &mut usize, col: &mut usize| {
        if c == '\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
    };
    while i < chars.len() && chars[i].0 < from {
        step(chars[i].1, &mut line, &mut col);
        i += 1;
    }
    while i < chars.len() {
        let (offset, c) = chars[i];
        let at = place(line, col);
        let rest = &text[offset..];
        let (t, length) = if c.is_whitespace() {
            step(c, &mut line, &mut col);
            i += 1;
            continue;
        } else if c == '#' {
            let length = rest.find('\n').unwrap_or(rest.len());
            (None, rest[..length].chars().count())
        } else if c.is_alphabetic() || c == '_' {
            let length = rest
                .find(|x: char| !(x.is_alphanumeric() || x == '_' || x == '!'))
                .unwrap_or(rest.len());
            (
                Some(T::Name(rest[..length].into())),
                rest[..length].chars().count(),
            )
        } else if c.is_ascii_digit() {
            let length = rest
                .find(|x: char| !x.is_ascii_digit())
                .unwrap_or(rest.len());
            let value = rest[..length]
                .parse()
                .map_err(|_| error(&at, "the integer is too large"))?;
            (Some(T::Int(value)), length)
        } else if c == '"' {
            let Some(close) = rest[1..].find('"') else {
                return Err(error(&at, "the string is not closed"));
            };
            let value = &rest[1..1 + close];
            (Some(T::Str(value.into())), value.chars().count() + 2)
        } else if let Some(symbol) = SYMBOLS.iter().find(|symbol| rest.starts_with(**symbol)) {
            (Some(T::Sym(symbol)), symbol.len())
        } else {
            return Err(error(&at, format!("unexpected character {c:?} in a type")));
        };
        let end_offset = chars.get(i + length).map_or(text.len(), |(o, _)| *o);
        for _ in 0..length {
            step(chars[i].1, &mut line, &mut col);
            i += 1;
        }
        if let Some(t) = t {
            tokens.push(Tk {
                t,
                start: offset,
                end: end_offset,
                at,
            });
        }
    }
    tokens.push(Tk {
        t: T::End,
        start: text.len(),
        end: text.len(),
        at: place(line, col),
    });
    Ok(tokens)
}
