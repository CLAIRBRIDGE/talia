mod lexer;
use lexer::lex;
mod wrapping;
use wrapping::{wrap_binder_lists, wrap_tuples};
mod indent;
use indent::indent_blocks;
mod alignment;
use alignment::{expanded_width, format_pass, matching_open, split_lines};
mod checked;
pub use checked::format_checked;
mod instance_key;

mod files;
pub use files::run;

use std::{
    collections::BTreeMap,
    fmt, fs,
    fs::OpenOptions,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process,
    sync::atomic::{AtomicU64, Ordering},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatError(String);

impl FormatError {
    fn new(message: impl Into<String>) -> Self {
        Self(message.into())
    }
}

impl fmt::Display for FormatError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(formatter)
    }
}

impl std::error::Error for FormatError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind {
    Comment,
    Keyword,
    String,
    Word,
    Operator,
    Other,
}

pub const LANGUAGE_KEYWORDS: &[&str] = &[
    "action",
    "always",
    "assume",
    "assert",
    "case",
    "choose",
    "const",
    "derived",
    "decreases",
    "env",
    "eventually",
    "fair",
    "False",
    "fn",
    "for",
    "use",
    "as",
    "pub",
    "if",
    "in",
    "init",
    "inst",
    "invariant",
    "let",
    "notin",
    "else",
    "next",
    "param",
    "reach",
    "refines",
    "require",
    "requires",
    "scenario",
    "spec",
    "state",
    "step",
    "symmetric",
    "unreachable",
    "temporal",
    "True",
    "type",
    "update",
    "when",
];

pub const LANGUAGE_OPERATORS: &[&str] = &[
    "notin",
    "|->",
    "<=>",
    "=>",
    "->",
    "==",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "??",
    "..",
    "=",
    "|",
    "<",
    ">",
    "+",
    "-",
    "*",
    "//",
    "%",
    "^",
    "!",
    "?",
    "union",
    "intersect",
    "subseteq",
    "in",
];

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token {
    kind: TokenKind,
    text: String,
    line: usize,
    column: usize,
    byte_column: usize,
    end_line: usize,
}

#[derive(Clone, Debug)]
struct Frame {
    symbol: char,
    kind: String,
    identity: usize,
    line: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Role {
    Binding,
    StateValue,
    Case,
    Transition,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct EntryKey {
    curly: Vec<usize>,
    depth: Vec<char>,
    indent: String,
    role: Role,
}

#[derive(Clone, Debug)]
struct Entry {
    line: usize,
    key: EntryKey,
    prefix: String,
    operator: String,
    suffix: String,
}

const LINE_WIDTH: usize = 100;
const INDENT_WIDTH: usize = 2;

#[derive(Clone, Copy)]
struct IndentFrame {
    symbol: char,
    block: bool,
    indent: usize,
}

fn normalize_use_all(source: &str) -> String {
    source
        .split_inclusive('\n')
        .map(|line| {
            let (body, newline) = line
                .strip_suffix('\n')
                .map_or((line, ""), |body| (body, "\n"));
            let (code, comment) = body
                .find('#')
                .map_or((body, ""), |at| (&body[..at], &body[at..]));
            let Some(open) = code.rfind('{') else {
                return line.to_string();
            };
            let Some(close) = code[open + 1..].find('}').map(|at| open + 1 + at) else {
                return line.to_string();
            };
            if code.trim_start().starts_with("use ")
                && code[open + 1..close].trim() == "*"
                && code[close + 1..].trim().is_empty()
            {
                format!(
                    "{}*{}{}{}",
                    &code[..open],
                    if comment.is_empty() { "" } else { " " },
                    comment,
                    newline
                )
            } else {
                line.to_string()
            }
        })
        .collect()
}

fn normalize_instance_equals(source: &str) -> Result<String, FormatError> {
    let tokens = lex(source)?;
    let mut lines = split_lines(source);
    let instance_lines = tokens
        .iter()
        .filter(|token| token.text == "inst")
        .map(|token| token.line)
        .collect::<std::collections::BTreeSet<_>>();
    let mut equals = BTreeMap::<usize, Vec<usize>>::new();
    for token in &tokens {
        if token.text == "=" && instance_lines.contains(&token.line) {
            equals
                .entry(token.line)
                .or_default()
                .push(token.byte_column);
        }
    }
    for (line, mut offsets) in equals {
        offsets.sort_unstable_by(|left, right| right.cmp(left));
        for offset in offsets {
            let text = &mut lines[line];
            let mut start = offset;
            while start > 0 && matches!(text.as_bytes()[start - 1], b' ' | b'\t') {
                start -= 1;
            }
            let mut end = offset + 1;
            while end < text.len() && matches!(text.as_bytes()[end], b' ' | b'\t') {
                end += 1;
            }
            text.replace_range(start..end, " = ");
        }
    }
    Ok(lines.concat())
}

pub fn format_source(source: &str) -> Result<String, FormatError> {
    let mut result = normalize_instance_equals(&normalize_use_all(source))?;
    let tokens = lex(&result)?;
    let mut converged = false;
    for _ in 0..4 {
        let formatted = format_pass(&result)?;
        if formatted == result {
            converged = true;
            break;
        }
        result = formatted;
    }
    if !converged && format_pass(&result)? != result {
        return Err(FormatError::new("formatting did not converge"));
    }
    let after = lex(&result)?;
    if tokens
        .iter()
        .map(|token| (token.kind, token.text.as_str()))
        .ne(after.iter().map(|token| (token.kind, token.text.as_str())))
    {
        return Err(FormatError::new("formatting would change source tokens"));
    }
    Ok(result)
}

static TEMPORARY_SERIAL: AtomicU64 = AtomicU64::new(0);

#[cfg(test)]
mod tests;
