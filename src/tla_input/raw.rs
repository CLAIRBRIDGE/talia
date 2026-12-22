use super::Place;
use super::ast::{Expr, Module};
use super::lexer::{Token, lex};
use super::parser::{PResult, Parser};
use std::ops::Range;

mod index;
mod scan;
mod syntax;

pub(crate) use index::RawIndex;

pub(crate) use scan::Reader;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSpan {
    pub bytes: Range<usize>,
    pub at: Place,
}

#[derive(Clone, Debug)]
pub struct RawToken {
    pub token: Token,
    pub span: SourceSpan,
}

#[derive(Clone, Debug)]
pub struct RawName {
    pub text: String,
    pub span: SourceSpan,
}

#[derive(Clone, Debug)]
pub struct RawDeclaration {
    pub name: RawName,
    pub arity: usize,
    pub span: SourceSpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionForm {
    Named,
    Function,
    Prefix,
    Infix,
    Postfix,
}

#[derive(Clone, Debug)]
pub struct RawDefinition {
    pub name: RawName,
    pub params: Vec<RawDeclaration>,
    pub form: DefinitionForm,
    pub header: SourceSpan,
    pub body: RawExpr,
}

#[derive(Clone, Debug)]
pub struct RawStatement {
    pub keyword: RawName,
    pub name: Option<RawName>,
    pub header: SourceSpan,
    pub body: RawExpr,
    pub opaque: bool,
}

#[derive(Clone, Debug)]
pub struct RawExpr {
    pub span: SourceSpan,
    pub tokens: Range<usize>,
    pub parsed: Option<Expr>,
    pub labels: Vec<RawLabel>,
    pub selectors: Vec<RawSelector>,
    pub recursive: Vec<RawRecursive>,
}

#[derive(Clone, Debug)]
pub struct RawLabel {
    pub name: RawName,
    pub params: Vec<RawName>,
    pub header: SourceSpan,
    pub body: SourceSpan,
}

#[derive(Clone, Debug)]
pub struct RawSelector {
    pub base: RawName,
    pub arguments: Option<SourceSpan>,
    pub steps: Vec<RawSelection>,
    pub span: SourceSpan,
}

#[derive(Clone, Debug)]
pub struct RawSelection {
    pub spelling: String,
    pub span: SourceSpan,
    pub arguments: Option<SourceSpan>,
}

#[derive(Clone, Debug)]
pub struct RawRecursive {
    pub names: Vec<RawDeclaration>,
    pub span: SourceSpan,
}

#[derive(Clone, Debug)]
pub enum RawUnitKind {
    Declaration {
        variable: bool,
        names: Vec<RawDeclaration>,
    },
    Definition(RawDefinition),
    Instance(RawExpr),
    Recursive(Vec<RawDeclaration>),
    Assumption(RawStatement),
    Theorem(RawStatement),
    OpaqueProof,
    InnerModule(Box<RawModule>),
    UseHide {
        hide: bool,
    },
    Unparsed,
}

#[derive(Clone, Debug)]
pub struct RawUnit {
    pub kind: RawUnitKind,
    pub local: bool,
    pub span: SourceSpan,
    pub tokens: Range<usize>,
}

#[derive(Clone, Debug)]
pub struct RawModule {
    pub name: RawName,
    pub header: SourceSpan,
    pub extends: Vec<RawName>,
    pub units: Vec<RawUnit>,
    pub span: SourceSpan,
    pub tokens: Range<usize>,
}

#[derive(Clone, Debug)]
pub struct RawSource {
    pub file: String,
    pub text: String,
    pub tokens: Vec<RawToken>,
    pub modules: Vec<RawModule>,
    pub(crate) syntax: super::parser::RetainedSyntax,
    pub(crate) index: std::sync::OnceLock<Box<RawIndex>>,
    pub(crate) selectors:
        std::sync::OnceLock<std::collections::HashMap<(usize, usize), RawSelector>>,
}

impl RawSource {
    pub(crate) fn parse_semantic(file: &str, text: &str) -> PResult<Self> {
        Self::parse_columns(file, text, true)
    }

    pub fn parse(file: &str, text: &str) -> PResult<Self> {
        Self::parse_columns(file, text, false)
    }

    fn parse_columns(file: &str, text: &str, semantic: bool) -> PResult<Self> {
        let tokens = lex(file, text)?;
        let mut lines = vec![0];
        lines.extend(text.match_indices('\n').map(|(i, _)| i + 1));
        let starts: Vec<usize> = tokens
            .iter()
            .map(|t| {
                let line = lines[t.line - 1];
                line + text[line..]
                    .char_indices()
                    .nth(t.col - 1)
                    .expect("token column is inside the original source")
                    .0
            })
            .collect();
        let tokens = tokens
            .into_iter()
            .enumerate()
            .map(|(i, mut token)| {
                let start = starts[i];
                let next = starts.get(i + 1).copied().unwrap_or(text.len());
                let length = match &token.tok {
                    super::lexer::Tok::Comment(body) => 2 + body.len(),
                    _ => text[start..next]
                        .trim_end_matches(char::is_whitespace)
                        .len(),
                };
                let end = start + length;
                if semantic {
                    token.col = parser_column(text, start);
                }
                let span = SourceSpan {
                    bytes: start..end,
                    at: token.place(file),
                };
                RawToken { token, span }
            })
            .collect();
        let mut raw = Self {
            file: file.into(),
            text: text.into(),
            tokens,
            modules: Vec::new(),
            syntax: super::parser::RetainedSyntax::default(),
            index: std::sync::OnceLock::new(),
            selectors: std::sync::OnceLock::new(),
        };
        let (modules, syntax) = scan::modules(&raw);
        raw.modules = modules;
        raw.syntax = syntax;
        Ok(raw)
    }

    pub(crate) fn index(&self) -> &RawIndex {
        self.index.get_or_init(|| Box::new(RawIndex::new(self)))
    }

    pub fn slice(&self, span: &SourceSpan) -> &str {
        &self.text[span.bytes.clone()]
    }

    pub fn project(&self) -> PResult<Module> {
        Parser::new(
            &self.file,
            self.tokens.iter().map(|t| t.token.clone()).collect(),
        )
        .module()
    }

    pub fn project_module(&self, module: &RawModule) -> PResult<Module> {
        let tokens = self.tokens[module.tokens.clone()]
            .iter()
            .map(|t| t.token.clone())
            .collect();
        Parser::new(&self.file, tokens).module()
    }
}

pub(crate) fn parser_column(text: &str, end: usize) -> usize {
    text[..end]
        .rsplit('\n')
        .next()
        .unwrap_or("")
        .chars()
        .fold(1, |col, c| {
            col + if c == '\t' {
                8 - (col - 1) % 8
            } else {
                c.len_utf16()
            }
        })
}

#[cfg(test)]
#[path = "raw/tests.rs"]
mod s23_p01_raw;
