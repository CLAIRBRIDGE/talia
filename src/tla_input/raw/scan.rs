use super::*;
use crate::tla_input::{lexer::Tok, parser::ParsedUnit};

pub(crate) struct Reader<'a> {
    pub source: &'a RawSource,
    pub sig: std::borrow::Cow<'a, [usize]>,
}

pub(super) fn modules(
    source: &RawSource,
) -> (Vec<RawModule>, super::super::parser::RetainedSyntax) {
    let r = Reader::new(source);
    let mut found = Vec::new();
    let mut parser = r.parser();
    let mut at = 0;
    while at < r.sig.len() {
        if r.module_start(at) {
            let (module, end) = r.module(at, &mut parser);
            found.push(module);
            at = end;
        } else {
            at += 1;
        }
    }
    (found, parser.retained.take().unwrap())
}

impl<'a> Reader<'a> {
    pub fn new(source: &'a RawSource) -> Self {
        Self {
            source,
            sig: std::borrow::Cow::Borrowed(&source.index().reader),
        }
    }

    pub fn within(source: &'a RawSource, bytes: &Range<usize>) -> Self {
        let index = source.index();
        let range = index.reader_within(&source.tokens, bytes);
        Self {
            source,
            sig: std::borrow::Cow::Borrowed(&index.reader[range]),
        }
    }

    pub(crate) fn parser(&self) -> Parser {
        Parser::retaining(
            &self.source.file,
            self.sig
                .iter()
                .map(|i| self.source.tokens[*i].token.clone())
                .collect(),
        )
    }

    pub fn token(&self, at: usize) -> Option<&Token> {
        self.sig.get(at).map(|i| &self.source.tokens[*i].token)
    }

    pub fn word(&self, at: usize, word: &str) -> bool {
        self.token(at).is_some_and(|t| t.is_word(word))
    }

    pub fn op(&self, at: usize, op: &str) -> bool {
        self.token(at).is_some_and(|t| t.is_op(op))
    }

    pub fn range(&self, start: usize, end: usize) -> Range<usize> {
        let first = self
            .sig
            .get(start)
            .copied()
            .unwrap_or(self.source.tokens.len());
        let last = if end > start {
            self.sig[end - 1] + 1
        } else {
            first
        };
        first..last
    }

    pub fn span(&self, start: usize, end: usize) -> SourceSpan {
        let range = self.range(start, end);
        if let Some(first) = self.source.tokens.get(range.start) {
            let stop = if range.is_empty() {
                first.span.bytes.start
            } else {
                self.source.tokens[range.end - 1].span.bytes.end
            };
            SourceSpan {
                bytes: first.span.bytes.start..stop,
                at: first.span.at.clone(),
            }
        } else {
            let end = self.source.text.len();
            let line = self.source.text.bytes().filter(|b| *b == b'\n').count() + 1;
            let col = self
                .source
                .text
                .rsplit('\n')
                .next()
                .unwrap_or("")
                .chars()
                .count()
                + 1;
            SourceSpan {
                bytes: end..end,
                at: Place::new(&self.source.file, line, col),
            }
        }
    }

    pub fn name(&self, start: usize, end: usize) -> RawName {
        let span = self.span(start, end);
        RawName {
            text: self.source.slice(&span).into(),
            span,
        }
    }

    fn module_start(&self, at: usize) -> bool {
        self.token(at).is_some_and(|t| t.tok == Tok::Dashes)
            && self.word(at + 1, "MODULE")
            && matches!(self.token(at + 2).map(|t| &t.tok), Some(Tok::Word(_)))
            && self.token(at + 3).is_some_and(|t| t.tok == Tok::Dashes)
    }

    fn module(&self, start: usize, parser: &mut Parser) -> (RawModule, usize) {
        let mut at = start + 4;
        let mut extends = Vec::new();
        if self.word(at, "EXTENDS") {
            at += 1;
            while matches!(self.token(at).map(|t| &t.tok), Some(Tok::Word(_))) {
                extends.push(self.name(at, at + 1));
                at += 1;
                if !self.op(at, ",") {
                    break;
                }
                at += 1;
            }
        }
        let mut units = Vec::new();
        while at < self.sig.len() {
            if self.token(at).is_some_and(|t| t.tok == Tok::Equals) {
                at += 1;
                break;
            }
            if self.module_start(at) {
                let (inner, end) = self.module(at, parser);
                units.push(RawUnit {
                    span: inner.span.clone(),
                    tokens: inner.tokens.clone(),
                    local: false,
                    kind: RawUnitKind::InnerModule(Box::new(inner)),
                });
                at = end;
            } else if self.token(at).is_some_and(|t| t.tok == Tok::Dashes) {
                at += 1;
            } else {
                parser.at = at;
                let boundary = parser
                    .retained_unit()
                    .unwrap_or_else(|_| parser.retained_recovery(at));
                at = boundary.tokens.end;
                units.push(self.parsed_unit(&boundary));
            }
        }
        (
            RawModule {
                name: self.name(start + 2, start + 3),
                header: self.span(start, start + 4),
                extends,
                units,
                span: self.span(start, at),
                tokens: self.range(start, at),
            },
            at,
        )
    }

    pub(crate) fn parsed_unit(&self, boundary: &ParsedUnit) -> RawUnit {
        let start = boundary.tokens.start;
        let end = boundary.tokens.end;
        let local = self.word(start, "LOCAL");
        let at = start + usize::from(local);
        let word = match self.token(at).map(|t| &t.tok) {
            Some(Tok::Word(w)) => w.as_str(),
            _ => "",
        };
        let kind = match word {
            "CONSTANT" | "CONSTANTS" | "VARIABLE" | "VARIABLES" | "RECURSIVE" => {
                let (names, _) = self.declarations(at + 1);
                if word == "RECURSIVE" {
                    RawUnitKind::Recursive(names)
                } else {
                    RawUnitKind::Declaration {
                        variable: word.starts_with("VAR"),
                        names,
                    }
                }
            }
            "THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY" | "ASSUME" | "ASSUMPTION"
            | "AXIOM"
                if boundary.body.is_some() =>
            {
                let body = boundary.body.unwrap();
                let named = body == at + 3;
                let statement = RawStatement {
                    keyword: self.name(at, at + 1),
                    name: named.then(|| self.name(at + 1, at + 2)),
                    header: self.span(start, body),
                    opaque: boundary.opaque,
                    body: self.expression(body, end),
                };
                if matches!(word, "ASSUME" | "ASSUMPTION" | "AXIOM") {
                    RawUnitKind::Assumption(statement)
                } else {
                    RawUnitKind::Theorem(statement)
                }
            }
            "USE" | "HIDE" => RawUnitKind::UseHide {
                hide: word == "HIDE",
            },
            "INSTANCE" => RawUnitKind::Instance(self.expression(at, end)),
            _ if boundary.header.is_some() => {
                let header = boundary.header.as_ref().unwrap();
                let body = boundary.body.unwrap();
                RawUnitKind::Definition(RawDefinition {
                    name: self.name(header.name.start, header.name.end),
                    params: header
                        .params
                        .iter()
                        .map(|(range, arity)| {
                            let (mut declarations, _) = self.declarations(range.start);
                            let mut declaration = declarations.remove(0);
                            declaration.arity = *arity;
                            declaration.span = self.span(range.start, range.end);
                            declaration
                        })
                        .collect(),
                    form: header.form,
                    header: self.span(start, body),
                    body: self.expression(body, end),
                })
            }
            _ if boundary.opaque
                && (matches!(word, "PROOF" | "BY" | "OBVIOUS" | "OMITTED" | "QED")
                    || self.op(at, "<")) =>
            {
                RawUnitKind::OpaqueProof
            }
            _ => RawUnitKind::Unparsed,
        };
        RawUnit {
            kind,
            local,
            span: self.span(start, end),
            tokens: self.range(start, end),
        }
    }
}
