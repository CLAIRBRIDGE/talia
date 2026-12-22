use super::scan::Reader;
use super::*;
use crate::tla_input::lexer::Tok;

impl Reader<'_> {
    fn group_end(&self, start: usize) -> Option<usize> {
        let mut stack = Vec::new();
        for at in start..self.sig.len() {
            let t = self.token(at)?;
            let close = if t.is_op("(") {
                Some(")")
            } else if t.is_op("[") {
                Some("]")
            } else if t.is_op("{") {
                Some("}")
            } else if t.is_op("<<") {
                Some(">>")
            } else {
                None
            };
            if let Some(close) = close {
                stack.push(close);
            } else if [")", "]", "}", ">>"].iter().any(|s| t.is_op(s)) {
                if !t.is_op(stack.pop()?) {
                    return None;
                }
                if stack.is_empty() {
                    return Some(at + 1);
                }
            } else if matches!(t.tok, Tok::Dashes | Tok::Equals) {
                return None;
            }
        }
        None
    }

    fn symbol_end(&self, at: usize) -> Option<usize> {
        if !matches!(self.token(at)?.tok, Tok::Op(_)) {
            return None;
        }
        let dot = self.op(at, "-")
            && self.op(at + 1, ".")
            && self.span(at, at + 1).bytes.end == self.span(at + 1, at + 2).bytes.start;
        Some(at + if dot { 2 } else { 1 })
    }

    fn declaration(&self, at: usize) -> Option<(RawDeclaration, usize)> {
        let t = self.token(at)?;
        let (name, arity, end) = if t.is_word("_")
            && self
                .token(at + 1)
                .is_some_and(|t| matches!(t.tok, Tok::Op(_)))
            && ![",", ")", "=="].iter().any(|s| self.op(at + 1, s))
        {
            let end = self.symbol_end(at + 1)?;
            let binary = self.word(end, "_");
            (
                self.name(at + 1, end),
                if binary { 2 } else { 1 },
                end + usize::from(binary),
            )
        } else if matches!(t.tok, Tok::Op(_)) {
            let end = self.symbol_end(at)?;
            if !self.word(end, "_") {
                return None;
            }
            (self.name(at, end), 1, end + 1)
        } else if matches!(t.tok, Tok::Word(_)) {
            let name = self.name(at, at + 1);
            if self.op(at + 1, "(") {
                let end = self.group_end(at + 1)?;
                let mut arity = 0;
                let mut p = at + 2;
                while p < end - 1 {
                    if !self.word(p, "_") {
                        return None;
                    }
                    arity += 1;
                    p += 1;
                    if p < end - 1 {
                        if !self.op(p, ",") {
                            return None;
                        }
                        p += 1;
                    }
                }
                (name, arity, end)
            } else {
                (name, 0, at + 1)
            }
        } else {
            return None;
        };
        Some((
            RawDeclaration {
                name,
                arity,
                span: self.span(at, end),
            },
            end,
        ))
    }

    pub fn declarations(&self, start: usize) -> (Vec<RawDeclaration>, usize) {
        let mut at = start;
        let mut names = Vec::new();
        while let Some((decl, end)) = self.declaration(at) {
            names.push(decl);
            at = end;
            if !self.op(at, ",") {
                break;
            }
            at += 1;
        }
        (names, at)
    }

    fn parsed(&self, start: usize, end: usize) -> (Option<Expr>, usize) {
        let range = self.range(start, end);
        let tokens = self.source.tokens[range.clone()]
            .iter()
            .map(|t| t.token.clone())
            .collect();
        let mut parser = Parser::new(&self.source.file, tokens);
        let value = parser.expr().ok();
        let stop = parser.tokens.get(parser.at).map_or(end, |next| {
            (start..end)
                .find(|i| {
                    self.token(*i)
                        .is_some_and(|t| (t.line, t.col) >= (next.line, next.col))
                })
                .unwrap_or(end)
        });
        (value, stop)
    }

    pub fn expression(&self, start: usize, end: usize) -> RawExpr {
        let (parsed, stop) = self.parsed(start, end);
        let mut result = RawExpr {
            span: self.span(start, end),
            tokens: self.range(start, end),
            parsed: if stop == end { parsed } else { None },
            labels: Vec::new(),
            selectors: Vec::new(),
            recursive: Vec::new(),
        };
        for at in start..end {
            if let Some(label) = self.label(at, end) {
                result.labels.push(label);
            }
            if let Some(selector) = self.selector(at, end) {
                result.selectors.push(selector);
            }
            if self.word(at, "RECURSIVE") {
                let (names, stop) = self.declarations(at + 1);
                result.recursive.push(RawRecursive {
                    names,
                    span: self.span(at, stop.min(end)),
                });
            }
        }
        result
    }

    fn label(&self, at: usize, end: usize) -> Option<RawLabel> {
        if !matches!(self.token(at)?.tok, Tok::Word(_)) {
            return None;
        }
        let mut after = at + 1;
        let mut params = Vec::new();
        if self.op(after, "(") {
            let close = self.group_end(after)?;
            let mut p = after + 1;
            while p < close - 1 {
                if !matches!(self.token(p)?.tok, Tok::Word(_)) {
                    return None;
                }
                params.push(self.name(p, p + 1));
                p += 1;
                if p < close - 1 {
                    if !self.op(p, ",") {
                        return None;
                    }
                    p += 1;
                }
            }
            after = close;
        }
        if after >= end || !self.op(after, "::") {
            return None;
        }
        let body = after + 1;
        let (parsed, stop) = self.parsed(body, end);
        let stop = if parsed.is_some() {
            stop
        } else {
            self.expression_boundary(body, end)
        };
        Some(RawLabel {
            name: self.name(at, at + 1),
            params,
            header: self.span(at, body),
            body: self.span(body, stop),
        })
    }

    fn expression_boundary(&self, start: usize, end: usize) -> usize {
        let mut at = start;
        while at < end {
            if [")", "]", "}", ">>", ","].iter().any(|s| self.op(at, s)) {
                break;
            }
            if ["(", "[", "{", "<<"].iter().any(|s| self.op(at, s))
                && let Some(close) = self.group_end(at)
            {
                at = close.min(end);
                continue;
            }
            at += 1;
        }
        at
    }

    fn arguments(&self, at: usize, end: usize) -> (Option<SourceSpan>, usize) {
        if self.op(at, "(")
            && let Some(close) = self.group_end(at).filter(|c| *c <= end)
        {
            (Some(self.span(at, close)), close)
        } else {
            (None, at)
        }
    }

    fn selector(&self, at: usize, end: usize) -> Option<RawSelector> {
        if !matches!(self.token(at)?.tok, Tok::Word(_)) || (at > 0 && self.op(at - 1, "!")) {
            return None;
        }
        if self.word(at, "EXCEPT") {
            return None;
        }
        let (arguments, mut next) = self.arguments(at + 1, end);
        let mut steps = Vec::new();
        while next + 1 < end && self.op(next, "!") {
            let item = next + 1;
            let span = self.span(item, item + 1);
            let spelling = self.source.slice(&span).into();
            let (arguments, after) = self.arguments(item + 1, end);
            steps.push(RawSelection {
                spelling,
                span,
                arguments,
            });
            next = after;
        }
        if steps.is_empty() {
            return None;
        }
        Some(RawSelector {
            base: self.name(at, at + 1),
            arguments,
            steps,
            span: self.span(at, next),
        })
    }
}
