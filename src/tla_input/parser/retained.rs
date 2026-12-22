use super::*;
use crate::tla_input::ast::{Expr, Kind};
use std::ops::Range;

#[derive(Clone, Debug)]
pub(crate) struct ParsedUnit {
    pub tokens: Range<usize>,
    pub body: Option<usize>,
    pub opaque: bool,
    pub header: Option<ParsedHeader>,
}
#[derive(Clone, Debug)]
pub(crate) struct ParsedHeader {
    pub name: Range<usize>,
    pub params: Vec<(Range<usize>, usize)>,
    pub form: crate::tla_input::raw::DefinitionForm,
}
#[derive(Clone, Debug)]
pub(crate) struct ParsedActual {
    pub name: usize,
    pub tokens: Range<usize>,
}
#[derive(Clone, Debug, Default)]
pub(crate) struct RetainedSyntax {
    pub definitions: Vec<ParsedUnit>,
    pub lets: Vec<(usize, Vec<ParsedUnit>, usize, usize)>,
    pub actuals: Vec<ParsedActual>,
    pub headers: Vec<(usize, usize, ParsedHeader)>,
}

impl Parser {
    pub(crate) fn retaining(file: &str, tokens: Vec<Token>) -> Self {
        let mut parser = Self::new(file, tokens);
        parser.retained = Some(RetainedSyntax::default());
        parser.scope_mode = true;
        parser
    }

    pub(in crate::tla_input) fn record_definition(
        &mut self,
        start: usize,
        body: usize,
        header: Option<ParsedHeader>,
    ) {
        if let Some(syntax) = &mut self.retained {
            syntax.definitions.push(ParsedUnit {
                tokens: start..self.at,
                body: Some(body),
                opaque: false,
                header,
            });
        }
    }

    pub(in crate::tla_input) fn record_header(
        &mut self,
        start: usize,
        body: usize,
        header: &Option<ParsedHeader>,
    ) {
        if let (Some(syntax), Some(header)) = (&mut self.retained, header) {
            syntax.headers.push((start, body, header.clone()));
        }
    }

    pub(crate) fn retained_unit(&mut self) -> PResult<ParsedUnit> {
        let start = self.at;
        if let Some(syntax) = &mut self.retained {
            syntax.headers.clear();
        }
        let keyword = self.need("a unit")?;
        let statement = [
            "THEOREM",
            "LEMMA",
            "PROPOSITION",
            "COROLLARY",
            "ASSUME",
            "ASSUMPTION",
            "AXIOM",
        ]
        .iter()
        .any(|w| keyword.is_word(w));
        let mut body = None;
        let mut header = None;
        let mut opaque = false;
        if statement {
            self.bump();
            if self.peek_at(1).is_some_and(|t| t.is_op("==")) {
                self.word("a statement name")?;
                self.expect_op("==")?;
            }
            body = Some(self.at);
            if self.peek().is_some_and(|t| t.is_word("ASSUME")) {
                opaque = true;
                self.retained_opaque_end(true);
            } else {
                self.expr()?;
            }
        } else if self.retained_proof_start()
            || keyword.is_word("QED")
            || keyword.is_word("USE")
            || keyword.is_word("HIDE")
        {
            opaque = true;
            self.bump();
            self.retained_opaque_end(false);
        } else {
            self.unit()?;
            let definition_start = start + usize::from(keyword.is_word("LOCAL"));
            if let Some(definition) = self.retained.as_ref().and_then(|s| {
                s.definitions
                    .iter()
                    .find(|d| d.tokens.start == definition_start)
            }) {
                body = definition.body;
                header = definition.header.clone();
            }
        }
        self.extra.clear();
        Ok(ParsedUnit {
            tokens: start..self.at,
            body,
            opaque,
            header,
        })
    }

    pub(crate) fn retained_recovery(&mut self, start: usize) -> ParsedUnit {
        let local = self.tokens.get(start).is_some_and(|t| t.is_word("LOCAL"));
        let definition_start = start + usize::from(local);
        let mut parsed = None;
        if let Some(syntax) = &mut self.retained {
            parsed = syntax
                .headers
                .iter()
                .find(|(at, _, _)| *at == definition_start)
                .map(|(_, body, header)| (*body, header.clone()));
            syntax.headers.clear();
            syntax.definitions.retain(|u| u.tokens.start < start);
            syntax.lets.retain(|(at, _, _, _)| *at < start);
            syntax.actuals.retain(|a| a.name < start);
        }
        self.extra.clear();
        self.at = parsed
            .as_ref()
            .map_or(start + 1, |(body, _)| (*body).max(start + 1));
        self.retained_opaque_end(false);
        match parsed {
            Some((body, header)) => ParsedUnit {
                tokens: start..self.at,
                body: Some(body),
                opaque: false,
                header: Some(header),
            },
            None => ParsedUnit {
                tokens: start..self.at,
                body: None,
                opaque: true,
                header: None,
            },
        }
    }

    fn retained_opaque_end(&mut self, statement: bool) {
        let start = self.at;
        let mut assumptions = 0usize;
        let mut groups = 0usize;
        let mut lets = 0usize;
        while let Some(token) = self.tokens.get(self.at) {
            if matches!(token.tok, Tok::Dashes | Tok::Equals) {
                break;
            }
            if assumptions == 0
                && groups == 0
                && lets == 0
                && (!statement || self.at > start)
                && (self.unit_start(self.at) || (statement && self.retained_proof_start()))
            {
                break;
            }
            if ["(", "[", "{", "<<"].iter().any(|s| token.is_op(s)) {
                groups += 1;
            } else if [")", "]", "}", ">>"].iter().any(|s| token.is_op(s)) {
                groups = groups.saturating_sub(1);
            } else if token.is_word("LET") {
                lets += 1;
            } else if token.is_word("IN") {
                lets = lets.saturating_sub(1);
            }
            if statement && token.is_word("ASSUME") {
                assumptions += 1;
            }
            if statement && token.is_word("PROVE") {
                assumptions = assumptions.saturating_sub(1);
            }
            self.bump();
        }
    }

    pub(in crate::tla_input) fn retained_proof_start(&self) -> bool {
        let Some(token) = self.tokens.get(self.at) else {
            return false;
        };
        if ["PROOF", "BY", "OBVIOUS", "OMITTED"]
            .iter()
            .any(|w| token.is_word(w))
        {
            return true;
        }
        if !token.is_op("<") || self.at > 0 && self.tokens[self.at - 1].line == token.line {
            return false;
        }
        let Some(middle) = self.peek_at(1) else {
            return false;
        };
        let width = match &middle.tok {
            Tok::Number(n) => n.to_string().len(),
            Tok::Op(s) if s == "*" || s == "+" => 1,
            _ => return false,
        };
        middle.line == token.line
            && middle.col == token.col + 1
            && self.peek_at(2).is_some_and(|t| {
                t.is_op(">") && t.line == middle.line && t.col == middle.col + width
            })
    }

    pub(in crate::tla_input) fn dotted_minus(&self) -> bool {
        self.tokens.get(self.at).is_some_and(|t| t.is_op("-"))
            && self.peek_at(1).is_some_and(|t| {
                t.is_op(".")
                    && t.line == self.tokens[self.at].line
                    && t.col == self.tokens[self.at].col + 1
            })
    }

    pub(in crate::tla_input) fn retained_symbol_declaration(
        &mut self,
    ) -> PResult<Option<(String, usize)>> {
        let start = self.at;
        let left = self.peek().is_some_and(|t| t.is_word("_"));
        if left {
            self.bump();
        }
        let Some(Tok::Op(symbol)) = self.peek().map(|t| t.tok.clone()) else {
            self.at = start;
            return Ok(None);
        };
        if [",", ")", "=="].contains(&symbol.as_str()) {
            self.at = start;
            return Ok(None);
        }
        let dotted = self.dotted_minus();
        self.at += if dotted { 2 } else { 1 };
        let right = self.peek().is_some_and(|t| t.is_word("_"));
        if right {
            self.bump();
        }
        if !left && !right {
            return Err(self.syntax_here("expected _ in an operator declaration"));
        }
        Ok(Some((
            if dotted { "-.".into() } else { symbol },
            usize::from(left) + usize::from(right),
        )))
    }

    pub(in crate::tla_input) fn retained_actual(&mut self) -> PResult<Expr> {
        let start = self.at;
        let token = self.need("an instance actual")?;
        let dotted = self.dotted_minus();
        let checkpoint = self
            .retained
            .as_ref()
            .map(|s| (s.definitions.len(), s.lets.len(), s.actuals.len()));
        let value = self.expr();
        if (value.is_err() || self.tokens.get(self.at).is_some_and(|t| t.is_op("==")))
            && let Tok::Op(symbol) = &token.tok
            && !["(", "[", "{", "<<", ",", ")", "]", "}", ">>", "=="].contains(&symbol.as_str())
        {
            self.at = start + if dotted { 2 } else { 1 };
            if let (Some(syntax), Some((definitions, lets, actuals))) =
                (&mut self.retained, checkpoint)
            {
                syntax.definitions.truncate(definitions);
                syntax.lets.truncate(lets);
                syntax.actuals.truncate(actuals);
            }
            return Ok(Expr::new(
                Kind::OpArg(if dotted { "-.".into() } else { symbol.clone() }),
                token.place(&self.file),
            ));
        }
        value
    }

    pub(in crate::tla_input) fn retained_selector(&mut self, at: Place) -> PResult<Expr> {
        loop {
            let step = self.need("a selector step")?;
            if !matches!(step.tok, Tok::Word(_) | Tok::Number(_) | Tok::Op(_)) {
                return Err(self.syntax_here("expected a selector step"));
            }
            self.bump();
            if self.eat_op("(") {
                self.list_until(")")?;
            }
            if !self.eat_op("!") {
                break;
            }
        }
        Ok(Expr::new(
            Kind::Unsupported("retained selector syntax".into()),
            at,
        ))
    }
}
