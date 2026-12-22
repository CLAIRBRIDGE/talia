use super::*;
use crate::tla_input::ops;

impl Parser {
    pub(super) fn skip_to_unit(&mut self) {
        while self.at < self.tokens.len() && !self.unit_start(self.at) {
            self.at += 1;
        }
    }

    pub(super) fn unit_start(&self, index: usize) -> bool {
        let token = &self.tokens[index];
        if matches!(token.tok, Tok::Dashes | Tok::Equals) {
            return true;
        }
        if token.col != 1 {
            return false;
        }
        let Tok::Word(word) = &token.tok else {
            return false;
        };
        if ops::UNIT_WORDS.contains(&word.as_str()) {
            return true;
        }
        if ops::RESERVED.contains(&word.as_str()) {
            return false;
        }
        match self.tokens.get(index + 1) {
            Some(next) if next.is_op("==") => true,
            Some(next) if next.is_op("(") || next.is_op("[") => {
                let close = if next.is_op("(") { ")" } else { "]" };
                let mut depth = 0usize;
                for (offset, item) in self.tokens[index + 1..].iter().enumerate() {
                    if item.is_op("(") || item.is_op("[") {
                        depth += 1;
                    } else if item.is_op(")") || item.is_op("]") {
                        depth -= 1;
                        if depth == 0 {
                            return item.is_op(close)
                                && self
                                    .tokens
                                    .get(index + offset + 2)
                                    .is_some_and(|t| t.is_op("=="));
                        }
                    }
                }
                false
            }
            Some(Token {
                tok: Tok::Op(_), ..
            }) => {
                matches!(
                    self.tokens.get(index + 2),
                    Some(Token {
                        tok: Tok::Word(_),
                        ..
                    })
                ) && self.tokens.get(index + 3).is_some_and(|t| t.is_op("=="))
            }
            _ => false,
        }
    }
}
