use super::ast::{Def, DefBody, Expr, Kind};
use super::lexer::Tok;
use super::parser::Parser;

fn statement_def(name: &str, body: &Expr) -> Def {
    Def {
        name: format!("{name}!:"),
        params: Vec::new(),
        body: DefBody::Expr(body.clone()),
        at: body.at.clone(),
        symbol: false,
        recursive: false,
        local: false,
    }
}

impl Parser {
    pub(super) fn add_items(&mut self, name: &str, start: usize, body: &Expr) {
        let Some(bullet) = self.tokens.get(start) else {
            return;
        };
        let Kind::Junction(and, items) = &body.kind else {
            return;
        };
        let symbol = if *and { "/\\" } else { "\\/" };
        let place = bullet.place(&self.file);
        if !bullet.is_op(symbol) || body.at != place || items[0].at == place {
            return;
        }
        for (index, item) in items.iter().enumerate() {
            self.extra.push(Def {
                name: format!("{name}!{}", index + 1),
                params: Vec::new(),
                body: DefBody::Expr(item.clone()),
                at: item.at.clone(),
                symbol: false,
                recursive: false,
                local: false,
            });
        }
    }

    pub(super) fn add_statement(&mut self, name: &str, statement: &Expr) {
        self.extra.push(statement_def(name, statement));
    }

    pub(super) fn named_statement(&mut self) {
        let named = matches!(self.peek().map(|token| &token.tok), Some(Tok::Word(_)))
            && self.peek_at(1).is_some_and(|token| token.is_op("=="));
        if !named {
            return;
        }
        let (start, fences) = (self.at, self.fences.clone());
        let Some(Tok::Word(name)) = self.peek().map(|token| token.tok.clone()) else {
            return;
        };
        self.bump();
        self.bump();
        self.fences.push(1);
        let rest = self.step_stop().map(|stop| self.tokens.split_off(stop));
        let statement = self.expr();
        self.fences = fences;
        let ends = match self.tokens.get(self.at) {
            None => true,
            Some(token) => {
                token.col == 1
                    || matches!(&token.tok, Tok::Word(word)
                        if matches!(word.as_str(), "PROOF" | "BY" | "OBVIOUS" | "OMITTED"))
            }
        };
        self.tokens.extend(rest.into_iter().flatten());
        match statement {
            Ok(statement) if ends => {
                let mut plain = statement_def(&name, &statement);
                plain.name = name.clone();
                self.extra.push(plain);
                self.extra.push(statement_def(&name, &statement));
            }
            _ => self.at = start,
        }
    }

    fn step_stop(&self) -> Option<usize> {
        let mut line = self.tokens.get(self.at)?.line;
        for (index, token) in self.tokens.iter().enumerate().skip(self.at) {
            if token.comment().is_some() {
                continue;
            }
            let next = |k: usize| self.tokens.get(index + k);
            if token.line > line
                && token.is_op("<")
                && matches!(next(1).map(|t| &t.tok), Some(Tok::Number(_)))
                && next(2).is_some_and(|t| t.is_op(">"))
            {
                return Some(index);
            }
            if token.col == 1 {
                return None;
            }
            line = token.line;
        }
        None
    }
}
