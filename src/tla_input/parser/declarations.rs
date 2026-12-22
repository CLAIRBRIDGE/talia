use super::*;

impl Parser {
    pub(in crate::tla_input) fn declared_name(&mut self) -> PResult<(String, usize)> {
        if self.retained.is_some()
            && let Some(declaration) = self.retained_symbol_declaration()?
        {
            return Ok(declaration);
        }
        if self.peek().is_some_and(|token| token.is_word("_")) {
            self.bump();
            let symbol = match self.peek().map(|token| token.tok.clone()) {
                Some(Tok::Op(symbol)) => symbol,
                _ => return Err(self.syntax_here("expected an operator symbol")),
            };
            self.bump();
            let arity = if self.peek().is_some_and(|token| token.is_word("_")) {
                self.bump();
                2
            } else {
                1
            };
            return Ok((symbol, arity));
        }
        let name = self.word("a name")?;
        let mut arity = 0;
        if self.eat_op("(") {
            loop {
                self.expect_word("_")?;
                arity += 1;
                if !self.eat_op(",") {
                    break;
                }
            }
            self.expect_op(")")?;
        }
        Ok((name, arity))
    }

    pub(in crate::tla_input) fn skip_declared_names(&mut self) -> PResult<()> {
        self.declared_names().map(|_| ())
    }

    pub(in crate::tla_input) fn declared_names(&mut self) -> PResult<Vec<String>> {
        let mut names = Vec::new();
        loop {
            names.push(self.declared_name()?.0);
            if !self.eat_op(",") {
                return Ok(names);
            }
        }
    }
}
