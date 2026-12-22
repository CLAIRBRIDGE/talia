use super::*;

impl Parser {
    pub(super) fn let_expression(&mut self, at: crate::tla_input::Place) -> PResult<Expr> {
        let start = self.at - 1;
        let mut units = Vec::new();
        let mut definitions: Vec<crate::tla_input::ast::Def> = Vec::new();
        let mut recursive = Vec::new();
        while !self.peek().is_some_and(|token| token.is_word("IN")) {
            let begin = self.at;
            if self.peek().is_some_and(|token| token.is_word("RECURSIVE")) {
                self.bump();
                recursive.extend(self.declared_names()?);
                if self.retained.is_some() {
                    units.push(crate::tla_input::parser::ParsedUnit {
                        tokens: begin..self.at,
                        body: None,
                        opaque: false,
                        header: None,
                    });
                }
                continue;
            }
            definitions.push(self.definition(false)?);
            if let Some(syntax) = &self.retained {
                units.push(
                    syntax
                        .definitions
                        .iter()
                        .find(|d| d.tokens.start == begin)
                        .unwrap()
                        .clone(),
                );
            }
        }
        self.expect_word("IN")?;
        let body_start = self.at;
        let body = self.expr()?;
        if let Some(syntax) = &mut self.retained {
            syntax.lets.push((start, units, body_start, self.at));
        }
        for definition in &mut definitions {
            definition.recursive |= recursive.contains(&definition.name);
        }
        Ok(Expr::new(Kind::Let(definitions, Box::new(body)), at))
    }
}
