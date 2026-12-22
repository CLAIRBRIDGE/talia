use super::{Annotation, Target, error};
use crate::tla_input::{Refusal, lexer, load::Model, parser::Parser};

pub(in crate::tla_input) fn measures(model: &mut Model) -> Result<(), Refusal> {
    for item in &model.declared {
        let (Target::Operator(name), Annotation::Decreases(text, at)) =
            (&item.target, &item.annotation)
        else {
            continue;
        };
        let mut tokens = lexer::lex(&at.file, text).map_err(|mut why| {
            if why.place.line == 1 {
                why.place.col += at.col - 1;
            }
            why.place.line += at.line - 1;
            why
        })?;
        for token in &mut tokens {
            if token.line == 1 {
                token.col += at.col - 1;
            }
            token.line += at.line - 1;
        }
        let mut parser = Parser::new(&at.file, tokens);
        let measure = parser.expr()?;
        if parser.at != parser.tokens.len() {
            return Err(error(
                &parser.place_here(),
                "expected the end of the decreases measure",
            ));
        }
        model.measures.insert(name.clone(), measure);
    }
    Ok(())
}
