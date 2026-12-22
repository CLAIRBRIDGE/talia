pub(super) fn parse_values(text: &str) -> Result<Vec<(String, String)>, String> {
    let expression = SExpr::parse(text)?;
    let SExpr::List(values) = expression else {
        return Err("Z3 get-value response is not a list".into());
    };
    values
        .into_iter()
        .map(|value| {
            let SExpr::List(mut pair) = value else {
                return Err("Z3 get-value entry is not a pair".into());
            };
            if pair.len() != 2 {
                return Err("Z3 get-value entry does not have two elements".into());
            }
            let result = pair.pop().unwrap().render();
            let term = pair.pop().unwrap().render();
            Ok((term, result))
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

impl SExpr {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        fn one(tokens: &[String], index: &mut usize) -> Result<SExpr, String> {
            let token = tokens.get(*index).ok_or("unexpected end of S-expression")?;
            *index += 1;
            if token == "(" {
                let mut values = Vec::new();
                while tokens.get(*index).is_some_and(|token| token != ")") {
                    values.push(one(tokens, index)?);
                }
                if tokens.get(*index).map(String::as_str) != Some(")") {
                    return Err("unterminated S-expression".into());
                }
                *index += 1;
                Ok(SExpr::List(values))
            } else if token == ")" {
                Err("unexpected ')' in S-expression".into())
            } else {
                Ok(SExpr::Atom(token.clone()))
            }
        }
        let mut tokens = Vec::new();
        let mut atom = String::new();
        for character in text.chars() {
            match character {
                '(' | ')' => {
                    if !atom.is_empty() {
                        tokens.push(std::mem::take(&mut atom));
                    }
                    tokens.push(character.to_string());
                }
                character if character.is_whitespace() => {
                    if !atom.is_empty() {
                        tokens.push(std::mem::take(&mut atom));
                    }
                }
                _ => atom.push(character),
            }
        }
        if !atom.is_empty() {
            tokens.push(atom);
        }
        let mut index = 0;
        let expression = one(&tokens, &mut index)?;
        if index != tokens.len() {
            return Err("trailing tokens in S-expression".into());
        }
        Ok(expression)
    }

    fn render(&self) -> String {
        match self {
            Self::Atom(value) => value.clone(),
            Self::List(values) => format!(
                "({})",
                values
                    .iter()
                    .map(Self::render)
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
        }
    }
}
