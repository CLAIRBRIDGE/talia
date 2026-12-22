use super::annot::{AType, Annotation};
use super::ast::{DefBody, Expr, Kind};
use super::lexer::{Tok, Token};
use super::parser::{PResult, Parser};

pub(super) fn is_cast(tokens: &[Token], index: usize) -> bool {
    let token = &tokens[index];
    let Tok::BlockComment(body) = &token.tok else {
        return false;
    };
    let Some(after) = body.trim_start().strip_prefix("@talia") else {
        return false;
    };
    if !after.starts_with(':') && !after.starts_with(char::is_whitespace) {
        return false;
    }
    let end = token.line + body.matches('\n').count();
    let next = tokens[index + 1..].iter().find(|t| t.comment().is_none());
    let Some(next) = next else {
        return true;
    };
    if next.line <= end {
        return true;
    }
    if [
        "VARIABLE",
        "VARIABLES",
        "CONSTANT",
        "CONSTANTS",
        "RECURSIVE",
    ]
    .iter()
    .any(|word| next.is_word(word))
    {
        return false;
    }
    for prior in tokens[..index]
        .iter()
        .rev()
        .filter(|t| t.comment().is_none())
    {
        if prior.is_op("==") || prior.is_op("\\in") {
            break;
        }
        if ["VARIABLE", "VARIABLES", "CONSTANT", "CONSTANTS"]
            .iter()
            .any(|word| prior.is_word(word))
        {
            return false;
        }
    }
    let following: Vec<_> = tokens[index + 1..]
        .iter()
        .filter(|t| t.comment().is_none())
        .collect();
    if matches!(next.tok, Tok::Word(_)) && definition_header(&following) {
        return false;
    }
    if matches!(
        super::annot::parse_comment(body, &token.place("")),
        Some(Ok((Annotation::TypeDecl(_) | Annotation::None(Some(_)), _)))
    ) {
        return false;
    }
    true
}

fn definition_header(tokens: &[&Token]) -> bool {
    let Some(after) = tokens.get(1) else {
        return false;
    };
    if after.is_op("==") {
        return true;
    }
    if !after.is_op("(") && !after.is_op("[") {
        let unary = tokens.get(2).is_some_and(|t| t.is_op("=="));
        let binary = tokens.get(2).is_some_and(|t| matches!(t.tok, Tok::Word(_)))
            && tokens.get(3).is_some_and(|t| t.is_op("=="));
        return matches!(after.tok, Tok::Op(_)) && (unary || binary);
    }
    let mut depth = 0;
    for (index, token) in tokens.iter().enumerate().skip(1) {
        if token.is_op("(") || token.is_op("[") {
            depth += 1;
        } else if token.is_op(")") || token.is_op("]") {
            depth -= 1;
            if depth == 0 {
                return tokens.get(index + 1).is_some_and(|t| t.is_op("=="));
            }
        }
    }
    false
}

pub(super) fn parser_tokens(tokens: Vec<Token>) -> Vec<Token> {
    tokens
        .iter()
        .enumerate()
        .filter(|(i, token)| token.comment().is_none() || is_cast(&tokens, *i))
        .map(|(_, token)| token.clone())
        .collect()
}

impl Parser {
    pub(super) fn cast_value(&mut self) -> PResult<Expr> {
        const SINGLE: &str = "a cast belongs to the next single value: a literal, a name or an expression in parentheses";
        let token = self.need("a cast")?;
        let at = token.place(&self.file);
        let start = super::Place::new(&self.file, token.line, token.col + 2);
        let body = token.comment().expect("a block annotation");
        let Some(parsed) = super::annot::parse_comment(body, &start) else {
            return Err(super::annot::error(&at, "expected a @talia: type cast"));
        };
        let (Annotation::Type(ty), _) = parsed? else {
            return Err(super::annot::error(
                &at,
                "a cast needs a type after @talia:",
            ));
        };
        self.bump();
        let next = self
            .peek()
            .cloned()
            .ok_or_else(|| super::annot::error(&at, SINGLE))?;
        let mut value = match &next.tok {
            Tok::Word(word) if word == "TRUE" || word == "FALSE" => self.primary()?,
            Tok::Word(word)
                if word == "BOOLEAN" || !super::ops::RESERVED.contains(&word.as_str()) =>
            {
                self.bump();
                if self.peek().is_some_and(|token| token.is_op("(")) {
                    return Err(super::annot::error(&at, SINGLE));
                }
                Expr::new(Kind::Name(word.clone(), Vec::new()), next.place(&self.file))
            }
            Tok::Number(_) | Tok::Str(_) => self.primary()?,
            Tok::Op(op) if ["(", "<<", "{", "["].contains(&op.as_str()) => {
                let value = self.primary()?;
                if op != "("
                    && !matches!(
                        value.kind,
                        Kind::Tuple(_) | Kind::SetEnum(_) | Kind::Record(_)
                    )
                {
                    return Err(super::annot::error(&at, SINGLE));
                }
                value
            }
            _ => {
                return Err(super::annot::error(&at, SINGLE));
            }
        };
        value.casts.push(ty);
        Ok(value)
    }
}

pub(super) fn check_types(
    model: &super::load::Model,
    mut check: impl FnMut(&AType) -> PResult<()>,
) -> PResult<()> {
    fn walk(e: &Expr, check: &mut impl FnMut(&AType) -> PResult<()>) -> PResult<()> {
        for cast in &e.casts {
            check(cast)?;
        }
        for child in super::emit::stmt::children(e) {
            walk(child, check)?;
        }
        Ok(())
    }
    for def in model.defs.values() {
        match &def.body {
            DefBody::Expr(e) => walk(e, &mut check)?,
            DefBody::Function(binders, e) => {
                for domain in binders.iter().filter_map(|b| b.domain.as_ref()) {
                    walk(domain, &mut check)?;
                }
                walk(e, &mut check)?;
            }
            DefBody::Instance(_) => {}
        }
    }
    for (_, assume) in &model.assumes {
        walk(assume, &mut check)?;
    }
    for measure in model.measures.values() {
        walk(measure, &mut check)?;
    }
    Ok(())
}

pub(super) fn rename_type(
    ty: &mut AType,
    map: &std::collections::HashMap<String, String>,
    bound: &[String],
) {
    use super::annot::{Bound, Form};
    fn rename_bound(b: &mut Bound, map: &std::collections::HashMap<String, String>) {
        match b {
            Bound::Name(name, _) => {
                if let Some(to) = map.get(name) {
                    *name = to.clone();
                }
            }
            Bound::Op(_, a, b) => {
                rename_bound(a, map);
                rename_bound(b, map);
            }
            Bound::Int(_) => {}
        }
    }
    match &mut ty.form {
        Form::Name(name, args) => {
            if !bound.contains(name)
                && let Some(to) = map.get(name)
            {
                *name = to.clone();
            }
            for arg in args {
                rename_type(arg, map, bound);
            }
        }
        Form::Set(a) | Form::List(a) | Form::Option(a) => rename_type(a, map, bound),
        Form::Map(a, b) => {
            rename_type(a, map, bound);
            rename_type(b, map, bound);
        }
        Form::Tuple(items) => {
            for item in items {
                rename_type(item, map, bound);
            }
        }
        Form::Fn(items, result) => {
            for item in items {
                rename_type(item, map, bound);
            }
            rename_type(result, map, bound);
        }
        Form::Record(fields) => {
            for (_, ty) in fields {
                rename_type(ty, map, bound);
            }
        }
        Form::Range(a, b) => {
            rename_bound(a, map);
            rename_bound(b, map);
        }
        Form::Int | Form::Bool | Form::Str => {}
    }
}

pub(super) fn has_cast_def(def: &super::ast::Def) -> bool {
    first_cast_def(def).is_some()
}

pub(super) fn first_cast_def(def: &super::ast::Def) -> Option<super::Place> {
    match &def.body {
        DefBody::Expr(e) => first_cast(e),
        DefBody::Function(binders, e) => first_cast(e).or_else(|| {
            binders
                .iter()
                .filter_map(|b| b.domain.as_ref())
                .find_map(first_cast)
        }),
        DefBody::Instance(instance) => instance
            .with
            .iter()
            .find_map(|(_, value)| first_cast(value)),
    }
}

pub(super) fn first_cast(e: &Expr) -> Option<super::Place> {
    cast_places(e).into_iter().next()
}

pub(super) fn cast_places(e: &Expr) -> Vec<super::Place> {
    let mut places = Vec::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        places.extend(e.casts.iter().map(|ty| ty.at.clone()));
        stack.extend(super::emit::stmt::children(e));
    }
    places
}

pub(super) fn retain_checks(args: &[Expr], body: Expr) -> Expr {
    let retained = cast_places(&body);
    let checks: Vec<_> = args
        .iter()
        .enumerate()
        .filter(|&(_i, arg)| cast_places(arg).iter().any(|at| !retained.contains(at)))
        .map(|(i, arg)| {
            let (params, value) = match &arg.kind {
                Kind::Lambda(names, body) => (
                    names.iter().map(|name| (name.clone(), 0)).collect(),
                    (**body).clone(),
                ),
                _ => (Vec::new(), arg.clone()),
            };
            super::ast::Def {
                name: format!("§annotation{i}"),
                params,
                body: DefBody::Expr(value),
                at: arg.at.clone(),
                symbol: false,
                recursive: false,
                local: false,
            }
        })
        .collect();
    if checks.is_empty() {
        body
    } else {
        let at = body.at.clone();
        Expr::new(Kind::Let(checks, Box::new(body)), at)
    }
}

pub(super) fn check_expanded_def(model: &super::load::Model, def: &super::ast::Def) -> PResult<()> {
    let DefBody::Expr(body) = &def.body else {
        return Ok(());
    };
    let mut retained = Vec::new();
    for other in model.defs.values() {
        if other.params.iter().any(|(_, arity)| *arity > 0) {
            continue;
        }
        match &other.body {
            DefBody::Expr(value) | DefBody::Function(_, value) => {
                retained.extend(cast_places(value));
            }
            DefBody::Instance(_) => {}
        }
    }
    for (_, value) in &model.assumes {
        retained.extend(cast_places(value));
    }
    if let Some(at) = cast_places(body)
        .into_iter()
        .find(|at| !retained.contains(at))
    {
        return Err(super::annot::error(
            &at,
            "a cast in an operator with an operator parameter is checked where the operator is used; this operator is not used",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expression(text: &str) -> PResult<Expr> {
        let tokens = super::super::lexer::lex("Cast.tla", text)?;
        let mut parser = Parser::new("Cast.tla", tokens);
        let e = parser.expr()?;
        assert_eq!(parser.at, parser.tokens.len(), "{text}");
        Ok(e)
    }

    #[test]
    fn casts_bind_one_primary_before_postfix_and_infix() {
        let e = expression("(* @talia: Int *) 1 = 1").unwrap();
        let Kind::Binary(_, a, b) = e.kind else {
            panic!("an equality")
        };
        assert!(e.casts.is_empty());
        assert_eq!(a.casts.len(), 1);
        assert!(b.casts.is_empty());
        let e = expression("(* @talia: (Int, Bool) *) pair[1]").unwrap();
        let Kind::Apply(name, _) = e.kind else {
            panic!("an application")
        };
        assert_eq!(name.casts.len(), 1);
        let e = expression("(* @talia: Bool *) TRUE").unwrap();
        assert!(matches!(e.kind, Kind::Bool(true)));
        assert_eq!(e.casts.len(), 1);
        for text in [
            "(* @talia: (Int, Bool) *) <<1, TRUE>>",
            "(* @talia: Set(Int) *) {1, 2}",
            "(* @talia: [a: Int] *) [a |-> 1]",
            "(* @talia: Set(Int) *) ({x \\in 1..2 : TRUE})",
        ] {
            assert_eq!(expression(text).unwrap().casts.len(), 1);
        }
    }

    #[test]
    fn casts_refuse_forms_that_need_parentheses() {
        for text in [
            "(* @talia: Bool *) IF TRUE THEN TRUE ELSE FALSE",
            "(* @talia: Int *) -1",
            "(* @talia: Int *) F(1)",
            "(* @talia: Bool *) \\A n \\in 1..2 : TRUE",
            "(* @talia: Set(Int) *) {x \\in 1..2 : TRUE}",
        ] {
            let error = expression(text).unwrap_err().to_string();
            assert!(error.contains("Cast.tla:1:1:"), "{error}");
            assert!(
                error.contains("a cast belongs to the next single value"),
                "{error}"
            );
        }
        assert!(expression("(* @talia: Bool *) (IF TRUE THEN TRUE ELSE FALSE)").is_ok());
    }

    #[test]
    fn block_declarations_and_unrelated_comments_are_not_casts() {
        let text = "---- MODULE C ----\n(* @talia: Int *)\nVARIABLE x\n\
                    F == (* @taliax: ignored *) 1\n====\n";
        let tokens = super::super::lexer::lex("C.tla", text).unwrap();
        let module = Parser::new("C.tla", tokens.clone()).module().unwrap();
        let types = super::super::annot::module_annotations(
            "C.tla",
            &tokens,
            &module,
            std::path::Path::new("/nonexistent"),
        )
        .unwrap();
        assert_eq!(types.len(), 1);
    }
}
