use super::*;

pub fn type_syntax(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<TypeSyntax> {
    if pair.as_rule() == Rule::type_syntax {
        let span = source.span(pair.as_span());
        let mut parts = pair.into_inner().peekable();
        let first = parts.next().expect("type syntax value");
        let mut syntax = if matches!(
            first.as_rule(),
            Rule::function_type | Rule::range_type | Rule::tuple_type
        ) {
            type_syntax(first, source)?
        } else {
            let name = first;
            let args = if parts
                .peek()
                .is_some_and(|part| part.as_rule() == Rule::type_arguments)
            {
                parts
                    .next()
                    .unwrap()
                    .into_inner()
                    .map(|part| type_syntax(part, source))
                    .collect::<Result<_>>()?
            } else {
                Vec::new()
            };
            TypeSyntax {
                name: name.as_str().into(),
                args,
                range: None,
                span: source.span(name.as_span()),
            }
        };
        for question in parts {
            debug_assert_eq!(question.as_rule(), Rule::question_mark);
            syntax = TypeSyntax {
                name: "Option".into(),
                args: vec![syntax],
                range: None,
                span: span.clone(),
            };
        }
        return Ok(syntax);
    }
    if pair.as_rule() == Rule::function_type {
        let span = source.span(pair.as_span());
        let mut parts = pair.into_inner();
        parts.next();
        let arguments = parts.next().expect("function type arguments");
        let result = parts.next().expect("function type result");
        let mut args = arguments
            .into_inner()
            .map(|part| type_syntax(part, source))
            .collect::<Result<Vec<_>>>()?;
        args.push(type_syntax(result.into_inner().next().unwrap(), source)?);
        return Ok(TypeSyntax {
            name: "fn".into(),
            args,
            range: None,
            span,
        });
    }
    if pair.as_rule() == Rule::range_type {
        let span = source.span(pair.as_span());
        let mut parts = pair.into_inner();
        let low = expressions::build(parts.next().unwrap(), source)?.expr;
        parts.next();
        let high = expressions::build(parts.next().unwrap(), source)?.expr;
        return Ok(TypeSyntax {
            name: "Int".into(),
            args: Vec::new(),
            range: Some(Box::new((low, high))),
            span,
        });
    }
    if pair.as_rule() == Rule::tuple_type {
        let span = source.span(pair.as_span());
        let args = pair
            .into_inner()
            .map(|part| type_syntax(part, source))
            .collect::<Result<Vec<_>>>()?;
        if args.len() < 2 {
            return Err(span.error("a tuple type needs at least two positions"));
        }
        return Ok(TypeSyntax {
            name: "$Tuple".into(),
            args,
            range: None,
            span,
        });
    }
    unreachable!("type_syntax called with {:?}", pair.as_rule())
}

pub fn optional_type(parts: &mut Parts<'_>, source: &Source<'_>) -> Result<Option<TypeSyntax>> {
    if parts.peek().is_some_and(|part| {
        matches!(
            part.as_rule(),
            Rule::annotation | Rule::value_annotation | Rule::return_type
        )
    }) {
        Ok(Some(type_syntax(
            parts.next().unwrap().into_inner().next().unwrap(),
            source,
        )?))
    } else {
        Ok(None)
    }
}

pub fn optional_parameters(parts: &mut Parts<'_>, source: &Source<'_>) -> Result<Vec<Param>> {
    let (parameters, headers) = parameters_with_headers(parts, source)?;
    if let Some(header) = headers.first() {
        return Err(header.span.error(
            "a stage header belongs on an action parameter: action name(self: proc[S -> T])",
        ));
    }
    Ok(parameters)
}

pub fn parameters_with_headers(
    parts: &mut Parts<'_>,
    source: &Source<'_>,
) -> Result<(Vec<Param>, Vec<process::StageHeader>)> {
    if !parts
        .peek()
        .is_some_and(|part| part.as_rule() == Rule::parameters)
    {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut parameters = Vec::new();
    let mut headers = Vec::new();
    for parameter in parts.next().unwrap().into_inner() {
        let mut fields = parameter.into_inner().peekable();
        let name = fields.next().unwrap();
        if fields
            .peek()
            .is_some_and(|field| field.as_rule() == Rule::stage_header)
        {
            headers.push(process::stage_header(
                fields.next().unwrap(),
                parameters.len(),
                source,
            )?);
        }
        parameters.push(Param {
            name: name.as_str().into(),
            span: source.span(name.as_span()),
            annotation: optional_type(&mut fields, source)?,
        });
    }
    Ok((parameters, headers))
}

pub fn block(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Block> {
    let span = source.span(pair.as_span());
    let mut parts = pair.into_inner().peekable();
    let mut bindings = Vec::new();
    while parts.peek().is_some_and(|part| {
        matches!(
            part.as_rule(),
            Rule::let_statement | Rule::derived_statement
        )
    }) {
        if parts
            .peek()
            .is_some_and(|part| part.as_rule() == Rule::derived_statement)
        {
            return Err(source
                .first_token(parts.next().unwrap().as_span())
                .error("derived declarations are top level; inside a block, use let"));
        }
        let mut fields = parts.next().unwrap().into_inner();
        fields.next();
        let name = fields.next().unwrap().as_str().into();
        let value = expressions::build(fields.next().unwrap(), source)?.expr;
        bindings.push((name, value));
    }
    let value = expressions::build(parts.next().expect("block result"), source)?.expr;
    Ok(Block {
        bindings,
        value,
        span,
    })
}
