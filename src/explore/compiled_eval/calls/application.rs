use super::*;

pub(super) fn application<'a>(
    builder: &mut Builder<'_, 'a>,
    function: ExprId,
    arguments: &[ExprId],
    source: Span,
) -> Thunk<'a, Value<'a>> {
    let function = builder.node(function);
    let arguments: Vec<_> = arguments.iter().map(|&id| builder.node(id)).collect();
    guarded(
        move |e, s, b, c| {
            let function = function.eval(e, s, b, c)?;
            let values = arguments
                .iter()
                .map(|node| node.eval(e, s, b, c))
                .collect::<Result<Arguments<'a>, _>>()?;
            let source = match function {
                Value::Function(FunctionValue::Named(_, site)) => &e.model.expression(site).origin,
                _ => &source,
            };
            let mut captured: (&[SymbolId], &[Value<'a>]) = (&[], &[]);
            let (parameters, value, result_symbol, ranged) = match function {
                Value::Function(FunctionValue::Named(symbol, _)) => {
                    if let Some(function) = &e.library_functions[symbol.0] {
                        return function.run(e, &values, c, source);
                    }
                    let DefinitionKind::Function { parameters, body } =
                        e.definitions[symbol.0].expect("named function value")
                    else {
                        unreachable!()
                    };
                    (parameters.as_slice(), *body, Some(symbol), (false, false))
                }
                Value::Function(FunctionValue::Lambda(captures, lambda)) => {
                    let (parameters, compiled, body) = e.compiled.lambda(e.model, lambda);
                    captured = (&compiled.names, captures.as_slice());
                    let ranged = (compiled.ranged_parameters, compiled.ranged_result);
                    (parameters, body, None, ranged)
                }
                _ => {
                    return Err(RuntimeError {
                        stop: None,
                        message: "application target is not a function".into(),
                        source: source.clone(),
                    });
                }
            };
            if result_symbol.is_some() {
                for (parameter, value) in parameters.iter().zip(&values) {
                    validate(e, *parameter, false, value, s, b, c, source)?;
                }
            } else if ranged.0
                && let Value::Function(FunctionValue::Lambda(_, lambda)) = function
            {
                let source = &e.model.expression(lambda).origin;
                for (parameter, value) in parameters.iter().zip(&values) {
                    if e.model.refinements.contains_key(parameter) {
                        validate(e, *parameter, false, value, s, b, c, source)?;
                    }
                }
            }
            let mark = b.mark();
            for (name, value) in captured.0.iter().zip(captured.1) {
                b.bind(name.0, Some(*value));
            }
            for (parameter, value) in parameters.iter().zip(values) {
                b.bind(parameter.0, Some(value));
            }
            let result = (|| {
                if let Some(symbol) = result_symbol {
                    e.check_requires(symbol, s, b, c, source)?;
                    c.measures.push((symbol, None));
                }
                let result = body(e, value, s, b, c);
                if result_symbol.is_some() {
                    c.measures.pop();
                }
                result
            })();
            b.truncate(mark);
            let result = result?;
            let origin = || &e.model.expression(value).origin;
            if let Some(symbol) = result_symbol {
                validate(e, symbol, true, &result, s, b, c, origin())?;
            } else if ranged.1
                && let Value::Function(FunctionValue::Lambda(_, lambda)) = function
            {
                e.check_lambda_result(lambda, &result, s, b, origin())?;
            }
            Ok(result)
        },
        true,
    )
}
