use super::*;

impl Checker<'_> {
    pub(super) fn in_function_body(&self) -> bool {
        self.checking_function.as_deref().is_some_and(|name| {
            !self.model.names.is_action_predicate(name)
                && !self.model.names.is_reach_function(name)
                && !self.model.names.is_indexed_temporal_function(name)
        })
    }

    pub(super) fn function_prime_message(&self) -> String {
        let Some(name) = self.checking_function.as_deref() else {
            return "a fn cannot read the state after the step; prime the call instead: name(args)'"
                .into();
        };
        let arguments = self
            .indices
            .get(name)
            .and_then(|index| match &self.declarations[*index].kind {
                DeclKind::Fn(function) => Some(
                    function
                        .parameters
                        .iter()
                        .filter(|parameter| {
                            parameter.span.file == self.declarations[*index].span.file
                        })
                        .map(|parameter| parameter.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", "),
                ),
                _ => None,
            })
            .unwrap_or_else(|| "args".into());
        format!(
            "a fn cannot read the state after the step; prime the call instead: {name}({arguments})'"
        )
    }

    pub(super) fn function_instance(&mut self, name: &str) -> Ty {
        let scheme = self.model.globals[name];
        if self.checking_function.as_deref() == Some(name)
            || !self.model.generic_functions.contains_key(name)
        {
            scheme
        } else {
            self.model.types.instantiate(scheme, &mut BTreeMap::new())
        }
    }

    pub(super) fn authored_call(
        &mut self,
        name: &str,
        arguments: &[&Expr],
        actuals: &[Ty],
        span: &Span,
    ) -> Result<(Ty, Ty)> {
        let function_type = self.function_instance(name);
        let Type::Function(parameters, result) = self.model.types.get(function_type).clone() else {
            unreachable!("authored function has a function type")
        };
        let function = match &self.declarations[self.indices[name]].kind {
            DeclKind::Fn(function) => function,
            _ => unreachable!("authored call names a function"),
        };
        if parameters.len() != actuals.len() {
            return Err(span.error(format!("wrong argument count for {name}")));
        }
        let mut bindings: BTreeMap<String, (String, usize)> = BTreeMap::new();
        for (index, ((parameter, actual), argument)) in parameters
            .into_iter()
            .zip(actuals.iter().copied())
            .zip(arguments)
            .enumerate()
        {
            if self.model.types.contains_function(actual)
                && !matches!(self.model.types.get(parameter), Type::Function(..))
            {
                return Err(argument
                    .span
                    .error("function values can only be passed to function parameters"));
            }
            if self.checking_function.as_deref() != Some(name)
                && let Some(annotation) = &function.parameters[index].annotation
            {
                let mut occurrences = Vec::new();
                collect_generic_actuals(annotation, actual, &self.model.types, &mut occurrences);
                for (variable, ty) in occurrences {
                    if !self.model.types.complete(ty) || self.model.types.contains_generic(ty) {
                        continue;
                    }
                    let current = self.model.types.show(ty);
                    if let Some((previous, previous_argument)) = bindings.get(&variable)
                        && previous != &current
                    {
                        return Err(argument.span.error(format!(
                            "type variable {variable} is {previous} from argument {previous_argument} but {current} from argument {}",
                            index + 1
                        )));
                    }
                    bindings
                        .entry(variable)
                        .or_insert_with(|| (current, index + 1));
                }
            }
            self.model.types.unify(parameter, actual, &argument.span)?;
        }
        Ok((function_type, result))
    }
}
