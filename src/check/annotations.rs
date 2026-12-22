use super::*;

impl Checker<'_> {
    pub(super) fn scalar(&mut self, t: Type) -> Ty {
        self.model.types.add(t)
    }

    pub(super) fn want(&mut self, actual: Ty, t: Type, span: &Span) -> Result<()> {
        let expected = self.scalar(t);
        self.model.types.unify_found_first(actual, expected, span)
    }

    pub(super) fn apply_type(&mut self, target: Ty, application: Type, span: &Span) -> Result<()> {
        if std::mem::discriminant(self.model.types.get(target))
            == std::mem::discriminant(&application)
        {
            let application = self.scalar(application);
            self.model.types.unify(target, application, span)
        } else {
            self.want(target, application, span)
        }
    }

    pub(super) fn annotation(&mut self, t: &TypeSyntax) -> Result<Ty> {
        self.annotation_with_generics(t, &BTreeSet::new())
    }

    pub(super) fn annotation_with_generics(
        &mut self,
        t: &TypeSyntax,
        generics: &BTreeSet<String>,
    ) -> Result<Ty> {
        self.range_bounds(t)?;
        let kind = match (t.name.as_str(), t.args.as_slice()) {
            ("Int", []) => Type::Int,
            ("Bool", []) => Type::Bool,
            ("String", []) => Type::String,
            ("Set", [v]) => Type::Set(self.annotation_with_generics(v, generics)?),
            ("List", [v]) => Type::List(self.annotation_with_generics(v, generics)?),
            ("Map", [k, v]) => Type::Map(
                self.annotation_with_generics(k, generics)?,
                self.annotation_with_generics(v, generics)?,
            ),
            ("$Tuple", values) if values.len() >= 2 => Type::Tuple(
                values
                    .iter()
                    .map(|value| self.annotation_with_generics(value, generics))
                    .collect::<Result<_>>()?,
            ),
            ("fn", values) if !values.is_empty() => {
                if let Some(range) = values.iter().find_map(first_range) {
                    return Err(range.span.error(
                        "a range in a function type is not checked yet; write the range on the parameter or the result of the function that is passed",
                    ));
                }
                let (result, arguments) = values.split_last().unwrap();
                Type::Function(
                    arguments
                        .iter()
                        .map(|value| self.annotation_with_generics(value, generics))
                        .collect::<Result<_>>()?,
                    self.annotation_with_generics(result, generics)?,
                )
            }
            (name, []) if generics.contains(name) => Type::Generic(name.into()),
            (name, fields)
                if self.model.records.contains_key(name)
                    && self
                        .indices
                        .get(name)
                        .is_some_and(|index| self.declarations[*index].synthetic_eval) =>
            {
                for field in fields {
                    self.nested_range_bounds(field)?;
                }
                Type::Record(name.into())
            }
            (name, arguments)
                if self
                    .indices
                    .get(name)
                    .is_some_and(|index| !self.declarations[*index].type_parameters.is_empty()) =>
            {
                let parameters = &self.declarations[self.indices[name]].type_parameters;
                if arguments.len() != parameters.len() {
                    let expected = parameters.len();
                    let actual = arguments.len();
                    let message = if actual == 0 {
                        format!(
                            "type {name} expects {expected} type argument{}, but none were given; write {name}(...)",
                            if expected == 1 { "" } else { "s" }
                        )
                    } else {
                        format!(
                            "type {name} expects {expected} type argument{}, but {actual} {} given",
                            if expected == 1 { "" } else { "s" },
                            if actual == 1 { "was" } else { "were" }
                        )
                    };
                    return Err(t.span.error(message));
                }
                Type::Parameterized(
                    name.into(),
                    arguments
                        .iter()
                        .map(|argument| self.annotation_with_generics(argument, generics))
                        .collect::<Result<_>>()?,
                )
            }
            (name, []) if self.model.enums.contains_key(name) => Type::Enum(name.into()),
            (name, []) if self.model.records.contains_key(name) => Type::Record(name.into()),
            _ => return Err(t.span.error(format!("unsupported type {}", t.name))),
        };
        Ok(self.scalar(kind))
    }

    pub(super) fn range_bounds(&mut self, t: &TypeSyntax) -> Result<()> {
        if let Some(bounds) = &t.range {
            for bound in [&bounds.0, &bounds.1] {
                let bt = self.expr(bound, &Env::new(), false)?;
                self.want(bt, Type::Int, &bound.span)?;
            }
        }
        Ok(())
    }

    fn nested_range_bounds(&mut self, t: &TypeSyntax) -> Result<()> {
        self.range_bounds(t)?;
        for argument in &t.args {
            self.nested_range_bounds(argument)?;
        }
        Ok(())
    }

    pub(super) fn complete_type(&self, ty: Ty, visiting: &mut BTreeSet<String>) -> bool {
        self.complete_type_memo(ty, visiting, &mut BTreeMap::new(), &mut BTreeMap::new())
    }

    fn complete_type_memo(
        &self,
        ty: Ty,
        visiting: &mut BTreeSet<String>,
        completed: &mut BTreeMap<Ty, bool>,
        records: &mut BTreeMap<String, bool>,
    ) -> bool {
        let ty = self.model.types.root(ty);
        if let Some(complete) = completed.get(&ty) {
            return *complete;
        }
        let complete = match self.model.types.get(ty) {
            Type::Var => false,
            Type::Set(value) | Type::List(value) => {
                self.complete_type_memo(*value, visiting, completed, records)
            }
            Type::Map(key, value) => {
                self.complete_type_memo(*key, visiting, completed, records)
                    && self.complete_type_memo(*value, visiting, completed, records)
            }
            Type::Tuple(values) => values
                .iter()
                .all(|value| self.complete_type_memo(*value, visiting, completed, records)),
            Type::Record(name) => {
                if let Some(complete) = records.get(name) {
                    return *complete;
                }
                if !visiting.insert(name.clone()) {
                    return false;
                }
                let complete = self.model.records[name]
                    .constructors
                    .values()
                    .flatten()
                    .all(|(_, field)| {
                        self.complete_type_memo(*field, visiting, completed, records)
                    });
                visiting.remove(name);
                records.insert(name.clone(), complete);
                complete
            }
            Type::Parameterized(_, arguments) => arguments
                .iter()
                .all(|argument| self.complete_type_memo(*argument, visiting, completed, records)),
            Type::Function(arguments, result) => {
                arguments.iter().all(|argument| {
                    self.complete_type_memo(*argument, visiting, completed, records)
                }) && self.complete_type_memo(*result, visiting, completed, records)
            }
            _ => true,
        };
        completed.insert(ty, complete);
        complete
    }
}

fn first_range(t: &TypeSyntax) -> Option<&TypeSyntax> {
    if t.range.is_some() {
        return Some(t);
    }
    t.args.iter().find_map(first_range)
}

#[cfg(test)]
#[path = "completeness_diamond_tests.rs"]
mod diamond_tests;
