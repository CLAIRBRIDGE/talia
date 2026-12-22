use super::*;

impl Checker<'_> {
    pub(super) fn arguments(&mut self, t: Ty, args: &[Param]) -> Result<Env> {
        self.arguments_with_generics(t, args, &BTreeSet::new())
    }

    pub(super) fn arguments_with_generics(
        &mut self,
        t: Ty,
        args: &[Param],
        generics: &BTreeSet<String>,
    ) -> Result<Env> {
        let types = match self.model.types.get(t) {
            Type::Function(a, _) => a.clone(),
            _ => unreachable!(),
        };
        let mut env = Env::new();
        for (arg, t) in args.iter().zip(types) {
            if arg.name != "_" && env.insert(arg.name.clone(), t).is_some() {
                return Err(arg.span.error("duplicate parameter"));
            }
            if let Some(a) = &arg.annotation {
                let at = self.annotation_with_generics(a, generics)?;
                self.model.types.unify_found_first(t, at, &a.span)?;
            }
        }
        Ok(env)
    }

    pub(super) fn bind(&self, env: &mut Env, name: &str, t: Ty, span: &Span) -> Result<()> {
        if name != "_" && env.insert(name.into(), t).is_some() {
            return Err(span.error(format!("duplicate local binding {name}")));
        }
        Ok(())
    }

    pub(super) fn bind_constructor_pattern(
        &mut self,
        pattern: &Pattern,
        input: Ty,
        env: &mut Env,
        span: &Span,
    ) -> Result<()> {
        let name = pattern.constructor_name();
        let Some(owner) = self.model.constructors.get(name).cloned() else {
            return Err(span.error(format!("unknown constructor {name} in binder pattern")));
        };
        if !self.model.records.contains_key(&owner) {
            return Err(span.error(format!("enum constructor {name} has no fields")));
        }
        let (record, instance) = self.record_instance(&owner);
        self.model.types.unify(input, instance, span)?;
        let expected = record
            .constructor_fields(name)
            .expect("known constructor fields");
        let mut field_index = BTreeMap::new();
        for (name, ty) in expected {
            field_index.entry(name.as_str()).or_insert(*ty);
        }
        let mut supplied = BTreeSet::new();
        let (fields, rest) = match pattern {
            Pattern::Name(_) if !expected.is_empty() => {
                return Err(span.error(format!(
                    "constructor {name} has fields; list every field or end the pattern with `..`"
                )));
            }
            Pattern::Name(_) => (&[][..], false),
            Pattern::Constructor { fields, rest, .. } => (fields.as_slice(), *rest),
            Pattern::Tuple(_) => {
                unreachable!("tuple pattern is handled before constructor pattern")
            }
        };
        let positional = expected.len() == 1
            && fields.len() == 1
            && !fields[0].named
            && fields[0].name != expected[0].0;
        if expected.len() > 1
            && fields
                .iter()
                .any(|field| !field.named && !field_index.contains_key(field.name.as_str()))
        {
            let named = expected
                .iter()
                .enumerate()
                .map(|(index, (field, _))| {
                    let binding = fields
                        .get(index)
                        .map_or("_", |provided| provided.binding.as_str());
                    format!("{field}: {binding}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            return Err(span.error(format!(
                "constructor {name} has several fields; write {name}({named})"
            )));
        }
        for field in fields {
            if positional {
                supplied.insert(expected[0].0.as_str());
                self.bind(env, &field.binding, expected[0].1, &field.span)?;
                continue;
            }
            if !supplied.insert(field.name.as_str()) {
                return Err(field
                    .span
                    .error(format!("repeated pattern field {}", field.name)));
            }
            let Some(ty) = field_index.get(field.name.as_str()) else {
                return Err(field.span.error(format!(
                    "unknown field {} for constructor {name}",
                    field.name
                )));
            };
            self.bind(env, &field.binding, *ty, &field.span)?;
        }
        if !rest {
            let missing = expected
                .iter()
                .map(|(field, _)| field)
                .filter(|field| !supplied.contains(field.as_str()))
                .cloned()
                .collect::<Vec<_>>();
            if !missing.is_empty() {
                return Err(span.error(format!(
                    "constructor pattern {name} is missing fields: {}\nhelp: list them or end the pattern with `..`",
                    missing.join(", ")
                )));
            }
        }
        Ok(())
    }

    pub(super) fn bind_constructor_name(
        &mut self,
        name: &str,
        input: Ty,
        span: &Span,
        place: &str,
    ) -> Result<()> {
        if name == "True" || name == "False" {
            let pattern = self.scalar(Type::Bool);
            return self.model.types.unify(input, pattern, span);
        }
        let Some(owner) = self.model.constructors.get(name).cloned() else {
            return Err(span.error(format!(
                "unknown constructor {name} in {place}\n{}",
                constructor_name_help(name)
            )));
        };
        let Some(record) = self.model.records.get(&owner).cloned() else {
            let pattern = self.scalar(Type::Enum(owner));
            return self.model.types.unify(input, pattern, span);
        };
        let fields = record
            .constructor_fields(name)
            .expect("known constructor fields");
        if !fields.is_empty() {
            return Err(span.error(format!(
                "constructor {name} has fields; list every field or end the pattern with `..`"
            )));
        }
        let (_, instance) = self.record_instance(&owner);
        self.model.types.unify(input, instance, span)
    }

    pub(super) fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        input: Ty,
        env: &mut Env,
        span: &Span,
        place: &str,
    ) -> Result<()> {
        match pattern {
            Pattern::Tuple(elements) => {
                let types = match self.model.types.get(input).clone() {
                    Type::Tuple(types) => types,
                    Type::Var => {
                        let types = elements
                            .iter()
                            .map(|_| self.model.types.fresh())
                            .collect::<Vec<_>>();
                        self.want(input, Type::Tuple(types.clone()), span)?;
                        types
                    }
                    _ => {
                        return Err(span.error(format!(
                            "tuple pattern needs a tuple, found {}",
                            self.model.types.show(input)
                        )));
                    }
                };
                if elements.len() != types.len() {
                    return Err(span.error(format!(
                        "tuple pattern has {} positions but the value has {}",
                        elements.len(),
                        types.len()
                    )));
                }
                for (element, ty) in elements.iter().zip(types) {
                    self.bind_pattern(element, ty, env, span, place)?;
                }
                Ok(())
            }
            Pattern::Constructor { .. } => self.bind_constructor_pattern(pattern, input, env, span),
            Pattern::Name(name) if Pattern::names_constructor(name) => {
                self.bind_constructor_name(name, input, span, place)
            }
            Pattern::Name(name) => self.bind(env, name, input, span),
        }
    }

    pub(super) fn block(&mut self, b: &Block, outer: &Env, temporal: bool) -> Result<Ty> {
        let saved = self.let_values.clone();
        let result = (|| {
            let mut env = outer.clone();
            for (n, e) in &b.bindings {
                let t = self.expr(e, &env, temporal)?;
                self.bind(&mut env, n, t, &e.span)?;
                if n != "_" {
                    self.let_values.insert(n.clone(), e.clone());
                }
            }
            self.expr(&b.value, &env, temporal)
        })();
        self.let_values = saved;
        result
    }
}

pub(crate) fn constructor_name_help(name: &str) -> String {
    format!(
        "help: a capitalized name in a pattern matches a constructor; a binder name starts with a lower-case letter: write {}",
        super::names::to_snake_case(name)
    )
}
