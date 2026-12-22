use super::*;

pub(super) struct Schema {
    record: Record,
    pub(super) field_index: BTreeMap<String, Ty>,
    constructor_index: BTreeMap<String, BTreeMap<String, Ty>>,
    annotations: BTreeMap<String, BTreeMap<String, String>>,
}
impl std::ops::Deref for Schema {
    type Target = Record;
    fn deref(&self) -> &Record {
        &self.record
    }
}
impl Schema {
    fn new(record: Record) -> Self {
        fn fields(items: &[(String, Ty)]) -> BTreeMap<String, Ty> {
            let mut result = BTreeMap::new();
            for (name, ty) in items {
                result.entry(name.clone()).or_insert(*ty);
            }
            result
        }
        let constructors = record
            .constructors
            .iter()
            .map(|(name, values)| (name.clone(), fields(values)))
            .collect();
        let annotations = record
            .constructor_annotations
            .iter()
            .map(|(name, values)| {
                let mut annotations = BTreeMap::new();
                for (field, value) in values {
                    annotations
                        .entry(field.clone())
                        .or_insert_with(|| type_syntax_key(value.as_ref()));
                }
                (name.clone(), annotations)
            })
            .collect();
        Self {
            field_index: fields(&record.fields),
            record,
            constructor_index: constructors,
            annotations,
        }
    }
}

impl Checker<'_> {
    pub(super) fn record_schema(&mut self, owner: &str) -> std::sync::Arc<Schema> {
        self.record_schemas
            .entry(owner.to_owned())
            .or_insert_with(|| std::sync::Arc::new(Schema::new(self.model.records[owner].clone())))
            .clone()
    }

    pub(super) fn refresh_shared_fields(&mut self) {
        self.record_schemas.clear();
        let message_names = self
            .model
            .records
            .iter()
            .filter(|(_, record)| record.is_message())
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        for name in message_names {
            let record = &self.model.records[&name];
            let retained = record.fields.clone();
            let Some((first_constructor, first_fields)) = record.constructors.iter().next() else {
                continue;
            };
            let indexed = record
                .constructors
                .iter()
                .map(|(constructor, fields)| {
                    let mut annotations = BTreeMap::new();
                    for (name, annotation) in &record.constructor_annotations[constructor] {
                        annotations
                            .entry(name.as_str())
                            .or_insert(annotation.as_ref());
                    }
                    let mut values = BTreeMap::new();
                    for (field, ty) in fields {
                        values.entry(field.as_str()).or_insert_with(|| {
                            (
                                self.model.types.show(*ty),
                                type_syntax_key(annotations.get(field.as_str()).copied().flatten()),
                            )
                        });
                    }
                    (constructor.as_str(), values)
                })
                .collect::<BTreeMap<_, _>>();
            let first = &indexed[first_constructor.as_str()];
            let mut shared: Vec<(String, Ty)> = first_fields
                .iter()
                .filter(|(field, _)| {
                    indexed
                        .values()
                        .all(|fields| fields.get(field.as_str()) == first.get(field.as_str()))
                })
                .cloned()
                .collect();
            let mut present = shared
                .iter()
                .map(|(field, _)| field.clone())
                .collect::<BTreeSet<_>>();
            for field in retained {
                if present.insert(field.0.clone()) {
                    shared.push(field);
                }
            }
            self.model.records.get_mut(&name).unwrap().fields = shared;
        }
    }

    pub(super) fn shared_field(
        &mut self,
        owner: &str,
        field: &str,
        span: &Span,
    ) -> std::result::Result<Ty, Vec<String>> {
        let record = self.record_schema(owner);
        let missing = record
            .constructor_index
            .iter()
            .filter(|(_, fields)| !fields.contains_key(field))
            .map(|(constructor, _)| constructor.clone())
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            return Err(missing);
        }
        let mut candidates = record
            .constructor_index
            .iter()
            .map(|(constructor, fields)| {
                let ty = fields[field];
                (
                    constructor,
                    ty,
                    record.annotations[constructor][field].clone(),
                )
            });
        let (_, first_ty, first_annotation) = candidates.next().unwrap();
        let remaining = candidates.collect::<Vec<_>>();
        let first_display = self.model.types.show(first_ty);
        let incompatible = remaining
            .iter()
            .filter(|(_, ty, annotation)| {
                self.model.types.show(*ty) != first_display || annotation != &first_annotation
            })
            .map(|(constructor, _, _)| (*constructor).clone())
            .collect::<Vec<_>>();
        if incompatible.is_empty() {
            for (_, ty, _) in remaining {
                self.model
                    .types
                    .unify(first_ty, ty, span)
                    .expect("same displayed shared-field types unify");
            }
            Ok(first_ty)
        } else {
            Err(incompatible)
        }
    }

    pub(super) fn parameterized_shared_field(
        &mut self,
        record: &Schema,
        field: &str,
        span: &Span,
    ) -> std::result::Result<Ty, Vec<String>> {
        let missing = record
            .constructor_index
            .iter()
            .filter(|(_, fields)| !fields.contains_key(field))
            .map(|(constructor, _)| constructor.clone())
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            return Err(missing);
        }
        let fields = record
            .constructor_index
            .values()
            .map(|fields| fields[field])
            .collect::<Vec<_>>();
        let first = fields[0];
        for candidate in fields.into_iter().skip(1) {
            self.model
                .types
                .unify(first, candidate, span)
                .expect("instantiated shared-field types unify");
        }
        Ok(first)
    }

    pub(super) fn record_instance(&mut self, owner: &str) -> (std::sync::Arc<Schema>, Ty) {
        let schema = self.record_schema(owner);
        let declaration = &self.declarations[self.indices[owner]];
        if declaration.type_parameters.is_empty() {
            return (schema, self.scalar(Type::Record(owner.into())));
        }
        let parameter_names = declaration
            .type_parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect::<Vec<_>>();
        let mut variables = parameter_names
            .iter()
            .map(|name| (name.clone(), self.model.types.fresh()))
            .collect::<BTreeMap<_, _>>();
        let mut record = schema.record.clone();
        for fields in record.constructors.values_mut() {
            for (_, field) in fields {
                *field = self.model.types.instantiate(*field, &mut variables);
            }
        }
        for (_, field) in &mut record.fields {
            *field = self.model.types.instantiate(*field, &mut variables);
        }
        let arguments = parameter_names.iter().map(|name| variables[name]).collect();
        let ty = self.scalar(Type::Parameterized(owner.into(), arguments));
        (std::sync::Arc::new(Schema::new(record)), ty)
    }

    pub(super) fn record_for_arguments(
        &mut self,
        owner: &str,
        arguments: &[Ty],
    ) -> std::sync::Arc<Schema> {
        let declaration = &self.declarations[self.indices[owner]];
        let mut variables = declaration
            .type_parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.name.clone(), *argument))
            .collect::<BTreeMap<_, _>>();
        let mut record = self.model.records[owner].clone();
        for fields in record.constructors.values_mut() {
            for (_, field) in fields {
                *field = self.model.types.instantiate(*field, &mut variables);
            }
        }
        for (_, field) in &mut record.fields {
            *field = self.model.types.instantiate(*field, &mut variables);
        }
        std::sync::Arc::new(Schema::new(record))
    }

    pub(super) fn record_expression(
        &mut self,
        expression: &Expr,
        constructor: &str,
        copy: Option<&Expr>,
        fields: &[(String, Expr, Span)],
        env: &Env,
        temporal: bool,
    ) -> Result<Ty> {
        let Some(owner) = self.model.constructors.get(constructor).cloned() else {
            return Err(expression
                .span
                .error(format!("unknown record constructor {constructor}")));
        };
        if !self.model.records.contains_key(&owner) {
            return Err(expression
                .span
                .error(format!("constructor {constructor} has no fields")));
        }
        let (record, instance) = self.record_instance(&owner);
        if let Some(copy) = copy {
            if record.is_message() {
                return Err(expression.span.error(format!(
                    "record copy is not available on multi-constructor type {owner}\nhelp: use case to match {}",
                    join_or(&record.constructors.keys().map(String::as_str).collect::<Vec<_>>())
                )));
            }
            let copy_type = self.expr(copy, env, temporal)?;
            self.model
                .types
                .unify_found_first(copy_type, instance, &copy.span)?;
        }
        let constructor_fields = record
            .constructor_fields(constructor)
            .expect("constructor belongs to checked record type");
        let mut field_index = BTreeMap::new();
        for (name, ty) in constructor_fields {
            field_index.entry(name.as_str()).or_insert(ty);
        }
        let mut supplied = BTreeSet::new();
        for (name, value, field_span) in fields {
            if !supplied.insert(name) {
                return Err(field_span.error(format!("repeated record field {name}")));
            }
            let Some(&expected) = field_index.get(name.as_str()) else {
                let punned = matches!(&value.kind, ExprKind::Name(value) if value == name)
                    && value.span == *field_span;
                if punned {
                    return Err(field_span.error(format!(
                        "no field named {name} in {constructor}\nhelp: fields in {constructor}: {}",
                        constructor_fields
                            .iter()
                            .map(|(field, _)| field.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    )));
                }
                return Err(field_span.error(format!("unknown field {name} for record {owner}")));
            };
            let actual = self.expr(value, env, temporal)?;
            self.model.types.unify(*expected, actual, &value.span)?;
        }
        if copy.is_none() {
            let missing = constructor_fields
                .iter()
                .map(|(name, _)| name)
                .filter(|name| !supplied.contains(name))
                .cloned()
                .collect::<Vec<_>>();
            if !missing.is_empty() {
                return Err(expression.span.error(format!(
                    "missing record fields for {constructor}: {}",
                    missing.join(", ")
                )));
            }
        }
        self.parameterized_constructor_uses.push((
            instance,
            expression.span.clone(),
            owner,
            constructor.into(),
        ));
        Ok(instance)
    }
}
