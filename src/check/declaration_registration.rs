use super::*;

impl Checker<'_> {
    pub(super) fn register_declarations(&mut self, decls: &[Decl]) -> Result<()> {
        let user_names = !self.model.names.written_names_checked();
        if user_names {
            validate_authored_names(decls, &self.model.names)?;
        }
        for declaration in decls {
            validate_type_parameters(declaration)?;
        }
        for (i, d) in decls.iter().enumerate() {
            if user_names && d.name.contains("__") && self.model.names.display(&d.name) == d.name {
                return Err(d.span.error(format!(
                    "user-declared name {} cannot contain `__`; it is reserved for generated names",
                    d.name
                )));
            }
            if [
                "all", "any", "Int", "Bool", "String", "Set", "List", "Map", "Type", "_",
            ]
            .contains(&d.name.as_str())
                || (matches!(d.name.as_str(), "min" | "max") && !matches!(d.kind, DeclKind::Fn(_)))
            {
                return Err(d
                    .span
                    .error(format!("builtin name cannot be redeclared: {}", d.name)));
            }
            if self.indices.insert(d.name.clone(), i).is_some() {
                return Err(d.span.error(format!("duplicate declaration {}", d.name)));
            }
            if let DeclKind::Enum(cases) = &d.kind {
                if cases.is_empty() {
                    return Err(d.span.error("an enum must have at least one constructor"));
                }
                self.model.enums.insert(d.name.clone(), cases.clone());
                for name in cases {
                    if user_names && name.contains("__") && self.model.names.display(name) == name {
                        return Err(d.span.error(format!(
                            "user-declared name {name} cannot contain `__`; it is reserved for generated names"
                        )));
                    }
                    if !name.starts_with(|c: char| c.is_ascii_uppercase()) || name == "Nat" {
                        return Err(d.span.error(format!("invalid constructor name {name}")));
                    }
                    if self
                        .model
                        .constructors
                        .insert(name.clone(), d.name.clone())
                        .is_some()
                    {
                        return Err(d.span.error(format!("ambiguous constructor {name}")));
                    }
                }
            } else if let DeclKind::Record {
                constructor,
                fields: _,
            } = &d.kind
            {
                if user_names
                    && constructor.contains("__")
                    && self.model.names.display(constructor) == constructor
                {
                    return Err(d.span.error(format!(
                        "user-declared name {constructor} cannot contain `__`; it is reserved for generated names"
                    )));
                }
                if !constructor.starts_with(|c: char| c.is_ascii_uppercase())
                    || constructor == "Nat"
                {
                    return Err(d
                        .span
                        .error(format!("invalid constructor name {constructor}")));
                }
                if self
                    .model
                    .constructors
                    .insert(constructor.clone(), d.name.clone())
                    .is_some()
                {
                    return Err(d.span.error(format!("ambiguous constructor {constructor}")));
                }
                self.model.records.insert(
                    d.name.clone(),
                    Record {
                        constructor: constructor.clone(),
                        fields: Vec::new(),
                        constructors: BTreeMap::from([(constructor.clone(), Vec::new())]),
                        constructor_annotations: BTreeMap::new(),
                    },
                );
            } else if let DeclKind::Message(constructors) = &d.kind {
                if constructors.is_empty() {
                    return Err(d
                        .span
                        .error("a message type must have at least one constructor"));
                }
                let mut variants = BTreeMap::new();
                for constructor in constructors {
                    if user_names
                        && constructor.name.contains("__")
                        && self.model.names.display(&constructor.name) == constructor.name
                    {
                        return Err(constructor.span.error(format!(
                            "user-declared name {} cannot contain `__`; it is reserved for generated names",
                            constructor.name
                        )));
                    }
                    if !constructor
                        .name
                        .starts_with(|c: char| c.is_ascii_uppercase())
                        || constructor.name == "Nat"
                    {
                        return Err(constructor
                            .span
                            .error(format!("invalid constructor name {}", constructor.name)));
                    }
                    if self
                        .model
                        .constructors
                        .insert(constructor.name.clone(), d.name.clone())
                        .is_some()
                    {
                        return Err(constructor
                            .span
                            .error(format!("ambiguous constructor {}", constructor.name)));
                    }
                    variants.insert(constructor.name.clone(), Vec::new());
                }
                self.model.records.insert(
                    d.name.clone(),
                    Record {
                        constructor: String::new(),
                        fields: Vec::new(),
                        constructors: variants,
                        constructor_annotations: BTreeMap::new(),
                    },
                );
            }
        }
        Ok(())
    }
    pub(super) fn register_global_types(&mut self, decls: &[Decl]) -> Result<()> {
        for d in decls {
            if self.model.constructors.contains_key(&d.name)
                && !matches!(&d.kind, DeclKind::Record { constructor, .. } if constructor == &d.name)
                && !matches!(&d.kind, DeclKind::Message(constructors) if constructors.iter().any(|constructor| constructor.name == d.name))
            {
                return Err(d.span.error("declaration conflicts with a constructor"));
            }
            let t = match &d.kind {
                DeclKind::Enum(_) => {
                    let v = self.scalar(Type::Enum(d.name.clone()));
                    self.scalar(Type::Set(v))
                }
                DeclKind::Record { .. } | DeclKind::Message(_) => {
                    let v = if d.type_parameters.is_empty() {
                        self.scalar(Type::Record(d.name.clone()))
                    } else {
                        let arguments = d
                            .type_parameters
                            .iter()
                            .map(|parameter| self.scalar(Type::Generic(parameter.name.clone())))
                            .collect();
                        self.scalar(Type::Parameterized(d.name.clone(), arguments))
                    };
                    self.scalar(Type::Set(v))
                }
                DeclKind::Fn(function) => {
                    let a = function
                        .parameters
                        .iter()
                        .map(|_| self.model.types.fresh())
                        .collect();
                    let r = self.model.types.fresh();
                    self.scalar(Type::Function(a, r))
                }
                DeclKind::Action(args, _)
                | DeclKind::Update(args, _)
                | DeclKind::Branch(args, _) => {
                    let a = args.iter().map(|_| self.model.types.fresh()).collect();
                    let r = self.scalar(Type::Bool);
                    self.scalar(Type::Function(a, r))
                }
                DeclKind::Property(..)
                | DeclKind::Assume(_)
                | DeclKind::Init(_)
                | DeclKind::Step(_)
                | DeclKind::Spec { .. } => self.scalar(Type::Bool),
                _ => self.model.types.fresh(),
            };
            self.model.globals.insert(d.name.clone(), t);
        }
        Ok(())
    }
    pub(super) fn register_record_fields(&mut self, decls: &[Decl]) -> Result<()> {
        for d in decls {
            let constructors: Vec<(&str, &[Param])> = match &d.kind {
                DeclKind::Record {
                    constructor,
                    fields,
                } => vec![(constructor, fields)],
                DeclKind::Message(constructors) => constructors
                    .iter()
                    .map(|constructor| (constructor.name.as_str(), constructor.fields.as_slice()))
                    .collect(),
                _ => continue,
            };
            for (constructor, fields) in constructors {
                let mut seen = BTreeSet::new();
                let mut resolved = Vec::new();
                for field in fields {
                    if matches!(&d.kind, DeclKind::Message(_)) && field.name == "tag" {
                        return Err(field
                            .span
                            .error("field name tag is reserved for multi-constructor types"));
                    }
                    if !seen.insert(field.name.clone()) {
                        return Err(field
                            .span
                            .error(format!("duplicate record field {}", field.name)));
                    }
                    let ty = if let Some(annotation) = &field.annotation {
                        if d.type_parameters.is_empty() {
                            self.annotation(annotation)?
                        } else {
                            let variables = d
                                .type_parameters
                                .iter()
                                .map(|parameter| parameter.name.clone())
                                .collect();
                            self.annotation_with_generics(annotation, &variables)?
                        }
                    } else {
                        self.model.types.fresh()
                    };
                    if self.model.types.contains_function(ty) {
                        return Err(field
                            .span
                            .error("function values cannot be stored in a record"));
                    }
                    resolved.push((field.name.clone(), ty));
                }
                let record = self.model.records.get_mut(&d.name).unwrap();
                record
                    .constructors
                    .insert(constructor.to_string(), resolved.clone());
                record.constructor_annotations.insert(
                    constructor.to_string(),
                    fields
                        .iter()
                        .map(|field| (field.name.clone(), field.annotation.clone()))
                        .collect(),
                );
                if !record.is_message() {
                    record.fields = resolved;
                }
            }
        }
        self.refresh_shared_fields();
        Ok(())
    }
}
