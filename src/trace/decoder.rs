use super::*;

#[derive(Clone)]
pub(super) struct ActionMeta {
    pub(super) name: String,
    pub(super) generated: String,
    pub(super) parameters: Vec<String>,
    pub(super) writes: BTreeSet<String>,
    pub(super) literals: BTreeMap<String, Value>,
    pub(super) source: Span,
    pub(super) group: bool,
    mixed_dispatch: bool,
}

pub(super) struct VariableMeta {
    pub(super) source_name: String,
    pub(super) integer_range_domain: bool,
    pub(super) ty: Ty,
}

pub(super) struct Decoder<'a> {
    pub(super) build: &'a Build,
    pub(super) model: &'a Checked,
    pub(super) variables: BTreeMap<String, VariableMeta>,
    pub(super) enum_values: BTreeMap<String, String>,
    pub(super) actions: Vec<ActionMeta>,
    pub(super) init: Option<Span>,
    index: decoder_index::MetadataIndex,
}

impl<'a> Decoder<'a> {
    pub(super) fn new(build: &'a Build, model: &'a Checked) -> Self {
        let mut variables = BTreeMap::new();
        let mut enum_values = BTreeMap::new();
        let mut actions = vec![];
        let mut init = None;
        let mut fragment_cache = BTreeMap::new();
        let constants: BTreeMap<_, _> = model
            .declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Const(value, _) => Some((declaration.name.as_str(), value)),
                _ => None,
            })
            .collect();
        let fragments: BTreeMap<_, _> = model
            .declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Update(_, body) => Some((declaration.name.as_str(), body.as_slice())),
                _ => None,
            })
            .collect();
        for declaration in &model.declarations {
            match &declaration.kind {
                DeclKind::State { domain, .. } => {
                    variables.insert(
                        format!("v_{}", declaration.name),
                        VariableMeta {
                            source_name: declaration.name.clone(),
                            ty: model.globals[&declaration.name],
                            integer_range_domain: domain
                                .as_ref()
                                .is_some_and(|domain| integer_range(domain, &constants)),
                        },
                    );
                }
                DeclKind::Enum(cases) => {
                    for case in cases {
                        enum_values.insert(format!("{}.{}", declaration.name, case), case.clone());
                        enum_values.insert(
                            crate::plan::symmetry_model_value(model, &declaration.name, case),
                            case.clone(),
                        );
                    }
                }
                DeclKind::Init(_) => init = Some(declaration.span.clone()),
                DeclKind::Action(parameters, body) => {
                    let mut writes = BTreeSet::new();
                    let mut literals = BTreeMap::new();
                    let (invokes, updates) = action_shape(body);
                    collect_writes(
                        body,
                        &fragments,
                        &mut writes,
                        &mut literals,
                        &mut fragment_cache,
                    );
                    actions.push(ActionMeta {
                        name: declaration.name.clone(),
                        generated: format!("action_{}", declaration.name),
                        parameters: parameters
                            .iter()
                            .map(|parameter| model.binding_name(&parameter.name).to_string())
                            .collect(),
                        group: invokes && !updates,
                        mixed_dispatch: invokes && updates,
                        writes,
                        literals,
                        source: declaration.span.clone(),
                    });
                }
                _ => {}
            }
        }
        let index = decoder_index::MetadataIndex::new(&actions, build);
        Self {
            index,
            build,
            model,
            variables,
            enum_values,
            actions,
            init,
        }
    }
    pub(super) fn value(&self, text: &str) -> Value {
        decode_value(parse_value(text), &self.enum_values)
    }
    pub(super) fn state_value(&self, generated: &str, text: &str) -> Value {
        let Some(meta) = self.variables.get(generated) else {
            return self.value(text);
        };
        let mut value = parse_value(text);
        if meta.integer_range_domain
            && let Value::Sequence(values) = value
        {
            value = Value::Map(
                values
                    .into_iter()
                    .enumerate()
                    .map(|(index, value)| (Value::Int((index + 1).to_string()), value))
                    .collect(),
            );
        }
        self.typed(value, meta.ty, true)
    }
    pub(super) fn typed_value(&self, value: Value, ty: Ty) -> Value {
        self.typed(value, ty, false)
    }
    fn typed(&self, value: Value, ty: Ty, raw: bool) -> Value {
        match (value, self.model.types.get(ty)) {
            (Value::Map(entries), Type::Record(name)) => {
                let record = &self.model.records[name];
                let mut values: BTreeMap<_, _> = entries
                    .into_iter()
                    .filter_map(|(key, value)| match key {
                        Value::Atom(name) | Value::String(name) => Some((name, value)),
                        _ => None,
                    })
                    .collect();
                if record.is_message() {
                    let constructor = values.remove("tag").and_then(|value| match value {
                        Value::String(name) | Value::Atom(name) => Some(name),
                        _ => None,
                    });
                    let payload = (!raw).then(|| values.remove("value")).flatten();
                    if let Some(Value::Map(entries)) = payload {
                        values = entries
                            .into_iter()
                            .filter_map(|(key, value)| match key {
                                Value::Atom(name) | Value::String(name) => Some((name, value)),
                                _ => None,
                            })
                            .collect();
                    }
                    if let Some(constructor) = constructor
                        && let Some(fields) = record.constructor_fields(&constructor)
                    {
                        return Value::Record(
                            constructor,
                            fields
                                .iter()
                                .filter_map(|(field, ty)| {
                                    values
                                        .remove(field)
                                        .map(|value| (field.clone(), self.typed(value, *ty, raw)))
                                })
                                .collect(),
                        );
                    }
                    return Value::Map(
                        values
                            .into_iter()
                            .map(|(key, value)| (Value::String(key), self.decoded(value, raw)))
                            .collect(),
                    );
                }
                Value::Record(
                    record.constructor.clone(),
                    record
                        .fields
                        .iter()
                        .filter_map(|(field, ty)| {
                            values
                                .remove(field)
                                .map(|value| (field.clone(), self.typed(value, *ty, raw)))
                        })
                        .collect(),
                )
            }
            (Value::Sequence(values), Type::List(element)) => Value::List(
                values
                    .into_iter()
                    .map(|value| self.typed(value, *element, raw))
                    .collect(),
            ),
            (Value::Sequence(values), Type::Tuple(elements)) => Value::Tuple(
                values
                    .into_iter()
                    .zip(elements)
                    .map(|(value, element)| self.typed(value, *element, raw))
                    .collect(),
            ),
            (Value::Set(values), Type::Set(element)) => Value::Set(
                values
                    .into_iter()
                    .map(|value| self.typed(value, *element, raw))
                    .collect(),
            ),
            (Value::Map(entries), Type::Map(key, element)) => Value::Map(
                entries
                    .into_iter()
                    .map(|(k, v)| (self.typed(k, *key, raw), self.typed(v, *element, raw)))
                    .collect(),
            ),
            (Value::Sequence(values), Type::Map(_, element)) => Value::Map(
                values
                    .into_iter()
                    .enumerate()
                    .map(|(index, value)| {
                        (
                            Value::Int((index + 1).to_string()),
                            self.typed(value, *element, raw),
                        )
                    })
                    .collect(),
            ),
            (Value::Atom(text), Type::String) => Value::String(text),
            (value, Type::String) => value,
            (value, _) => self.decoded(value, raw),
        }
    }
    fn decoded(&self, value: Value, raw: bool) -> Value {
        if raw {
            decode_value(value, &self.enum_values)
        } else {
            value
        }
    }
    pub(super) fn action(&self, label: &str, line: Option<usize>, changes: &[Change]) -> Action {
        let invocation = label
            .trim()
            .trim_start_matches('<')
            .split(" line ")
            .next()
            .unwrap_or(label)
            .trim_end_matches('>');
        let generated = invocation.split('(').next().unwrap_or(invocation).trim();
        let mut selected = self
            .index
            .generated
            .get(generated)
            .map(|index| &self.actions[*index]);
        if selected.is_none()
            && let Some(line) = line
        {
            selected = self
                .index
                .mapping(line, self.build)
                .and_then(|(_, name, _)| self.index.names.get(name))
                .map(|index| &self.actions[*index]);
        }
        if selected.is_none() && self.names_no_action(generated) {
            return Action {
                name: String::new(),
                arguments: vec![],
                source: None,
            };
        }
        if selected.is_none() {
            let changed: BTreeSet<_> = changes
                .iter()
                .map(|change| root_path(&change.path))
                .collect();
            let candidates = self
                .index
                .writes
                .get(&changed)
                .into_iter()
                .flatten()
                .map(|index| &self.actions[*index])
                .filter(|action| literals_match(action, changes))
                .collect::<Vec<_>>();
            if candidates.len() == 1 {
                selected = Some(candidates[0]);
            }
        }
        let Some(action) = selected else {
            return Action {
                name: self.index.source_name(generated, self.build),
                arguments: vec![],
                source: line
                    .and_then(|line| self.index.mapping(line, self.build))
                    .map(|(_, _, span)| span.clone()),
            };
        };
        Action {
            name: action.name.clone(),
            arguments: invocation_args(invocation, action, self),
            source: Some(action.source.clone()),
        }
    }

    pub(super) fn is_mixed_dispatch(&self, action: &Action) -> bool {
        self.index.names.get(&action.name).is_some_and(|index| {
            let meta = &self.actions[*index];
            meta.mixed_dispatch && action.source.as_ref() == Some(&meta.source)
        })
    }

    fn names_no_action(&self, generated: &str) -> bool {
        self.model.declarations.iter().any(|declaration| {
            crate::plan::global_name(declaration) == generated
                && match &declaration.kind {
                    DeclKind::Step(_) | DeclKind::Branch(..) => true,
                    DeclKind::Action(_, body) => action_shape(body) == (true, false),
                    _ => false,
                }
        })
    }
}

fn integer_range(
    expression: &crate::ast::Expr,
    constants: &BTreeMap<&str, &crate::ast::Expr>,
) -> bool {
    match &expression.kind {
        ExprKind::Binary(operator, lower, _) if operator == ".." => {
            matches!(lower.kind, ExprKind::Int(ref value) if value == "1")
        }
        ExprKind::Call(callee, values)
            if crate::check::call_name(callee).as_deref() == Some("set.range")
                && values.len() == 2
                && matches!(values[0].kind, ExprKind::Int(ref value) if value == "1") =>
        {
            true
        }
        ExprKind::Name(name) => constants
            .get(name.as_str())
            .is_some_and(|value| integer_range(value, constants)),
        _ => false,
    }
}
