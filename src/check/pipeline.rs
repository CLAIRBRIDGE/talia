use super::*;

pub(super) fn input_span(declarations: &[Decl]) -> &Span {
    &declarations
        .iter()
        .find(|declaration| matches!(declaration.kind, DeclKind::Init(_)))
        .or_else(|| {
            declarations
                .iter()
                .find(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
        })
        .or_else(|| {
            declarations
                .iter()
                .find(|declaration| !declaration.span.file.starts_with("talia:"))
        })
        .unwrap_or(&declarations[0])
        .span
}

pub fn check(declarations: Vec<Decl>) -> Result<Checked> {
    let names = crate::modules::NameTable::identity(&declarations);
    check_with_names(declarations, names)
}

pub fn check_with_names(
    declarations: Vec<Decl>,
    names: crate::modules::NameTable,
) -> Result<Checked> {
    crate::ledger_scope!(Model);
    if declarations.is_empty() {
        return check_once(declarations, names);
    }
    let authored = declarations.clone();
    if names.authored_precedence_rewrites().is_none() {
        precedence::rewrites(&authored).map_err(|error| translate_diagnostic(error, &names))?;
    }
    let (mut declarations, mut names) = crate::modules::inject_core_prelude(declarations, names)?;
    names.clear_indexed_reaches();
    declarations.retain(|d| !d.name.contains(crate::modules::INDEXED_REACH_MARK));
    let mut checked = if names.indexed_reach_carriers().is_empty() {
        check_with_prelude(declarations, names)?
    } else {
        let checked = check_with_prelude(declarations.clone(), names.clone())?;
        indexed_reach::expand(checked, declarations, names)
    };
    checked.authored_declarations = authored;
    Ok(checked)
}

pub(super) fn check_with_prelude(
    declarations: Vec<Decl>,
    names: crate::modules::NameTable,
) -> Result<Checked> {
    if declarations
        .iter()
        .any(|declaration| !declaration.type_parameters.is_empty())
    {
        let preliminary = check_once(declarations.clone(), names.clone())?;
        let (declarations, names) = monomorphize::run(declarations, &preliminary, names)?;
        let mut checked = check_once(declarations, names)?;
        checked.precedence_rewrites = preliminary.precedence_rewrites;
        return Ok(checked);
    }
    check_once(declarations, names)
}

pub(super) fn check_once(
    mut declarations: Vec<Decl>,
    mut names: crate::modules::NameTable,
) -> Result<Checked> {
    if declarations.is_empty() {
        return Err(Span {
            file: "<input>".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 0,
            node: None,
        }
        .error("no declarations"));
    }
    let mut precedence_rewrites = if let Some(rewrites) = names.take_authored_precedence_rewrites()
    {
        rewrites
    } else {
        precedence::rewrites(&declarations).map_err(|error| translate_diagnostic(error, &names))?
    };
    for rewrite in &mut precedence_rewrites {
        rewrite.message = names.translate_text(&rewrite.message);
    }
    if !names.written_names_checked() {
        authored_assert_names(&declarations)?;
    } else if let Some(error) = names.first_written_name_error() {
        return Err(error);
    }
    let assertions = collect_assertions(&declarations, &names)
        .map_err(|error| translate_diagnostic(error, &names))?;
    let uses_enabled = normalize::uses_enabled(&declarations);
    let mut prime_rewrites = canonicalize_property_primes(&mut declarations)
        .map_err(|error| translate_diagnostic(error, &names))?;
    prime_rewrites.retain(|rewrite| rewrite.span.start < rewrite.span.end);
    for rewrite in &mut prime_rewrites {
        rewrite.canonical = names.translate_text(&rewrite.canonical);
        rewrite.message = names.translate_text(&rewrite.message);
    }
    if !declarations
        .iter()
        .any(|declaration| matches!(declaration.kind, DeclKind::Spec { .. }))
    {
        let span = input_span(&declarations).clone();
        declarations.push(Decl {
            name: "main".into(),
            name_span: span.clone(),
            type_parameters: Vec::new(),
            kind: DeclKind::Spec {
                alias: None,
                body: None,
                fairness: Vec::new(),
                refinements: Vec::new(),
                symmetry: None,
                runs: Vec::new(),
                constraints: Vec::new(),
                action_constraints: Vec::new(),
                view: None,
                checks: Vec::new(),
            },
            span,
            public: false,
            expectations: Vec::new(),
            allowances: Vec::new(),
            env: false,
            synthetic_eval: false,
            process: None,
        });
    }
    let step_names = step_names(&declarations, &names);
    let mut c = Checker {
        declarations: &declarations,
        model: Checked {
            binding_names: BTreeMap::new(),
            source_types: type_keys::SourceTypes::default(),
            resolved_builtins: BTreeMap::new(),
            resolved_calls: BTreeMap::new(),
            authored_calls: BTreeSet::new(),
            map_key_spans: BTreeMap::new(),
            guard_calls: BTreeSet::new(),
            authored_declarations: Vec::new(),
            declarations: Vec::new(),
            types: Types::default(),
            globals: BTreeMap::new(),
            generic_functions: BTreeMap::new(),
            constructors: BTreeMap::new(),
            enums: BTreeMap::new(),
            records: BTreeMap::new(),
            order: vec![],
            names,
            enabled_uses: Vec::new(),
            prime_rewrites,
            precedence_rewrites,
            implicit_calls: Vec::new(),
            implicit_call_indices: BTreeMap::new(),
            assertions,
            symmetries: Vec::new(),
        },
        indices: BTreeMap::new(),
        cases: vec![],
        prime_context: PrimeContext::Forbidden,
        deferred: vec![],
        ordered_types: vec![],
        checking_function: None,
        checking_action: None,
        enabled_allowed: false,
        synthetic_eval: false,
        let_values: ScopeMap::new(),
        record_schemas: BTreeMap::new(),
        narrowed_options: FactSet::default(),
        parameterized_constructor_uses: Vec::new(),
        unreachable_uses: Vec::new(),
        map_literals: BTreeMap::new(),
        step_names,
    };
    let display_names = c.model.names.without_mapped_instances();
    c.run()
        .map_err(|error| translate_diagnostic(error, &display_names))?;
    let map_literals = std::mem::take(&mut c.map_literals);
    let mut model = c.model;
    model.declarations = declarations;
    map_keys::validate(&model, &map_literals)
        .map_err(|error| translate_diagnostic(error, &display_names))?;
    model.map_key_spans = map_keys::key_spans(&map_literals);
    type_keys::verify(&model).map_err(|error| translate_diagnostic(error, &display_names))?;
    symmetry::validate(&mut model).map_err(|error| translate_diagnostic(error, &display_names))?;
    let mut model = normalize::run(model, uses_enabled)
        .map_err(|error| translate_diagnostic(error, &display_names))?;
    type_keys::verify(&model).map_err(|error| translate_diagnostic(error, &display_names))?;
    spec::validate_fairness_choices(&model)
        .map_err(|error| translate_diagnostic(error, &display_names))?;
    model.names.record_action_parameters(&model.declarations);
    Ok(model)
}

pub(super) fn authored_assert_names(declarations: &[Decl]) -> Result<()> {
    fn visit(statements: &[Stmt]) -> Result<()> {
        for statement in statements {
            match &statement.kind {
                StmtKind::Assert {
                    name, name_span, ..
                } if name.contains("__") => names::validate_snake_name(name, name_span)?,
                StmtKind::Choose { body, .. } | StmtKind::Inline(body) => visit(body)?,
                _ => {}
            }
        }
        Ok(())
    }
    for declaration in declarations {
        if declaration.name.contains("__") || declaration.name.starts_with('$') {
            continue;
        }
        if let DeclKind::Action(_, statements)
        | DeclKind::Update(_, statements)
        | DeclKind::Branch(_, statements)
        | DeclKind::Step(statements) = &declaration.kind
        {
            visit(statements)?;
        }
    }
    Ok(())
}

pub(super) fn collect_assertions(
    declarations: &[Decl],
    table: &crate::modules::NameTable,
) -> Result<Vec<Assertion>> {
    fn visit(
        statements: &[Stmt],
        names: &mut BTreeMap<String, Span>,
        output: &mut Vec<Assertion>,
    ) -> Result<()> {
        for statement in statements {
            match &statement.kind {
                StmtKind::Assert {
                    name, name_span, ..
                } => {
                    if names.contains_key(name) {
                        return Err(name_span.error(format!("duplicate property name {name}")));
                    }
                    names.insert(name.clone(), name_span.clone());
                    output.push(Assertion {
                        name: name.clone(),
                        span: statement.span.clone(),
                    });
                }
                StmtKind::Choose { body, .. } | StmtKind::Inline(body) => {
                    visit(body, names, output)?
                }
                _ => {}
            }
        }
        Ok(())
    }

    let mut names = declarations
        .iter()
        .filter_map(|declaration| {
            let property = match declaration.kind {
                DeclKind::Property(..) => true,
                DeclKind::Fn(_) => {
                    table.indexed_job(&declaration.name).is_some()
                        || table.is_indexed_property(&declaration.name)
                }
                _ => false,
            };
            property.then_some((declaration.name.clone(), declaration.span.clone()))
        })
        .collect::<BTreeMap<_, _>>();
    let mut output = Vec::new();
    for declaration in declarations {
        let statements = match &declaration.kind {
            DeclKind::Action(_, statements)
            | DeclKind::Update(_, statements)
            | DeclKind::Branch(_, statements)
            | DeclKind::Step(statements) => statements,
            _ => continue,
        };
        visit(statements, &mut names, &mut output)?;
    }
    Ok(output)
}

pub(super) fn translate_diagnostic(
    mut diagnostic: Diagnostic,
    names: &crate::modules::NameTable,
) -> Diagnostic {
    diagnostic.message = names.translate_text(&diagnostic.message);
    diagnostic
}
