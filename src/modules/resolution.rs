use super::*;

pub(super) fn insert_symbol(
    symbols: &mut BTreeMap<String, Symbol>,
    name: &str,
    generated: String,
    public: bool,
    span: &Span,
) -> Result<()> {
    if let Some(first) = symbols.insert(
        name.to_string(),
        Symbol {
            generated,
            public,
            span: span.clone(),
        },
    ) {
        return Err(span.error(format!(
            "duplicate declaration {name}; first declared at {}:{}:{}",
            first.span.file, first.span.line, first.span.column
        )));
    }
    Ok(())
}

pub(super) fn environment<'a>(
    module: &ModuleData,
    modules: &BTreeMap<String, ModuleData>,
    aliases: &BTreeMap<String, String>,
    symbols: &'a BTreeMap<String, BTreeMap<String, Symbol>>,
) -> Result<Environment<'a>> {
    let mut globals = SymbolScope::borrowed(&symbols[&module.key]);
    let mut namespaces = BTreeMap::new();
    let mut star_built_ins = BTreeMap::new();
    for (use_decl, target) in module.parsed.uses.iter().zip(&module.imports) {
        let target_key = aliases
            .get(target)
            .cloned()
            .unwrap_or_else(|| target.clone());
        let target_module = &modules[&target_key];
        let exported = &symbols[&target_key];
        let boundary =
            module.source.package != target_module.source.package || target_module.source.builtin;
        let stateful_template = boundary
            && target_module
                .parsed
                .declarations
                .iter()
                .any(|declaration| matches!(declaration.kind, DeclKind::State { .. }));
        let parameters = target_module
            .parsed
            .declarations
            .iter()
            .filter(|&declaration| matches!(declaration.kind, DeclKind::Param(_)))
            .map(|declaration| declaration.name.clone())
            .collect::<Vec<_>>();
        namespaces.insert(
            use_decl.namespace.clone(),
            Namespace {
                package: use_decl.path.clone(),
                symbols: exported,
                boundary,
                stateful_template,
                parameters: parameters.clone(),
            },
        );
        if stateful_template && !matches!(use_decl.selection, UseSelection::Qualified) {
            return Err(use_decl.span.error(instance_required_message(
                &use_decl.namespace,
                &parameters,
                None,
            )));
        }
        let selected = match &use_decl.selection {
            UseSelection::Qualified => Vec::new(),
            UseSelection::Names(names) => names.clone(),
            UseSelection::All => exported.keys().cloned().collect(),
        };
        for name in selected {
            let Some(symbol) = exported.get(&name) else {
                return Err(use_decl
                    .span
                    .error(format!("{} has no name {name}", use_decl.path)));
            };
            if boundary && !symbol.public {
                return Err(use_decl
                    .span
                    .error(format!("{name} is not public in {}", use_decl.path)));
            }
            if let Some(first) = globals.insert(name.clone(), symbol.clone()) {
                return Err(use_decl.span.error(format!(
                    "imported name {name} clashes with {}:{}:{}",
                    first.span.file, first.span.line, first.span.column
                )));
            }
            if let Some(star) = star_names::StarName::of(use_decl, &name, symbol) {
                star_built_ins.insert(name, star);
            }
        }
    }
    Ok(Environment {
        globals,
        namespaces,
        instances: BTreeMap::new(),
        hidden: None,
        star_built_ins,
    })
}

pub(super) fn instance_required_message(
    module: &str,
    parameters: &[String],
    member: Option<&str>,
) -> String {
    let mut parameters = parameters.to_vec();
    parameters.sort();
    let bindings = parameters
        .iter()
        .map(|name| format!("{name} = ..."))
        .collect::<Vec<_>>()
        .join(", ");
    let named = member
        .map(|member| format!("{module}.{member}"))
        .unwrap_or_else(|| module.to_string());
    format!(
        "{module} declares state, so {named} needs an instance; declare one with\n  inst <name> = {module}({bindings}) and call <name>.{}",
        member.unwrap_or("<action>")
    )
}

pub(super) fn import_target(
    path: &str,
    package: Option<&str>,
    provider: &dyn SourceProvider,
) -> String {
    if path.starts_with("talia:") {
        path.to_string()
    } else if let Some(package) = package {
        let first = path.split('/').next().unwrap_or(path);
        if first == package || provider.is_dependency(first) {
            format!("{path}.tal")
        } else {
            format!("{package}/{path}.tal")
        }
    } else {
        format!("{path}.tal")
    }
}

pub(super) fn module_prefix(key: &str) -> String {
    let raw = if let Some(name) = key.strip_prefix("talia:") {
        format!("talia__{name}")
    } else {
        key.trim_end_matches(".tal").replace('/', "__")
    };
    let mut prefix = raw
        .chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() || character == '_' {
                character
            } else {
                '_'
            }
        })
        .collect::<String>();
    if !prefix.starts_with(|character: char| character.is_ascii_alphabetic() || character == '_') {
        prefix.insert(0, '_');
    }
    prefix
}

pub(super) fn constructor_prefix(key: &str) -> String {
    let mut prefix = module_prefix(key);
    if let Some(first) = prefix.get_mut(0..1) {
        first.make_ascii_uppercase();
    }
    prefix
}

pub(super) fn qualified_name(key: &str, name: &str) -> String {
    let module = if let Some(name) = key.strip_prefix("talia:") {
        format!("talia.{name}")
    } else {
        key.trim_end_matches(".tal").replace('/', ".")
    };
    format!("{module}.{name}")
}

pub(super) fn identifier(value: &str) -> bool {
    let mut characters = value.chars();
    characters
        .next()
        .is_some_and(|character| character.is_ascii_alphabetic() || character == '_')
        && characters.all(|character| character.is_ascii_alphanumeric() || character == '_')
}

pub(super) fn reject_reserved_separator(name: &str, span: &Span) -> Result<()> {
    if name.contains("__") {
        return Err(span.error(format!(
            "user-declared name {name} cannot contain `__`; it is reserved for generated names"
        )));
    }
    Ok(())
}

pub(super) fn synthetic(file: &str, message: impl Into<String>) -> Diagnostic {
    Span {
        file: file.into(),
        line: 1,
        column: 1,
        start: 0,
        end: 0,
        node: None,
    }
    .error(message)
}

pub(super) fn import_span(site: Option<&UseSite>, file: &str) -> Span {
    site.map(|site| site.span.clone()).unwrap_or(Span {
        file: file.into(),
        line: 1,
        column: 1,
        start: 0,
        end: 0,
        node: None,
    })
}

pub(super) fn cycle_error(
    site: Option<&UseSite>,
    chain: &[(String, String)],
    closing: &str,
) -> Diagnostic {
    let mut names = chain
        .iter()
        .map(|(_, name)| name.clone())
        .collect::<Vec<_>>();
    names.push(closing.to_string());
    import_span(site, closing).error(format!("import cycle: {}", names.join(" -> ")))
}
