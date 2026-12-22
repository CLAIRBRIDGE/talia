use super::*;
use std::cell::RefCell;

pub(super) struct HiddenNames<'a> {
    names: &'a BTreeMap<String, Symbol>,
    found: RefCell<Option<Diagnostic>>,
    built_in_calls: RefCell<BTreeSet<String>>,
}

const BUILT_IN: [&str; 2] = ["all", "any"];

const NAMESPACES: [&str; 5] = ["set", "map", "int", "list", "option"];

pub(super) fn check_module_scope<'a>(
    module: &ModuleData,
    environment: &mut Environment<'a>,
    entry: &'a BTreeMap<String, Symbol>,
) -> Result<BTreeSet<String>> {
    environment.hidden = Some(HiddenNames {
        names: entry,
        found: RefCell::new(None),
        built_in_calls: RefCell::new(BTreeSet::new()),
    });
    for declaration in &module.parsed.declarations {
        let _ = rewrite_declaration(declaration.clone(), environment);
        if environment
            .hidden
            .as_ref()
            .is_some_and(|hidden| hidden.found.borrow().is_some())
        {
            break;
        }
    }
    let hidden = environment.hidden.take().expect("set above");
    match hidden.found.into_inner() {
        Some(error) => Err(error),
        None => Ok(hidden.built_in_calls.into_inner()),
    }
}

fn entry_names_to_hide<'a>(
    entry: &ModuleData,
    calls: &'a BTreeSet<String>,
) -> impl Iterator<Item = &'a String> {
    calls.iter().filter(|name| {
        !matches!(name.as_str(), "min" | "max")
            || entry.parsed.declarations.iter().any(|declaration| {
                &declaration.name == *name && matches!(declaration.kind, DeclKind::Fn(_))
            })
    })
}

pub(super) fn hide_entry_names(
    entry: &ModuleData,
    symbols: &mut BTreeMap<String, Symbol>,
    names: &mut NameTable,
    calls: &BTreeSet<String>,
) {
    for name in entry_names_to_hide(entry, calls) {
        let Some(symbol) = symbols.get_mut(name) else {
            continue;
        };
        let prefix = if declares_constructor(entry, name) {
            constructor_prefix(&entry.key)
        } else {
            module_prefix(&entry.key)
        };
        let generated = format!("{prefix}__{name}");
        names.remove_name(&symbol.generated);
        names.insert(
            generated.clone(),
            name.clone(),
            qualified_name(&entry.key, name),
        );
        symbol.generated = generated;
    }
}

fn declares_constructor(module: &ModuleData, name: &str) -> bool {
    module
        .parsed
        .declarations
        .iter()
        .any(|declaration| match &declaration.kind {
            DeclKind::Enum(constructors) => constructors.iter().any(|item| item == name),
            DeclKind::Record { constructor, .. } => constructor == name,
            DeclKind::Message(constructors) => constructors.iter().any(|item| item.name == name),
            _ => false,
        })
}

impl Rewriter<'_> {
    fn hidden(&self, name: &str) -> Option<&HiddenNames<'_>> {
        let hidden = self.environment.hidden.as_ref()?;
        (hidden.names.contains_key(name)
            && !self.locals.contains(name)
            && !self.values.contains_key(name)
            && !self.type_variables.contains(name)
            && !self.environment.globals.contains_key(name)
            && !BUILT_IN.contains(&name))
        .then_some(hidden)
    }

    pub(super) fn hidden_built_in_call(&self, name: &str) -> bool {
        let Some(hidden) = self.hidden(name) else {
            return false;
        };
        if !crate::check::bare_builtin_call(name) {
            return false;
        }
        hidden.built_in_calls.borrow_mut().insert(name.to_string());
        true
    }

    pub(super) fn hidden_name(
        &self,
        name: &str,
        span: &Span,
        message: impl FnOnce() -> String,
    ) -> Result<()> {
        let Some(hidden) = self.hidden(name) else {
            return Ok(());
        };
        let error = span.error(message());
        hidden
            .found
            .borrow_mut()
            .get_or_insert_with(|| error.clone());
        Err(error)
    }

    pub(super) fn namespace_call(&self, callee: &Expr) -> bool {
        let ExprKind::Member(base, member) = &callee.kind else {
            return false;
        };
        let ExprKind::Name(namespace) = &base.kind else {
            return false;
        };
        NAMESPACES.contains(&namespace.as_str())
            && !self.locals.contains(namespace)
            && !self.environment.namespaces.contains_key(namespace)
            && !self.environment.instances.contains_key(namespace)
            && crate::check::namespace_builtin(&format!("{namespace}.{member}"))
    }

    pub(super) fn hidden_spanned(&self, name: &SpannedName, kind: &str) -> Result<()> {
        self.hidden_name(&name.name, &name.span, || {
            format!("unknown {kind} {}", name.name)
        })
    }

    pub(super) fn called_name(expression: &Expr) -> Option<&str> {
        match &expression.kind {
            ExprKind::Name(name) => Some(name),
            ExprKind::Call(callee, _) => match &callee.kind {
                ExprKind::Name(name) => Some(name),
                _ => None,
            },
            _ => None,
        }
    }
}
