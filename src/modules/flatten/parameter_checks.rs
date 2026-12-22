use super::*;

const RANGE_SUFFIX: &str = "__talia_param_range";
const TYPE_SUFFIX: &str = "__talia_param_type";
const ASSUME_SUFFIX: &str = "_check";

#[cfg(feature = "native")]
pub(crate) fn type_only_parameter_check(declaration: &Decl) -> bool {
    declaration.synthetic_eval
        && (declaration.name.ends_with(TYPE_SUFFIX)
            || declaration
                .name
                .strip_suffix(ASSUME_SUFFIX)
                .is_some_and(|name| name.ends_with(TYPE_SUFFIX)))
}

impl FlattenContext<'_, '_> {
    pub(super) fn add_parameter_checks(&mut self) -> Result<()> {
        let entry = self.entry;
        let module = self.loader.modules.get_mut(entry).expect("entry module");
        let checks = parameter_checks(&module.parsed.declarations);
        let symbols = self.symbols.get_mut(entry).expect("entry symbols");
        for (declaration, shown) in &checks {
            insert_symbol(
                symbols,
                &declaration.name,
                declaration.name.clone(),
                declaration.public,
                &declaration.span,
            )?;
            self.names.insert(
                declaration.name.clone(),
                shown.clone(),
                qualified_name(entry, shown),
            );
        }
        module
            .parsed
            .declarations
            .extend(checks.into_iter().map(|(declaration, _)| declaration));
        Ok(())
    }
}

fn parameter_checks(declarations: &[Decl]) -> Vec<(Decl, String)> {
    let mut output = Vec::new();
    for declaration in declarations {
        let DeclKind::Param(Some(annotation)) = &declaration.kind else {
            continue;
        };
        if annotation.name == "Type" && annotation.args.is_empty() {
            continue;
        }
        let name = &declaration.name;
        let range = first_range(annotation);
        let place = range.unwrap_or(&annotation.span);
        let at = |label: &str| place.generated(format_args!("param-check:{name}:{label}"));
        let expression = |kind, label: &str| Expr {
            kind,
            span: at(label),
        };
        let suffix = if range.is_some() {
            RANGE_SUFFIX
        } else {
            TYPE_SUFFIX
        };
        let function = format!("{name}{suffix}");
        let parameter = super::super::generated_names::local(name, 1);
        let body = if range.is_some() {
            ExprKind::Binary(
                "==".into(),
                Box::new(expression(ExprKind::Name(parameter.clone()), "left")),
                Box::new(expression(ExprKind::Name(parameter.clone()), "right")),
            )
        } else {
            ExprKind::Bool(true)
        };
        let call = expression(
            ExprKind::Call(
                Box::new(expression(ExprKind::Name(function.clone()), "callee")),
                vec![expression(ExprKind::Name(name.clone()), "value")],
            ),
            "call",
        );
        let header = |name: String, kind, label: &str| Decl {
            name,
            name_span: at(label),
            type_parameters: Vec::new(),
            kind,
            span: at(label),
            public: false,
            expectations: Vec::new(),
            allowances: Vec::new(),
            env: false,
            synthetic_eval: true,
            process: None,
        };
        let checker = DeclKind::Fn(Function {
            parameters: vec![Param {
                name: parameter,
                annotation: Some(annotation.clone()),
                span: declaration.name_span.clone(),
            }],
            result: Some(TypeSyntax {
                name: "Bool".into(),
                args: Vec::new(),
                range: None,
                span: at("result"),
            }),
            requires: None,
            decreases: None,
            body: Block {
                bindings: Vec::new(),
                value: expression(body, "body"),
                span: at("block"),
            },
        });
        let assume = DeclKind::Assume(Block {
            bindings: Vec::new(),
            value: call,
            span: at("assume-block"),
        });
        let check = format!("{function}{ASSUME_SUFFIX}");
        output.push((
            header(function, checker, "function"),
            format!("{name}$param"),
        ));
        output.push((
            header(check, assume, "assume"),
            format!("{name}$param_check"),
        ));
    }
    output
}

fn first_range(syntax: &TypeSyntax) -> Option<&Span> {
    if syntax.range.is_some() {
        return Some(&syntax.span);
    }
    if syntax.name == "fn" {
        return None;
    }
    syntax.args.iter().find_map(first_range)
}
