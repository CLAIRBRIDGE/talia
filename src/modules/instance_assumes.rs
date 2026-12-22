use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct InstanceSite {
    pub name: String,
    pub index: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct InstanceAssumption {
    pub sites: Vec<InstanceSite>,
    pub name: String,
    pub span: Span,
}

impl NameTable {
    pub(super) fn record_instance_arguments<'v>(
        &mut self,
        values: impl IntoIterator<Item = &'v Expr>,
        index: Option<&str>,
    ) {
        for value in values {
            let read = match index {
                Some(index) => Expr {
                    kind: ExprKind::Lambda(
                        vec![Param {
                            name: index.to_string(),
                            annotation: None,
                            span: value.span.clone(),
                        }],
                        None,
                        Box::new(Block {
                            bindings: Vec::new(),
                            value: value.clone(),
                            span: value.span.clone(),
                        }),
                    ),
                    span: value.span.clone(),
                },
                None => value.clone(),
            };
            let probe = Decl {
                name: String::new(),
                name_span: value.span.clone(),
                type_parameters: vec![],
                kind: DeclKind::Derived(read),
                span: value.span.clone(),
                public: false,
                expectations: vec![],
                allowances: vec![],
                env: false,
                synthetic_eval: false,
                process: None,
            };
            self.instance_arguments
                .push((value.span.clone(), crate::check::references(&probe)));
        }
    }

    pub(crate) fn instance_assumption_note(&self, name: &str, values: &[String]) -> Option<String> {
        let found = self.instance_assumptions.get(name)?;
        let mut values = values.iter();
        let mut parts = Vec::new();
        for site in &found.sites {
            let index = match &site.index {
                Some(binder) => format!(
                    "[{}]",
                    values.next().map_or(binder.as_str(), String::as_str)
                ),
                None => String::new(),
            };
            parts.push(format!(
                "inst {}{index} at {}",
                site.name,
                place(&site.span)
            ));
        }
        parts.push(format!("assume {} at {}", found.name, place(&found.span)));
        Some(format!("; {}", parts.join(", then ")))
    }

    pub(crate) fn instance_assumption_indices(&self, name: &str) -> usize {
        self.instance_assumptions.get(name).map_or(0, |found| {
            found
                .sites
                .iter()
                .filter(|site| site.index.is_some())
                .count()
        })
    }
}

fn place(span: &Span) -> String {
    let file = match span.file.split_once('[') {
        Some((file, _)) if span.file.ends_with(']') => file,
        _ => span.file.as_str(),
    };
    format!("{file}:{}:{}", span.line, span.column)
}

pub(super) fn record_instance_assumptions(
    names: &mut NameTable,
    plan: &InstancePlan,
    target: &ModuleData,
) {
    let declarations = plan
        .template_declarations
        .as_deref()
        .unwrap_or(&target.parsed.declarations);
    for declaration in declarations {
        if !matches!(declaration.kind, DeclKind::Assume(_)) {
            continue;
        }
        let Some(symbol) = plan.symbols.get(&declaration.name) else {
            continue;
        };
        let mut sites = vec![InstanceSite {
            name: plan.parsed.name.clone(),
            index: plan.parsed.index.as_ref().map(|(index, _)| index.clone()),
            span: plan.parsed.span.clone(),
        }];
        let inner = plan
            .template_names
            .as_ref()
            .and_then(|template| template.instance_assumptions.get(&declaration.name));
        let (name, span) = match inner {
            Some(inner) => {
                sites.extend(inner.sites.iter().cloned());
                (inner.name.clone(), inner.span.clone())
            }
            None => (
                plan.template_names
                    .as_ref()
                    .map_or(declaration.name.as_str(), |template| {
                        template.display(&declaration.name)
                    })
                    .to_string(),
                declaration.span.clone(),
            ),
        };
        names.instance_assumptions.insert(
            symbol.generated.clone(),
            InstanceAssumption { sites, name, span },
        );
    }
}

pub(super) fn quantify_assumption(declaration: &mut Decl, index: &str, domain: &Expr) {
    let DeclKind::Assume(body) = &mut declaration.kind else {
        return;
    };
    let span = body.value.span.clone();
    let authored = std::mem::replace(
        body,
        Block {
            bindings: Vec::new(),
            value: Expr {
                kind: ExprKind::Bool(true),
                span: span.clone(),
            },
            span: span.clone(),
        },
    );
    *body = Block {
        bindings: Vec::new(),
        value: Expr {
            kind: ExprKind::Quant {
                universal: true,
                binder: index.to_string(),
                binder_span: span.generated("indexed-assume-binder"),
                pattern: None,
                domain: Box::new(domain.clone()),
                value: Box::new(authored),
                temporal: false,
            },
            span: span.generated("indexed-assume"),
        },
        span: span.generated("indexed-assume-block"),
    };
}
