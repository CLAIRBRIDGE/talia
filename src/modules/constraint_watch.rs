use super::*;

pub(crate) const WATCH_MARK: &str = "__talia_watch_";
const STATE_SUFFIX: &str = "__talia_watch_constraint";
const ACTION_SUFFIX: &str = "__talia_watch_action";
const EACH_SUFFIX: &str = "__talia_watch_each";

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ConstraintWatch {
    pub label: String,
    pub module: String,
    pub spec: String,
    pub text: String,
    pub action: bool,
}

impl ConstraintWatch {
    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn path(&self) -> String {
        self.label.replace("[]", "")
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn label_with(&self, indexes: &[String]) -> String {
        let mut parts = self.label.split("[]");
        let mut text = parts.next().unwrap_or_default().to_string();
        let mut values = indexes.iter();
        for part in parts {
            match values.next() {
                Some(value) => text.push_str(&format!("[{value}]{part}")),
                None => text.push_str(&format!("[]{part}")),
            }
        }
        text
    }
}

pub(super) fn watch_declarations(
    declarations: &[Decl],
    states: &BTreeSet<String>,
    names: &NameTable,
    module: &str,
    written: &dyn Fn(&Span) -> Option<String>,
) -> Vec<(Decl, String, ConstraintWatch)> {
    let mut output = Vec::new();
    for declaration in declarations {
        let DeclKind::Spec {
            constraints,
            action_constraints,
            ..
        } = &declaration.kind
        else {
            continue;
        };
        let spec = names.display(&declaration.name).to_string();
        let watch = |text: Vec<String>, action| ConstraintWatch {
            label: String::new(),
            module: module.to_string(),
            spec: spec.clone(),
            text: text.join(" && "),
            action,
        };
        if !constraints.is_empty() {
            let span = declaration.span.generated("constraint-watch");
            let clauses = constraints
                .iter()
                .map(|clause| {
                    dotted_name(
                        &clause.target.name,
                        &clause.target.span.generated("constraint-watch"),
                    )
                })
                .collect();
            let value = Expr {
                kind: ExprKind::Unary(
                    "!".into(),
                    Box::new(combine_relations("&&", clauses, &span)),
                ),
                span: span.generated("broken"),
            };
            let text = constraints
                .iter()
                .map(|clause| written(&clause.target.span).unwrap_or(clause.target.name.clone()))
                .collect();
            output.push((
                hidden(format!("{}{STATE_SUFFIX}", declaration.name), value, &span),
                format!("{spec}$constraint"),
                watch(text, false),
            ));
        }
        if !action_constraints.is_empty() {
            let span = declaration.span.generated("action-constraint-watch");
            let clauses = action_constraints
                .iter()
                .map(|clause| clause.value.clone())
                .collect();
            let body = Block {
                bindings: Vec::new(),
                value: combine_relations("&&", clauses, &span),
                span: span.clone(),
            };
            let value = block_as_expression(framed_block(states, &body, &span));
            let text = action_constraints
                .iter()
                .map(|clause| written(&clause.value.span).unwrap_or(format!("of spec {spec}")))
                .collect();
            output.push((
                hidden(format!("{}{ACTION_SUFFIX}", declaration.name), value, &span),
                format!("{spec}$action_constraint"),
                watch(text, true),
            ));
        }
    }
    output
}

fn dotted_name(name: &str, span: &Span) -> Expr {
    let mut parts = name.split('.');
    let first = Expr {
        kind: ExprKind::Name(parts.next().unwrap_or_default().to_string()),
        span: span.clone(),
    };
    parts
        .enumerate()
        .fold(first, |object, (level, member)| Expr {
            kind: ExprKind::Member(Box::new(object), member.to_string()),
            span: span.generated(format_args!("member:{level}")),
        })
}

fn hidden(name: String, value: Expr, span: &Span) -> Decl {
    Decl {
        name,
        name_span: span.clone(),
        type_parameters: Vec::new(),
        kind: DeclKind::Property(
            "invariant".into(),
            Block {
                bindings: Vec::new(),
                value,
                span: span.generated("block"),
            },
        ),
        span: span.clone(),
        public: false,
        expectations: Vec::new(),
        allowances: Vec::new(),
        env: false,
        synthetic_eval: true,
        process: None,
    }
}

pub(super) fn indexed_watch(
    plan: &InstancePlan,
    declaration: &Decl,
    index: &str,
    domain: &Expr,
    names: &mut NameTable,
) -> Option<Decl> {
    let function = plan.symbols.get(&declaration.name)?.generated.clone();
    let watch = names.constraint_watches.get(&function)?.clone();
    let span = declaration
        .span
        .generated(format_args!("indexed-watch:{}", declaration.name));
    let call = Expr {
        kind: ExprKind::Call(
            Box::new(Expr {
                kind: ExprKind::Name(function.clone()),
                span: span.generated("callee"),
            }),
            vec![Expr {
                kind: ExprKind::Name(index.to_string()),
                span: span.generated("argument"),
            }],
        ),
        span: span.generated("call"),
    };
    let value = Expr {
        kind: ExprKind::Quant {
            universal: watch.action,
            binder: index.to_string(),
            binder_span: span.generated("binder"),
            pattern: None,
            domain: Box::new(domain.clone()),
            value: Box::new(Block {
                bindings: vec![],
                value: call,
                span: span.generated("value"),
            }),
            temporal: false,
        },
        span: span.generated("each"),
    };
    let name = format!("{function}{EACH_SUFFIX}");
    let shown = format!("{}$each", names.display(&function));
    names.insert(name.clone(), shown.clone(), shown);
    names.constraint_watches.insert(name.clone(), watch);
    let mut output = hidden(name, value, &span);
    output.name_span = declaration.name_span.clone();
    Some(output)
}

impl NameTable {
    pub(super) fn carry_constraint_watches(
        &mut self,
        inner: &NameTable,
        instance: &str,
        indexed: bool,
        remap: &impl Fn(&str) -> String,
    ) {
        let index = if indexed { "[]" } else { "" };
        for (property, watch) in &inner.constraint_watches {
            let mut watch = watch.clone();
            watch.label = if watch.label.is_empty() {
                format!("{instance}{index}")
            } else {
                format!("{instance}{index}.{}", watch.label)
            };
            self.constraint_watches.insert(remap(property), watch);
        }
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn constraint_watch(&self, name: &str) -> Option<&ConstraintWatch> {
        self.constraint_watches.get(name)
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn has_constraint_watches(&self) -> bool {
        !self.constraint_watches.is_empty()
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn instance_span(&self, name: &str) -> Option<&Span> {
        self.instances.get(name)
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn is_mapped_instance(&self, path: &str) -> bool {
        self.mapped_instances.contains_key(path)
    }
}
