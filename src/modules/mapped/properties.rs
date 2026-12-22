use super::*;

struct MappedRange {
    state: String,
    constructor: String,
    domain: Option<Expr>,
    span: Span,
}

impl MappedRange {
    fn span(&self, label: &str) -> Span {
        self.span
            .generated(format_args!("range:{}:{label}", self.state))
    }

    fn built(&self, value: Expr) -> Expr {
        let span = self.span("built");
        let call = Expr {
            kind: ExprKind::Call(
                Box::new(Expr {
                    kind: ExprKind::Name(self.constructor.clone()),
                    span: self.span("constructor"),
                }),
                vec![value],
            ),
            span: self.span("call"),
        };
        binary_expr("==", call.clone(), call, &span)
    }

    fn check(&self, after: bool) -> Expr {
        let after = after && self.domain.is_none();
        let mut value = Expr {
            kind: ExprKind::Name(self.state.clone()),
            span: self.span("state"),
        };
        if after {
            value = Expr {
                kind: ExprKind::After(Box::new(value)),
                span: self.span("after"),
            };
        }
        let Some(domain) = &self.domain else {
            return self.built(value);
        };
        let binder = format!("talia_range_key_{}", self.state.replace('.', "_"));
        let span = self.span("each");
        let item = Expr {
            kind: ExprKind::Index(
                Box::new(value),
                Box::new(Expr {
                    kind: ExprKind::Name(binder.clone()),
                    span: self.span("key"),
                }),
            ),
            span: self.span("item"),
        };
        Expr {
            kind: ExprKind::Quant {
                universal: true,
                binder,
                binder_span: span.clone(),
                pattern: None,
                domain: Box::new(domain.clone()),
                value: Box::new(Block {
                    bindings: vec![],
                    value: self.built(item),
                    span: span.clone(),
                }),
                temporal: false,
            },
            span,
        }
    }
}

fn holds_range(annotation: &TypeSyntax) -> bool {
    annotation.range.is_some() || annotation.args.iter().any(holds_range)
}

fn with_range_checks(body: Block, ranges: &[MappedRange], after: bool) -> Block {
    let span = body.span.clone();
    let checks = ranges
        .iter()
        .map(|range| range.check(after))
        .chain([body.value])
        .collect();
    Block {
        bindings: body.bindings,
        value: combine_relations("&&", checks, &span),
        span,
    }
}

impl MappedContext<'_> {
    fn emit_mapped_ranges(&mut self, target: &ModuleData) -> Result<Vec<MappedRange>> {
        let mut ranges = Vec::new();
        for declaration in self.template_declarations {
            let DeclKind::State {
                domain,
                annotation: Some(annotation),
            } = &declaration.kind
            else {
                continue;
            };
            if !holds_range(annotation) {
                continue;
            }
            let state = declaration.name.clone();
            let mut annotation = annotation.clone();
            let mut domain = domain.clone();
            if let Some(key) = domain_element_type(domain.as_ref(), target) {
                let span = annotation.span.clone();
                annotation = TypeSyntax {
                    name: "Map".into(),
                    args: vec![key, annotation],
                    range: None,
                    span,
                };
                domain = None;
            }
            let mut rewrite = Rewriter {
                environment: &self.environment,
                locals: self.index_name.iter().cloned().collect(),
                type_variables: BTreeSet::new(),
                values: &self.substitutions,
                types: &self.types,
                current_index: self.index_name.clone(),
                lift: &self.lift,
                write_target: false,
                initial_write: false,
                fairness_target: false,
                value_names: None,
            };
            rewrite.type_syntax(&mut annotation)?;
            if let Some(index) = &self.index_name
                && mentions_name(&annotation, index)
            {
                return Err(annotation.span.error(format!(
                    "the range of {state} depends on the index of indexed instance {}, which refinement does not support yet; use a range that does not read a parameter of this instance",
                    self.plan.parsed.name
                )));
            }
            let authored = self
                .plan
                .template_names
                .as_ref()
                .map_or(state.as_str(), |names| names.display(&state))
                .replace('.', "_");
            let name = format!("{}{MAPPED_RANGE_MARKER}{state}", self.plan.parsed.name);
            let constructor = format!("Talia__{name}");
            let display = format!("{}_refinement_range_{authored}", self.plan.parsed.name)
                .split('_')
                .map(|word| {
                    let mut letters = word.chars();
                    letters.next().map_or_else(String::new, |first| {
                        first.to_ascii_uppercase().to_string() + letters.as_str()
                    })
                })
                .collect::<String>();
            for generated in [&name, &constructor] {
                self.names
                    .insert(generated.clone(), display.clone(), display.clone());
                self.environment.globals.insert(
                    generated.clone(),
                    Symbol {
                        generated: generated.clone(),
                        public: false,
                        span: declaration.span.clone(),
                    },
                );
            }
            let span = self.mappings[&state].span.clone();
            self.declarations.push(Decl {
                name,
                name_span: self.plan.parsed.name_span.clone(),
                type_parameters: vec![],
                kind: DeclKind::Record {
                    constructor: constructor.clone(),
                    fields: vec![Param {
                        name: authored,
                        span: annotation.span.clone(),
                        annotation: Some(annotation),
                    }],
                },
                span: self.plan.parsed.span.clone(),
                public: false,
                expectations: vec![],
                allowances: vec![],
                env: false,
                synthetic_eval: false,
                process: None,
            });
            ranges.push(MappedRange {
                state,
                constructor,
                domain,
                span,
            });
        }
        Ok(ranges)
    }

    pub(super) fn emit_properties(&mut self, target: &ModuleData) -> Result<()> {
        let ranges = self.emit_mapped_ranges(target)?;
        let mut make_property = |suffix: &str, mut body: Block| -> Result<()> {
            let mut rewrite = Rewriter {
                environment: &self.environment,
                locals: self.index_name.iter().cloned().collect(),
                type_variables: BTreeSet::new(),
                values: &self.substitutions,
                types: &self.types,
                current_index: self.index_name.clone(),
                lift: &self.lift,
                write_target: false,
                initial_write: false,
                fairness_target: false,
                value_names: None,
            };
            rewrite.block(&mut body)?;
            if let (Some(index), Some(domain)) = (&self.index_name, &self.index_domain) {
                body = Block {
                    bindings: vec![],
                    value: Expr {
                        kind: ExprKind::Quant {
                            universal: true,
                            binder: index.clone(),
                            binder_span: self.plan.parsed.span.clone(),
                            pattern: None,
                            domain: Box::new(domain.clone()),
                            value: Box::new(body),
                            temporal: false,
                        },
                        span: self
                            .plan
                            .parsed
                            .span
                            .generated(format_args!("indexed:{suffix}")),
                    },
                    span: self.plan.parsed.span.clone(),
                };
            }
            let name = format!("{}__talia_refinement_{suffix}", self.plan.parsed.name);
            self.names.insert(
                name.clone(),
                format!("{}_refinement_{suffix}", self.plan.parsed.name),
                format!("{}_refinement_{suffix}", self.plan.parsed.name),
            );
            self.declarations.push(Decl {
                name,
                name_span: self.plan.parsed.name_span.clone(),
                type_parameters: vec![],
                kind: DeclKind::Property("invariant".into(), body),
                span: self.plan.parsed.span.clone(),
                public: false,
                expectations: vec![],
                allowances: vec![],
                env: false,
                synthetic_eval: false,
                process: None,
            });
            Ok(())
        };
        let init = self
            .template_declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Init(statements) => Some(relation_for_init(
                    statements,
                    &self.state_names,
                    &self.state_domains,
                    &declaration.span,
                )),
                _ => None,
            })
            .transpose()?
            .ok_or_else(|| {
                self.plan
                    .parsed
                    .span
                    .error(format!("{} has no init", self.plan.parsed.module))
            })?;
        make_property("init", with_range_checks(init, &ranges, false))?;
        *self.update_templates.owner.borrow_mut() = "step".into();
        let step = self
            .template_declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Step(statements) => Some(relation_for_statements(
                    statements,
                    &self.state_names,
                    &self.update_templates,
                    &declaration.span,
                )),
                _ => None,
            })
            .transpose()?
            .ok_or_else(|| {
                self.plan
                    .parsed
                    .span
                    .error(format!("{} has no step", self.plan.parsed.module))
            })?;
        let stutter = combine_relations(
            "&&",
            self.state_names
                .iter()
                .map(|state| {
                    let after = frame_span(&self.plan.parsed.span, state, 0);
                    binary_expr(
                        "==",
                        Expr {
                            kind: ExprKind::After(Box::new(Expr {
                                kind: ExprKind::Name(state.clone()),
                                span: after.clone(),
                            })),
                            span: after,
                        },
                        Expr {
                            kind: ExprKind::Name(state.clone()),
                            span: self.plan.parsed.span.clone(),
                        },
                        &self.plan.parsed.span,
                    )
                })
                .collect(),
            &self.plan.parsed.span,
        );
        let step_span = step.span.clone();
        make_property(
            "step",
            with_range_checks(
                Block {
                    bindings: step.bindings,
                    value: binary_expr("||", step.value, stutter, &step_span),
                    span: step_span,
                },
                &ranges,
                true,
            ),
        )?;
        Ok(())
    }
}

fn mentions_name(annotation: &TypeSyntax, name: &str) -> bool {
    let mut found = false;
    let mut look = |value: &Expr| {
        crate::check::visit_syntax_expression(value, &mut |expression| {
            found |= matches!(&expression.kind, ExprKind::Name(other) if other == name);
        });
    };
    if let Some(bounds) = &annotation.range {
        look(&bounds.0);
        look(&bounds.1);
    }
    found
        || annotation
            .args
            .iter()
            .any(|argument| mentions_name(argument, name))
}
