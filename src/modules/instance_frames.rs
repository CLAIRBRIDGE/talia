use super::*;

pub(super) fn frame_unchanged(states: &BTreeSet<String>, span: &Span) -> Expr {
    combine_relations(
        "&&",
        states
            .iter()
            .map(|state| {
                let after = frame_span(span, state, 0);
                binary_expr(
                    "==",
                    Expr {
                        kind: ExprKind::After(Box::new(Expr {
                            kind: ExprKind::Name(state.clone()),
                            span: after.clone(),
                        })),
                        span: after.generated("after"),
                    },
                    Expr {
                        kind: ExprKind::Name(state.clone()),
                        span: frame_span(span, state, 1),
                    },
                    &frame_span(span, state, 2),
                )
            })
            .collect(),
        span,
    )
}

pub(super) fn framed_block(states: &BTreeSet<String>, body: &Block, span: &Span) -> Block {
    Block {
        bindings: vec![],
        value: binary_expr(
            "||",
            frame_unchanged(states, span),
            block_as_expression(body.clone()),
            span,
        ),
        span: body.span.clone(),
    }
}

pub(super) fn framed_step_invariants(
    declarations: &[Decl],
    names: Option<&NameTable>,
) -> BTreeSet<String> {
    let default_names = NameTable::default();
    let steps = crate::check::step_names(declarations, names.unwrap_or(&default_names));
    declarations
        .iter()
        .filter(|declaration| {
            matches!(&declaration.kind, DeclKind::Property(kind, _) if kind == "invariant")
                && steps.contains(&declaration.name)
                && !declaration.name.contains("__talia_")
                && !names.is_some_and(|names| names.mapped_step_frame(&declaration.name).is_some())
        })
        .map(|declaration| declaration.name.clone())
        .collect()
}

pub(super) fn action_names(declarations: &[Decl], names: Option<&NameTable>) -> BTreeSet<String> {
    declarations
        .iter()
        .filter(|declaration| match &declaration.kind {
            DeclKind::Action(..) | DeclKind::Branch(..) => true,
            DeclKind::Fn(_) => names.is_some_and(|names| {
                names.is_action_predicate(&declaration.name)
                    && names.action_path(&declaration.name).is_some()
            }),
            _ => false,
        })
        .map(|declaration| declaration.name.clone())
        .collect()
}

pub(super) fn temporal_names_action(module: &ModuleData, actions: &BTreeSet<&str>) -> bool {
    module.parsed.declarations.iter().any(|declaration| {
        let DeclKind::Property(kind, body) = &declaration.kind else {
            return false;
        };
        if kind != "temporal" {
            return false;
        }
        let mut found = false;
        let values = body.bindings.iter().map(|(_, value)| value);
        for value in values.chain([&body.value]) {
            crate::check::visit_syntax_expr(value, &mut |value| {
                found |= match &value.kind {
                    ExprKind::Name(name) | ExprKind::Member(_, name) => {
                        actions.contains(name.as_str())
                    }
                    _ => false,
                };
            });
        }
        found
    })
}

pub(super) fn frame_key(span: &Span) -> bool {
    let Some(node) = span.node.as_deref() else {
        return false;
    };
    node.strip_suffix("/||")
        .and_then(|node| node.rsplit('/').next())
        .is_some_and(|label| {
            label.starts_with("instance-frame:") || label.starts_with("mapped-read-frame:")
        })
}

fn template_states(declarations: &[Decl]) -> BTreeSet<String> {
    declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
        .map(|declaration| declaration.name.clone())
        .collect()
}

pub(super) fn of_the_instance(names: Option<&NameTable>, name: &str) -> bool {
    !name.contains("__talia_") && !names.is_some_and(|names| names.short(name).contains('.'))
}

pub(super) fn frame_step_invariants(
    declarations: &mut [Decl],
    names: Option<&NameTable>,
) -> Result<()> {
    let framed = framed_step_invariants(declarations, names)
        .into_iter()
        .filter(|name| of_the_instance(names, name))
        .collect::<BTreeSet<_>>();
    let states = template_states(declarations);
    let own = |name: &str| of_the_instance(names, name);
    let actions = action_names(declarations, names);
    read_own_step_invariants(declarations, &own, &framed, &states, &actions)?;
    if framed.is_empty() {
        return Ok(());
    }
    for declaration in declarations.iter_mut() {
        if !framed.contains(&declaration.name) {
            continue;
        }
        let span = declaration
            .span
            .generated(format_args!("instance-frame:{}", declaration.name));
        if let DeclKind::Property(_, body) = &mut declaration.kind {
            *body = framed_block(&states, body, &span);
        }
    }
    Ok(())
}

pub(super) fn needs_full_template(module: &ModuleData) -> bool {
    let declarations = &module.parsed.declarations;
    let invariant = |declaration: &Decl| matches!(&declaration.kind, DeclKind::Property(kind, _) if kind == "invariant");
    declarations
        .iter()
        .any(|declaration| matches!(declaration.kind, DeclKind::Param(_)))
        || !framed_step_invariants(declarations, None).is_empty()
        || declarations.iter().any(|declaration| {
            matches!(&declaration.kind, DeclKind::Property(kind, body)
                if kind == "temporal" && crate::check::block_reads_after(body))
        })
        || (!module.parsed.instances.is_empty() && declarations.iter().any(invariant))
}

pub(super) fn indexed_jobs(
    plan: &InstancePlan,
    template_declarations: &[Decl],
    index: &str,
    domain: &Expr,
    names: &mut NameTable,
) -> Vec<Decl> {
    let mut mapped_frames = if plan.parsed.mapped {
        framed_step_invariants(template_declarations, plan.template_names.as_ref())
    } else {
        BTreeSet::new()
    };
    mapped_frames.retain(|name| {
        plan.symbols
            .get(name)
            .is_none_or(|symbol| !names.is_mapped_assert_job(&symbol.generated))
    });
    let mut output = Vec::new();
    for declaration in template_declarations {
        let DeclKind::Property(kind, _) = &declaration.kind else {
            continue;
        };
        if mapped_frames.contains(&declaration.name) {
            continue;
        }
        let framed = plan
            .template_names
            .as_ref()
            .is_some_and(|names| names.mapped_step_frame(&declaration.name).is_some());
        if declaration.name.contains(WATCH_MARK) {
            output.extend(indexed_watch(plan, declaration, index, domain, names));
            continue;
        }
        if framed
            || (declaration.name.contains("__talia_")
                && !declaration
                    .name
                    .ends_with(super::assert_jobs::MAPPED_ASSERT_SUFFIX))
        {
            continue;
        }
        let Some(symbol) = plan.symbols.get(&declaration.name) else {
            continue;
        };
        let function = symbol.generated.clone();
        let span = declaration
            .span
            .generated(format_args!("indexed-job:{}", declaration.name));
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
        let body = Block {
            bindings: vec![],
            value: Expr {
                kind: ExprKind::Quant {
                    universal: true,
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
            },
            span: span.clone(),
        };
        let name = format!("{function}{INDEXED_JOB_SUFFIX}");
        let display = names.display(&function).to_string();
        names.insert_generated_alias(name.clone(), display);
        let authored = plan
            .template_names
            .as_ref()
            .map_or(declaration.name.as_str(), |template| {
                template.display(&declaration.name)
            });
        let label = format!("{}[].{authored}", plan.parsed.name);
        names.indexed_job_labels.insert(function.clone(), label);
        names.indexed_jobs.insert(function, name.clone());
        output.push(Decl {
            name,
            name_span: declaration.name_span.clone(),
            type_parameters: vec![],
            kind: DeclKind::Property(kind.clone(), body),
            span: declaration.span.clone(),
            public: false,
            expectations: vec![],
            allowances: vec![],
            env: false,
            synthetic_eval: false,
            process: None,
        });
    }
    output
}

impl NameTable {
    pub(crate) fn is_indexed_job_operator(&self, name: &str) -> bool {
        self.indexed_jobs.values().any(|operator| operator == name)
    }

    pub(crate) fn indexed_job(&self, name: &str) -> Option<&str> {
        self.indexed_jobs.get(name).map(String::as_str)
    }

    pub(crate) fn indexed_job_label(&self, property: &str, indexes: &[String]) -> String {
        let Some(label) = self.indexed_job_labels.get(property) else {
            return self.display(property).to_string();
        };
        let mut parts = label.split("[]");
        let mut text = parts.next().unwrap_or_default().to_string();
        for (part, index) in parts.zip(indexes) {
            text.push_str(&format!("[{index}]{part}"));
        }
        text
    }

    pub(crate) fn indexed_job_levels(&self, property: &str) -> usize {
        self.indexed_job_labels
            .get(property)
            .map_or(0, |label| label.matches("[]").count())
    }

    pub(super) fn carry_indexed_jobs(
        &mut self,
        inner: &NameTable,
        instance: &str,
        indexed: bool,
        remap: impl Fn(&str) -> String,
    ) {
        for (property, job) in &inner.indexed_jobs {
            self.indexed_jobs.insert(remap(property), remap(job));
        }
        self.carry_constraint_watches(inner, instance, indexed, &remap);
        let index = if indexed { "[]" } else { "" };
        for (property, label) in &inner.indexed_job_labels {
            let label = format!("{instance}{index}.{label}");
            self.indexed_job_labels.insert(remap(property), label);
        }
        for warning in &inner.cost_warnings {
            let mut warning = warning.clone();
            warning.message = format!("{instance}.{}", warning.message);
            if warning.kind == crate::check::CheckWarningKind::NotCheckedYet
                && !self.cost_warnings.contains(&warning)
            {
                self.cost_warnings.push(warning);
            }
        }
    }

    pub(crate) fn job_property<'a>(&'a self, name: &'a str) -> &'a str {
        if !name.contains("__talia_") {
            return name;
        }
        [&self.indexed_jobs, &self.mapped_step_frames]
            .into_iter()
            .flat_map(|jobs| jobs.iter())
            .find(|(_, hidden)| hidden.as_str() == name)
            .map_or(name, |(property, _)| property.as_str())
    }

    pub(crate) fn is_hidden_property(&self, name: &str) -> bool {
        name.contains("__talia_refinement_")
            || name.ends_with(INDEXED_JOB_SUFFIX)
            || name.contains(INDEXED_REACH_MARK)
            || name.contains(WATCH_MARK)
    }
}
