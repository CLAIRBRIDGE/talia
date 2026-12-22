use super::*;

impl MappedContext<'_> {
    pub(super) fn rewrite_declarations(&mut self) -> Result<()> {
        let framed = self.framed_step_invariants();
        let mut template = self.template_declarations.to_vec();
        let plan = self.plan;
        let names = plan.template_names.as_ref();
        let own_framed = framed
            .iter()
            .filter(|name| of_the_instance(names, name))
            .cloned()
            .collect::<BTreeSet<_>>();
        let actions = action_names(&template, names);
        read_own_step_invariants(
            &mut template,
            &|name| of_the_instance(names, name),
            &own_framed,
            &self.state_names,
            &actions,
        )?;
        for mut declaration in template {
            let original_name = declaration.name.clone();
            if framed.contains(&original_name)
                && let DeclKind::Property(_, body) = &mut declaration.kind
            {
                let span = declaration
                    .span
                    .generated(format_args!("mapped-read-frame:{original_name}"));
                *body = self.framed_body(body, &span);
            }
            if self
                .plan
                .symbols
                .get(&original_name)
                .is_some_and(|symbol| self.plan.reference.shared.contains(&symbol.generated))
            {
                continue;
            }
            match &declaration.kind {
                DeclKind::Param(_)
                | DeclKind::State { .. }
                | DeclKind::Init(_)
                | DeclKind::Step(_)
                | DeclKind::Spec { .. }
                | DeclKind::Scenario { .. }
                | DeclKind::Enum(_)
                | DeclKind::Message(_) => continue,
                DeclKind::Record { .. } if !original_name.contains(MAPPED_RANGE_MARKER) => continue,
                _ => {}
            }
            let mut current_index = None;
            let mut guard_declaration = None;
            let nested = nested_refinement_property(self.plan, &declaration);
            match &mut declaration.kind {
                DeclKind::Action(parameters, statements)
                | DeclKind::Branch(parameters, statements) => {
                    *self.update_templates.owner.borrow_mut() = original_name.clone();
                    let relation = relation_for_statements(
                        statements.as_slice(),
                        &self.state_names,
                        &self.update_templates,
                        &declaration.span,
                    )?;
                    let guard = guard_for_statements(
                        statements.as_slice(),
                        &declaration.span,
                        self.index_name.as_deref(),
                    )?;
                    if let Some(index) = &self.index_name {
                        parameters.insert(
                            0,
                            Param {
                                name: index.clone(),
                                annotation: None,
                                span: self.plan.parsed.span.clone(),
                            },
                        );
                        current_index = Some(index.clone());
                    }
                    guard_declaration = Some(Decl {
                        name: guard_key(&original_name),
                        name_span: declaration.name_span.clone(),
                        type_parameters: vec![],
                        kind: DeclKind::Fn(Function {
                            parameters: parameters.clone(),
                            result: Some(TypeSyntax {
                                name: "Bool".into(),
                                args: vec![],
                                range: None,
                                span: declaration.span.clone(),
                            }),
                            requires: None,
                            decreases: None,
                            body: guard,
                        }),
                        span: declaration.span.clone(),
                        public: false,
                        expectations: vec![],
                        allowances: vec![],
                        env: false,
                        synthetic_eval: false,
                        process: None,
                    });
                    declaration.kind = DeclKind::Fn(Function {
                        parameters: parameters.clone(),
                        result: Some(TypeSyntax {
                            name: "Bool".into(),
                            args: vec![],
                            range: None,
                            span: declaration.span.clone(),
                        }),
                        requires: None,
                        decreases: None,
                        body: relation,
                    });
                }
                DeclKind::Fn(function) => {
                    if let Some(index) = &self.index_name {
                        function.parameters.insert(
                            0,
                            Param {
                                name: index.clone(),
                                annotation: None,
                                span: self.plan.parsed.span.clone(),
                            },
                        );
                        current_index = Some(index.clone());
                    }
                }
                DeclKind::Derived(_) | DeclKind::Assume(_) => {
                    current_index = self.index_name.clone()
                }
                DeclKind::Property(..) if nested => current_index = self.index_name.clone(),
                DeclKind::Property(_, body) if self.index_name.is_some() => {
                    let index = self.index_name.as_ref().unwrap().clone();
                    declaration.kind = DeclKind::Fn(Function {
                        parameters: vec![Param {
                            name: index.clone(),
                            annotation: None,
                            span: self.plan.parsed.span.clone(),
                        }],
                        result: Some(TypeSyntax {
                            name: "Bool".into(),
                            args: Vec::new(),
                            range: None,
                            span: declaration.span.clone(),
                        }),
                        requires: None,
                        decreases: None,
                        body: body.clone(),
                    });
                    current_index = Some(index);
                }
                DeclKind::Update(..) => continue,
                _ => {}
            }
            let mut rewritten = rewrite_declaration_configured(
                declaration,
                &self.environment,
                &self.substitutions,
                &self.types,
                current_index.clone(),
                &self.lift,
            )?;
            if let (Some(index), Some(domain)) = (&self.index_name, &self.index_domain) {
                lift_declaration(&mut rewritten, index, domain, nested);
            }
            debug_assert_eq!(rewritten.name, self.plan.symbols[&original_name].generated);
            self.declarations.push(rewritten);
            if let Some(guard) = guard_declaration {
                self.declarations.push(rewrite_declaration_configured(
                    guard,
                    &self.environment,
                    &self.substitutions,
                    &self.types,
                    current_index,
                    &self.lift,
                )?);
            }
        }
        Ok(())
    }
}
