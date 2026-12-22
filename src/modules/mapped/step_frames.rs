use super::*;

impl MappedContext<'_> {
    pub(super) fn framed_step_invariants(&self) -> BTreeSet<String> {
        let mut framed = framed_step_invariants(
            self.template_declarations,
            self.plan.template_names.as_ref(),
        );
        framed.retain(|name| {
            self.plan
                .symbols
                .get(name)
                .is_none_or(|symbol| !self.names.is_mapped_assert_job(&symbol.generated))
        });
        framed
    }

    pub(super) fn framed_body(&self, body: &Block, span: &Span) -> Block {
        framed_block(&self.state_names, body, span)
    }

    pub(super) fn emit_step_frames(&mut self) -> Result<()> {
        let framed = self.framed_step_invariants();
        for declaration in self.template_declarations {
            let DeclKind::Property(_, body) = &declaration.kind else {
                continue;
            };
            if !framed.contains(&declaration.name) {
                continue;
            }
            let Some(symbol) = self.plan.symbols.get(&declaration.name) else {
                continue;
            };
            let property = symbol.generated.clone();
            let span = declaration
                .span
                .generated(format_args!("mapped-frame:{}", declaration.name));
            let mut body = self.framed_body(body, &span);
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
                            binder_span: span.generated("binder"),
                            pattern: None,
                            domain: Box::new(domain.clone()),
                            value: Box::new(body),
                            temporal: false,
                        },
                        span: span.generated("each"),
                    },
                    span: span.clone(),
                };
            }
            let authored = self
                .plan
                .template_names
                .as_ref()
                .map_or(declaration.name.as_str(), |names| {
                    names.display(&declaration.name)
                });
            let place = if self.index_name.is_some() { "[]" } else { "" };
            let label = format!("{}{place}.{authored}", self.plan.parsed.name);
            self.names
                .indexed_job_labels
                .insert(property.clone(), label);
            let authored = authored.replace('.', "_");
            let name = format!(
                "{}__talia_refinement_frame_{authored}",
                self.plan.parsed.name
            );
            let display = format!("{}_refinement_frame_{authored}", self.plan.parsed.name);
            self.names.insert(name.clone(), display.clone(), display);
            self.names.mapped_step_frames.insert(property, name.clone());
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
        }
        Ok(())
    }
}
