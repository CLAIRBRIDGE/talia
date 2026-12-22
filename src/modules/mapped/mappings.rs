use super::*;

impl MappedContext<'_> {
    pub(super) fn emit_parameters(&mut self, parameter_values: BTreeMap<String, Expr>) {
        for (parameter, value) in parameter_values {
            let name = &parameter;
            let mut value = value;
            if let (Some(index), Some(domain)) = (&self.owner_index, &self.index_domain) {
                value = Expr {
                    kind: ExprKind::Map {
                        binders: vec![Binder {
                            name: index.clone(),
                            span: self.plan.parsed.span.clone(),
                            pattern: None,
                            domain: domain.clone(),
                        }],
                        value: Box::new(Block {
                            bindings: vec![],
                            value,
                            span: self.plan.parsed.span.clone(),
                        }),
                    },
                    span: self
                        .plan
                        .parsed
                        .span
                        .generated(format_args!("indexed-parameter:{name}")),
                };
            }
            let name = format!(
                "{}__talia_refinement_param_{parameter}",
                self.plan.parsed.name
            );
            self.names.insert(
                name.clone(),
                format!("{}_refinement_param_{parameter}", self.plan.parsed.name),
                format!("{}_refinement_param_{parameter}", self.plan.parsed.name),
            );
            self.declarations.push(Decl {
                name,
                name_span: self.plan.parsed.name_span.clone(),
                type_parameters: vec![],
                kind: DeclKind::Derived(value),
                span: self.plan.parsed.span.clone(),
                public: false,
                expectations: vec![],
                allowances: vec![],
                env: false,
                synthetic_eval: false,
                process: None,
            });
        }
    }

    pub(super) fn emit_mappings(&mut self) {
        for state in &self.state_names {
            let mut value = self.mappings[state].clone();
            if let (Some(index), Some(domain)) = (&self.owner_index, &self.index_domain) {
                value = Expr {
                    kind: ExprKind::Map {
                        binders: vec![Binder {
                            name: index.clone(),
                            span: self.plan.parsed.span.clone(),
                            pattern: None,
                            domain: domain.clone(),
                        }],
                        value: Box::new(Block {
                            bindings: vec![],
                            value,
                            span: self.plan.parsed.span.clone(),
                        }),
                    },
                    span: self
                        .plan
                        .parsed
                        .span
                        .generated(format_args!("indexed-state:{state}")),
                };
            }
            let generated = self.plan.symbols[state].generated.clone();
            self.declarations.push(Decl {
                name: generated.clone(),
                name_span: self.plan.parsed.name_span.clone(),
                type_parameters: vec![],
                kind: DeclKind::Derived(value),
                span: self.plan.parsed.span.clone(),
                public: true,
                expectations: vec![],
                allowances: vec![],
                env: false,
                synthetic_eval: false,
                process: None,
            });
        }
        if let Some(domain) = &self.index_domain {
            let name = format!("{}__talia_refinement_index", self.plan.parsed.name);
            self.names.insert(
                name.clone(),
                format!("{}_refinement_index", self.plan.parsed.name),
                format!("{}_refinement_index", self.plan.parsed.name),
            );
            self.declarations.push(Decl {
                name,
                name_span: self.plan.parsed.name_span.clone(),
                type_parameters: vec![],
                kind: DeclKind::Derived(domain.clone()),
                span: self.plan.parsed.span.clone(),
                public: false,
                expectations: vec![],
                allowances: vec![],
                env: false,
                synthetic_eval: false,
                process: None,
            });
        }
        for declaration in self.template_declarations {
            if !matches!(
                declaration.kind,
                DeclKind::Action(..) | DeclKind::Branch(..)
            ) {
                continue;
            }
            let guard_name = format!(
                "{}__talia_refinement_guard_{}",
                self.plan.parsed.name, declaration.name
            );
            let guard_display = declaration.name.replace("__", "_");
            self.names.insert(
                guard_name.clone(),
                format!("{}_refinement_guard_{guard_display}", self.plan.parsed.name),
                format!("{}_refinement_guard_{guard_display}", self.plan.parsed.name),
            );
            self.environment.globals.insert(
                guard_key(&declaration.name),
                Symbol {
                    generated: guard_name,
                    public: false,
                    span: declaration.span.clone(),
                },
            );
        }
    }
}
