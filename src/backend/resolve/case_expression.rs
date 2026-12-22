use super::*;

impl Resolver<'_> {
    pub(super) fn case_expression(
        &mut self,
        e: &ast::Expr,
        env: &Scope,
    ) -> ast::Result<(ExprKind, ValueType, Effect)> {
        let ast::ExprKind::Case(value, arms) = &e.kind else {
            unreachable!("case dispatch")
        };
        Ok({
            let value = self.expr(value, env)?;
            let input_ty = self.output.expression(value).ty.clone();
            let mut effect = self.output.expression(value).effect.clone();
            let mut resolved = vec![];
            let mut ty = None;
            for (pattern, body) in arms {
                let name = pattern.constructor_name();
                let mut inner = env.clone();
                let pattern = match pattern {
                    ast::Pattern::Name(_) if name == "True" => Pattern::Bool(true),
                    ast::Pattern::Name(_) if name == "False" => Pattern::Bool(false),
                    ast::Pattern::Name(_) if name == "_" => Pattern::Otherwise,
                    ast::Pattern::Name(_) => {
                        let owner_name = self.checked.constructors.get(name).ok_or_else(|| {
                            e.span
                                .error(format!("internal: unknown pattern constructor {name}"))
                        })?;
                        let owner = self.globals[owner_name];
                        if self.checked.records.contains_key(owner_name) {
                            Pattern::Record {
                                owner,
                                constructor: name.into(),
                                bindings: vec![],
                                tagged: self.checked.records[owner_name].is_message(),
                            }
                        } else {
                            Pattern::Enum {
                                owner,
                                variant: name.into(),
                            }
                        }
                    }
                    ast::Pattern::Constructor { fields, .. } => {
                        let owner_name = &self.checked.constructors[name];
                        let owner = self.globals[owner_name];
                        let declared = self.output.records[&owner]
                            .constructor_fields(name)
                            .expect("checked pattern constructor")
                            .to_vec();
                        let mut bindings = vec![];
                        for field in fields {
                            if field.binding == "_" {
                                continue;
                            }
                            let field_type = declared
                                .iter()
                                .find(|(candidate, _)| candidate == &field.name)
                                .map(|(_, ty)| ty.clone())
                                .expect("checked pattern field");
                            let symbol = self.local(&field.binding, field_type, false, &field.span);
                            inner.insert(field.binding.clone(), symbol);
                            bindings.push((field.name.clone(), symbol));
                        }
                        Pattern::Record {
                            owner,
                            constructor: name.into(),
                            bindings,
                            tagged: self.checked.records[owner_name].is_message(),
                        }
                    }
                    ast::Pattern::Tuple(_) => {
                        fn collect(
                            pattern: &ast::Pattern,
                            path: &mut Vec<usize>,
                            output: &mut Vec<(Vec<usize>, String)>,
                        ) {
                            match pattern {
                                ast::Pattern::Name(name)
                                    if name != "_" && !ast::Pattern::names_constructor(name) =>
                                {
                                    output.push((path.clone(), name.clone()))
                                }
                                ast::Pattern::Tuple(elements) => {
                                    for (position, element) in elements.iter().enumerate() {
                                        path.push(position);
                                        collect(element, path, output);
                                        path.pop();
                                    }
                                }
                                ast::Pattern::Name(_) | ast::Pattern::Constructor { .. } => {}
                            }
                        }
                        fn position_type(mut ty: ValueType, path: &[usize]) -> ValueType {
                            for position in path {
                                let ValueType::Tuple(values) = ty else {
                                    unreachable!("checked tuple pattern path")
                                };
                                ty = values[*position].clone();
                            }
                            ty
                        }
                        let mut names = vec![];
                        collect(pattern, &mut vec![], &mut names);
                        let mut bindings = vec![];
                        for (path, name) in names {
                            let symbol = self.local(
                                &name,
                                position_type(input_ty.clone(), &path),
                                false,
                                &e.span,
                            );
                            inner.insert(name, symbol);
                            bindings.push((path, symbol));
                        }
                        Pattern::Tuple { bindings }
                    }
                };
                let body = self.block(body, &inner)?;
                let info = self.output.expression(body);
                effect = effect.join(&info.effect);
                ty = Some(info.ty.clone());
                resolved.push((pattern, body));
            }
            (
                ExprKind::Case {
                    value,
                    arms: resolved,
                },
                ty.ok_or_else(|| e.span.error("empty checked case"))?,
                effect,
            )
        })
    }
}
