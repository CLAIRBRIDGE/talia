use super::*;

impl Lowering<'_> {
    pub(super) fn special_records(
        &mut self,
        id: CoreExprId,
        kind: source::ExprKind,
    ) -> Option<TlaId> {
        use source::ExprKind as E;
        let result = match kind {
            E::Tuple(values) => {
                let values = values
                    .into_iter()
                    .map(|value| self.expression(value))
                    .collect();
                let ty = self.source.expression(id).ty.clone();
                self.typed_tuple(values, &ty)
            }
            E::Position(tuple, position) => {
                let tuple = self.expression(tuple);
                let position = self.node(tla::Kind::Literal(tla::Literal::Int(
                    (position + 1).to_string(),
                )));
                self.node(tla::Kind::Index(tuple, position))
            }
            E::Case { value, arms }
                if matches!(arms.as_slice(), [(source::Pattern::Tuple { .. }, _)]) =>
            {
                let value = self.expression(value);
                let (source::Pattern::Tuple { bindings }, body) = &arms[0] else {
                    unreachable!()
                };
                let body = self.expression(*body);
                let bindings = bindings
                    .iter()
                    .map(|(path, symbol)| {
                        let mut position = value;
                        for index in path {
                            let index = self.node(tla::Kind::Literal(tla::Literal::Int(
                                (index + 1).to_string(),
                            )));
                            position = self.node(tla::Kind::Index(position, index));
                        }
                        (*symbol, position)
                    })
                    .collect::<Vec<_>>();
                if bindings.is_empty() {
                    body
                } else {
                    self.node(tla::Kind::Let {
                        bindings,
                        value: body,
                    })
                }
            }
            E::Case { value, arms }
                if matches!(
                    arms.as_slice(),
                    [
                        (source::Pattern::Bool(true), _),
                        (source::Pattern::Otherwise, _)
                    ]
                ) =>
            {
                let condition = self.expression(value);
                let yes = self.expression(arms[0].1);
                let no = self.expression(arms[1].1);
                self.node(tla::Kind::If { condition, yes, no })
            }
            E::Field(record, field) => {
                let value = self.expression(record);
                let ValueType::Record(owner) = self.source.expression(record).ty else {
                    unreachable!("typed record field")
                };
                let record = &self.source.records[&owner];
                if self.apalache && record.is_message() {
                    let constructors = record
                        .constructors
                        .iter()
                        .filter(|(_, fields)| fields.iter().any(|(name, _)| name == &field))
                        .map(|(constructor, _)| constructor.clone())
                        .collect::<Vec<_>>();
                    let mut cases = Vec::with_capacity(constructors.len());
                    for constructor in constructors {
                        let (condition, payload) =
                            self.apalache_variant_payload(value, &constructor);
                        let field = self.node(tla::Kind::Field(payload, field.clone()));
                        cases.push((Some(condition), field));
                    }
                    self.node(tla::Kind::Case(cases))
                } else {
                    self.node(tla::Kind::Field(value, field))
                }
            }
            E::Record(fields) => {
                let ValueType::Record(owner) = self.source.expression(id).ty else {
                    unreachable!("typed record construction")
                };
                let record = self.source.records[&owner].clone();
                let fields = fields
                    .into_iter()
                    .zip(record.fields.iter().zip(&record.field_refinements))
                    .map(|((name, expression), ((_, ty), refinement))| {
                        let value = self.expression(expression);
                        let value =
                            self.checked_expression(expression, ty, refinement, value, &name);
                        (name, value)
                    })
                    .collect();
                self.node(tla::Kind::Record(fields))
            }
            E::Message {
                constructor,
                fields,
            } => {
                let ValueType::Record(owner) = self.source.expression(id).ty else {
                    unreachable!("typed message construction")
                };
                let record = self.source.records[&owner].clone();
                let declared = record.constructors[&constructor].clone();
                let refinements = record.constructor_refinements[&constructor].clone();
                let mut fields = fields
                    .into_iter()
                    .zip(declared.iter().zip(&refinements))
                    .map(|((name, expression), ((_, ty), refinement))| {
                        let value = self.expression(expression);
                        let value =
                            self.checked_expression(expression, ty, refinement, value, &name);
                        (name, value)
                    })
                    .collect::<Vec<_>>();
                if self.apalache {
                    self.typed_variant(owner, &constructor, fields)
                } else {
                    let tag = self.node(tla::Kind::Literal(tla::Literal::String(
                        constructor.clone(),
                    )));
                    fields.insert(0, ("tag".into(), tag));
                    self.node(tla::Kind::Record(fields))
                }
            }
            E::RecordUpdate { source, fields } => {
                let source = self.expression(source);
                let ValueType::Record(owner) = self.source.expression(id).ty else {
                    unreachable!("typed record update")
                };
                let record = self.source.records[&owner].clone();
                let fields = fields
                    .into_iter()
                    .map(|(name, expression)| {
                        let index = record
                            .fields
                            .iter()
                            .position(|(field, _)| field == &name)
                            .unwrap();
                        let ty = &record.fields[index].1;
                        let refinement = &record.field_refinements[index];
                        let value = self.expression(expression);
                        let value =
                            self.checked_expression(expression, ty, refinement, value, &name);
                        (name, value)
                    })
                    .collect();
                self.node(tla::Kind::Except { source, fields })
            }
            _ => return None,
        };
        Some(result)
    }
}
