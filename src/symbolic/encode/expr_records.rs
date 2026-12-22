use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_records(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Field(record, field) => {
                let record = self.expr(*record, depth, environment, active)?;
                let ValueType::Record(owner) = record.ty else {
                    unreachable!("typed record field")
                };
                let constructors = &self.model.records[&owner].constructors;
                let mut reads = constructors
                    .iter()
                    .filter(|(_, fields)| fields.iter().any(|(name, _)| name == field))
                    .map(|(constructor, _)| {
                        (
                            format!(
                                "((_ is {}) {})",
                                record_constructor(owner, constructor),
                                record.text
                            ),
                            format!(
                                "({} {})",
                                record_selector(owner, constructor, field),
                                record.text
                            ),
                        )
                    })
                    .collect::<Vec<_>>();
                let (_, mut text) = reads.pop().expect("record has a constructor");
                for (condition, read) in reads.into_iter().rev() {
                    text = format!("(ite {condition} {read} {text})");
                }
                Term { text, ty }
            }
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                let ValueType::Record(owner) = &ty else {
                    unreachable!("typed record construction")
                };
                let constructor = match &expression.kind {
                    ExprKind::Message { constructor, .. } => constructor.as_str(),
                    ExprKind::Record(_) => self.model.records[owner].constructor.as_str(),
                    _ => unreachable!(),
                };
                let values = fields
                    .iter()
                    .map(|(_, value)| self.expr(*value, depth, environment, active))
                    .collect::<Result<Vec<_>, _>>()?;
                let declared = self.model.records[owner].constructors[constructor].clone();
                let refinements =
                    self.model.records[owner].constructor_refinements[constructor].clone();
                for ((((field, field_ty), refinement), value), (_, expression_id)) in
                    declared.iter().zip(&refinements).zip(&values).zip(fields)
                {
                    let check = (field.as_str(), field_ty, refinement, *expression_id);
                    self.field_range(check, value, depth, environment, active)?;
                }
                let arguments = values
                    .iter()
                    .map(|value| value.text.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                let constructor = record_constructor(*owner, constructor);
                Term {
                    text: if arguments.is_empty() {
                        constructor
                    } else {
                        format!("({constructor} {arguments})")
                    },
                    ty,
                }
            }
            ExprKind::RecordUpdate { source, fields } => {
                let source = self.expr(*source, depth, environment, active)?;
                let ValueType::Record(owner) = &ty else {
                    unreachable!("typed record update")
                };
                let record = &self.model.records[owner];
                let constructor = &record.constructor;
                let declared = record.constructors[constructor]
                    .iter()
                    .zip(&record.constructor_refinements[constructor])
                    .map(|((field, field_ty), refinement)| (field.as_str(), (field_ty, refinement)))
                    .collect::<BTreeMap<_, _>>();
                let mut updates = BTreeMap::new();
                for (field, site) in fields {
                    let value = self.expr(*site, depth, environment, active)?;
                    let (field_ty, refinement) = declared[field.as_str()];
                    let check = (field.as_str(), field_ty, refinement, *site);
                    self.field_range(check, &value, depth, environment, active)?;
                    updates.insert(field.as_str(), value.text);
                }
                let values = record.constructors[constructor]
                    .iter()
                    .map(|(field, _)| {
                        updates.get(field.as_str()).cloned().unwrap_or_else(|| {
                            format!(
                                "({} {})",
                                record_selector(*owner, constructor, field),
                                source.text
                            )
                        })
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                Term {
                    text: format!("({} {values})", record_constructor(*owner, constructor)),
                    ty,
                }
            }
            ExprKind::Tuple(values) => {
                let values = values
                    .iter()
                    .map(|value| self.expr(*value, depth, environment, active))
                    .collect::<Result<Vec<_>, _>>()?;
                Term {
                    text: format!(
                        "({} {})",
                        tuple_constructor(&ty),
                        values
                            .iter()
                            .map(|value| value.text.as_str())
                            .collect::<Vec<_>>()
                            .join(" ")
                    ),
                    ty,
                }
            }
            ExprKind::Position(tuple, position) => {
                let tuple = self.expr(*tuple, depth, environment, active)?;
                Term {
                    text: format!("({} {})", tuple_selector(&tuple.ty, *position), tuple.text),
                    ty,
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }

    fn field_range(
        &mut self,
        (field, field_ty, refinement, site): (&str, &ValueType, &core::Refinement, ExprId),
        value: &Term,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        let valid = self.refinement_predicate(
            field_ty,
            refinement,
            &value.text,
            depth,
            environment,
            active,
        )?;
        if valid != "true" {
            self.errors.push(ErrorSite {
                condition: and(&[active.into(), format!("(not {valid})")]),
                span: self.model.expression(site).origin.clone(),
                message: format!("{field} is outside its declared range"),
            });
        }
        Ok(())
    }
}
