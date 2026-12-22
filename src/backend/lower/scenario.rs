use super::*;

impl Lowering<'_> {
    pub(super) fn scenario_value(
        &mut self,
        value: &ast::Expr,
        checked: &Checked,
        expected: &ValueType,
    ) -> ast::Result<TlaId> {
        Ok(match &value.kind {
            ast::ExprKind::Int(digits) => {
                let digits = self.text(digits.clone());
                self.integer(digits)
            }
            ast::ExprKind::Bool(true) => self.truth(),
            ast::ExprKind::Bool(false) => self.falsehood(),
            ast::ExprKind::String(value) => {
                let value = self.text(value.clone());
                self.string(value)
            }
            ast::ExprKind::Name(name) => {
                let owner_name = &checked.constructors[name];
                let owner = checked
                    .declarations
                    .iter()
                    .position(|declaration| declaration.name == *owner_name)
                    .map(SymbolId)
                    .expect("checked enum owner");
                if checked.records.contains_key(owner_name) {
                    let tag = self.node(tla::Kind::Literal(tla::Literal::String(name.clone())));
                    if self.apalache {
                        let payload = self.node(tla::Kind::Literal(tla::Literal::Bool(true)));
                        let variant = self.node(tla::Kind::Builtin(tla::Builtin::Variant));
                        return Ok(self.node(tla::Kind::Call(variant, vec![tag, payload])));
                    }
                    return Ok(self.node(tla::Kind::Record(vec![("tag".into(), tag)])));
                }
                let variant = self.text(name.clone());
                self.enum_value(owner, variant)
            }
            ast::ExprKind::Unary(operator, inner) if operator == "-" => {
                let value = self.scenario_value(inner, checked, expected)?;
                self.neg(value)
            }
            ast::ExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("set.empty") =>
            {
                self.empty_collection(expected)
            }
            ast::ExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("set.of") =>
            {
                let ValueType::Set(element) = expected else {
                    unreachable!("checked scenario set type")
                };
                if values.is_empty() {
                    return Ok(self.empty_collection(expected));
                }
                let values = values
                    .iter()
                    .map(|value| self.scenario_value(value, checked, element))
                    .collect::<ast::Result<Vec<_>>>()?;
                self.node(tla::Kind::Set(values))
            }
            ast::ExprKind::Call(callee, values)
                if matches!(
                    crate::check::call_name(callee).as_deref(),
                    Some("list.empty" | "list.of")
                ) =>
            {
                let ValueType::List(element) = expected else {
                    unreachable!("checked scenario list type")
                };
                if values.is_empty() {
                    return Ok(self.empty_collection(expected));
                }
                let values = values
                    .iter()
                    .map(|value| self.scenario_value(value, checked, element))
                    .collect::<ast::Result<Vec<_>>>()?;
                self.node(tla::Kind::Tuple(values))
            }
            ast::ExprKind::Tuple(values) => {
                let ValueType::Tuple(types) = expected else {
                    unreachable!("checked scenario tuple type")
                };
                let values = values
                    .iter()
                    .zip(types.iter())
                    .map(|(value, ty)| self.scenario_value(value, checked, ty))
                    .collect::<ast::Result<Vec<_>>>()?;
                self.node(tla::Kind::Tuple(values))
            }
            ast::ExprKind::Record {
                constructor,
                copy: None,
                fields,
            } => {
                let ValueType::Record(expected_owner) = expected else {
                    unreachable!("checked scenario record type")
                };
                let record = &self.source.records[expected_owner];
                let field_types = if record.is_message() {
                    record.constructors[constructor].clone()
                } else {
                    record.fields.clone()
                };
                let mut fields = fields
                    .iter()
                    .map(|(name, value, _)| {
                        let ty = &field_types
                            .iter()
                            .find(|(field, _)| field == name)
                            .expect("checked scenario record field")
                            .1;
                        Ok((name.clone(), self.scenario_value(value, checked, ty)?))
                    })
                    .collect::<ast::Result<Vec<_>>>()?;
                let owner = &checked.constructors[constructor];
                if checked.records[owner].is_message() {
                    let tag = self.node(tla::Kind::Literal(tla::Literal::String(
                        constructor.clone(),
                    )));
                    if self.apalache {
                        let payload = self.node(tla::Kind::Record(fields));
                        let variant = self.node(tla::Kind::Builtin(tla::Builtin::Variant));
                        self.node(tla::Kind::Call(variant, vec![tag, payload]))
                    } else {
                        fields.insert(0, ("tag".into(), tag));
                        self.node(tla::Kind::Record(fields))
                    }
                } else {
                    self.node(tla::Kind::Record(fields))
                }
            }
            ast::ExprKind::MapLiteral {
                spread: None,
                entries,
            } => {
                let ValueType::Map(key_type, value_type) = expected else {
                    unreachable!("checked scenario map type")
                };
                if entries.is_empty() {
                    return Ok(self.empty_map(key_type, value_type));
                }
                let entries = entries
                    .iter()
                    .map(|(key, value)| {
                        Ok((
                            self.scenario_value(key, checked, key_type)?,
                            self.scenario_value(value, checked, value_type)?,
                        ))
                    })
                    .collect::<ast::Result<Vec<_>>>()?;
                self.node(tla::Kind::FunctionLiteral(entries))
            }
            _ => return Err(value.span.error("unsupported checked scenario literal")),
        })
    }
}
