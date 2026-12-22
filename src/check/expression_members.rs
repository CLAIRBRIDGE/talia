use super::*;

impl Checker<'_> {
    pub(super) fn expr_member(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        let ExprKind::Member(record, field) = &e.kind else {
            unreachable!("expression dispatch")
        };
        let t = {
            let value = self.expr(record, env, temporal)?;
            if field == "value"
                && let Some(payload) = self.option_payload_type(value)
            {
                let written = crate::structure::expression_text(record);
                if stable_option_read(record)
                    .is_some_and(|key| self.narrowed_options.contains(&key))
                {
                    self.model.source_types.insert(e.span.clone(), payload);
                    return Ok(payload);
                }
                return Err(record.span.error(format!(
                        "{written} may be None; test {written} != None first, or write {written} ?? default"
                    )));
            }
            if let Type::Parameterized(owner, arguments) = self.model.types.get(value).clone() {
                let record_type = self.record_for_arguments(&owner, &arguments);
                if record_type.is_message() {
                    match self.parameterized_shared_field(&record_type, field, &e.span) {
                        Ok(ty) => return Ok(ty),
                        Err(constructors) => {
                            let matching = record_type
                                .constructors
                                .keys()
                                .filter(|constructor| !constructors.contains(constructor))
                                .map(String::as_str)
                                .collect::<Vec<_>>();
                            return Err(e.span.error(format!(
                                    "field access is not available on multi-constructor type {owner}\nhelp: use case to match {}; constructors without the same field are {}",
                                    join_or(&matching),
                                    join_or(&constructors.iter().map(String::as_str).collect::<Vec<_>>())
                                )));
                        }
                    }
                }
                return record_type.field_index.get(field).copied().ok_or_else(|| {
                    e.span
                        .error(format!("unknown field {field} on record {owner}"))
                });
            }
            let owner = match self.model.types.get(value).clone() {
                Type::Record(owner) => {
                    let record_type = self.record_schema(&owner);
                    if record_type.is_message() {
                        match self.shared_field(&owner, field, &e.span) {
                            Ok(ty) => {
                                self.model.source_types.insert(e.span.clone(), ty);
                                return Ok(ty);
                            }
                            Err(constructors) => {
                                let matching = record_type
                                    .constructors
                                    .keys()
                                    .filter(|constructor| !constructors.contains(constructor))
                                    .map(String::as_str)
                                    .collect::<Vec<_>>();
                                return Err(e.span.error(format!(
                                        "field access is not available on multi-constructor type {owner}\nhelp: use case to match {}; constructors without the same field are {}",
                                        join_or(&matching),
                                        join_or(&constructors.iter().map(String::as_str).collect::<Vec<_>>())
                                    )));
                            }
                        }
                    }
                    owner
                }
                Type::Var => {
                    let result = self.model.types.fresh();
                    self.deferred.push(Deferred {
                        kind: DeferredKind::Member {
                            field: field.clone(),
                        },
                        selector: value,
                        result,
                        selector_name: expression_label(record),
                        span: e.span.clone(),
                    });
                    self.model.source_types.insert(e.span.clone(), result);
                    return Ok(result);
                }
                Type::Set(_) | Type::List(_) | Type::Map(_, _)
                    if matches!(field.as_str(), "size" | "keys" | "subsets") =>
                {
                    return self.collection_member(e, value, field);
                }
                _ => {
                    return Err(record.span.error(format!(
                        "field access requires a record or collection member, found {}",
                        self.model.types.show(value)
                    )));
                }
            };
            self.record_schema(&owner)
                .field_index
                .get(field)
                .copied()
                .ok_or_else(|| {
                    e.span
                        .error(format!("unknown field {field} on record {owner}"))
                })?
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }
}
