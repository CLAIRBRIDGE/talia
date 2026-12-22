use super::*;
use std::sync::Arc;

impl<'a> Encoder<'a> {
    pub(super) fn constant_inner(
        &self,
        id: ExprId,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<Constant, String> {
        let expression = self.model.expression(id);
        let error = || {
            located(
                &expression.origin,
                "not supported on --engine symbolic yet: non-constant finite domain",
            )
        };
        match &expression.kind {
            ExprKind::Literal(Literal::Int(value)) => {
                decimal(value).map(Constant::Int).map_err(|_| error())
            }
            ExprKind::Literal(Literal::Bool(value)) => Ok(Constant::Bool(*value)),
            ExprKind::Literal(Literal::Enum { owner, variant }) => {
                Ok(Constant::Enum(*owner, variant.clone()))
            }
            ExprKind::Tuple(values) => Ok(Constant::Tuple(
                values
                    .iter()
                    .map(|value| self.constant(*value, locals))
                    .collect::<Result<_, _>>()?,
            )),
            ExprKind::Position(value, position) => {
                let Constant::Tuple(values) = self.constant(*value, locals)? else {
                    return Err(error());
                };
                values.get(*position).cloned().ok_or_else(error)
            }
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                let ValueType::Record(owner) = expression.ty else {
                    unreachable!("typed record constant")
                };
                let constructor = match &expression.kind {
                    ExprKind::Message { constructor, .. } => constructor.clone(),
                    _ => self.model.records[&owner].constructor.clone(),
                };
                let values = fields
                    .iter()
                    .map(|(name, value)| Ok((name.clone(), self.constant(*value, locals)?)))
                    .collect::<Result<Vec<_>, String>>()?;
                self.constant_fields_fit(owner, &constructor, fields, &values, locals)?;
                Ok(Constant::Record(owner, constructor, values))
            }
            ExprKind::Builtin(Builtin::SetInsert | Builtin::SetRemove, values) => {
                let Constant::Set(element, mut items) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let value = self.constant(values[1], locals)?;
                if matches!(&expression.kind, ExprKind::Builtin(Builtin::SetInsert, _)) {
                    if !items.contains(&value) {
                        items.push(value);
                    }
                } else {
                    items.retain(|item| item != &value);
                }
                Ok(canonical_constant_set(element, items))
            }
            ExprKind::Builtin(
                builtin @ (Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDifference),
                values,
            ) => {
                let Constant::Set(element, left) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let Constant::Set(_, right) = self.constant(values[1], locals)? else {
                    return Err(error());
                };
                let items = match builtin {
                    Builtin::SetUnion => left.into_iter().chain(right).collect::<Vec<_>>(),
                    Builtin::SetIntersect => left
                        .into_iter()
                        .filter(|item| right.binary_search(item).is_ok())
                        .collect(),
                    Builtin::SetDifference => left
                        .into_iter()
                        .filter(|item| right.binary_search(item).is_err())
                        .collect(),
                    _ => unreachable!(),
                };
                Ok(canonical_constant_set(element, items))
            }
            ExprKind::Builtin(Builtin::ListEmpty | Builtin::ListOf, values) => {
                let ValueType::List(element) = &expression.ty else {
                    unreachable!("typed constant list")
                };
                if values.len() > self.list_bound {
                    return Err(error());
                }
                Ok(Constant::List(
                    element.clone(),
                    values
                        .iter()
                        .map(|value| self.constant(*value, locals))
                        .collect::<Result<_, _>>()?,
                ))
            }
            ExprKind::MapLiteral(entries) => {
                let ValueType::Map(key, value) = &expression.ty else {
                    unreachable!("typed constant map")
                };
                let mut folded: Vec<(Constant, Constant)> = Vec::new();
                for (entry_key, entry_value) in entries {
                    let constant = self.constant(*entry_key, locals)?;
                    if let Some(first) = folded.iter().position(|(k, _)| *k == constant) {
                        let first = &self.model.expression(entries[first].0).origin;
                        return Err(located(
                            &self.model.expression(*entry_key).origin,
                            &crate::check::repeated_key_message(
                                &crate::artifact::diagnostic_text(&first.file),
                                first.line,
                                first.column,
                            ),
                        ));
                    }
                    folded.push((constant, self.constant(*entry_value, locals)?));
                }
                Ok(canonical_constant_map(key.clone(), value.clone(), folded))
            }
            ExprKind::Field(value, field) => {
                let Constant::Record(_, _, fields) = self.constant(*value, locals)? else {
                    return Err(error());
                };
                fields
                    .into_iter()
                    .find_map(|(name, value)| (name == *field).then_some(value))
                    .ok_or_else(error)
            }
            ExprKind::RecordUpdate { source, fields } => {
                let Constant::Record(owner, constructor, values) =
                    self.constant(*source, locals)?
                else {
                    return Err(error());
                };
                let updates = fields
                    .iter()
                    .map(|(name, value)| Ok((name.clone(), self.constant(*value, locals)?)))
                    .collect::<Result<Vec<_>, String>>()?;
                self.constant_fields_fit(owner, &constructor, fields, &updates, locals)?;
                let mut values = values.into_iter().collect::<BTreeMap<_, _>>();
                values.extend(updates);
                let ordered = self.model.records[&owner].constructors[&constructor]
                    .iter()
                    .map(|(field, _)| {
                        (
                            field.clone(),
                            values.remove(field).expect("checked record field"),
                        )
                    })
                    .collect();
                Ok(Constant::Record(owner, constructor, ordered))
            }
            ExprKind::Name(symbol) => {
                if let Some(value) = locals.get(symbol).or(self.scenario[symbol.0].as_ref()) {
                    return Ok(value.clone());
                }
                match self.definitions[symbol.0] {
                    Some(DefinitionKind::Value(value)) => self.constant(*value, locals),
                    Some(DefinitionKind::Enum(variants)) => Ok(canonical_constant_set(
                        Arc::new(ValueType::Enum(*symbol)),
                        variants
                            .iter()
                            .map(|variant| Constant::Enum(*symbol, variant.clone()))
                            .collect(),
                    )),
                    _ => Err(error()),
                }
            }
            ExprKind::Unary(Unary::Not, value) => match self.constant(*value, locals)? {
                Constant::Bool(value) => Ok(Constant::Bool(!value)),
                _ => Err(error()),
            },
            ExprKind::Unary(Unary::Neg, value) => match self.constant(*value, locals)? {
                Constant::Int(value) => value
                    .parse::<i64>()
                    .map_err(|_| error())?
                    .checked_neg()
                    .map(|value| Constant::Int(value.to_string()))
                    .ok_or_else(|| {
                        located(&expression.origin, "constant integer arithmetic overflow")
                    }),
                _ => Err(error()),
            },
            ExprKind::Binary(
                operator @ (Binary::And | Binary::Or | Binary::Implies),
                left,
                right,
            ) => {
                let Constant::Bool(left) = self.constant(*left, locals)? else {
                    return Err(error());
                };
                if left == (*operator == Binary::Or) {
                    return Ok(Constant::Bool(*operator != Binary::And));
                }
                match self.constant(*right, locals)? {
                    right @ Constant::Bool(_) => Ok(right),
                    _ => Err(error()),
                }
            }
            ExprKind::Binary(operator, left, right) => {
                let left = self.constant(*left, locals)?;
                let right = self.constant(*right, locals)?;
                match (operator, left, right) {
                    (Binary::Equal | Binary::Equivalent, left, right) => {
                        Ok(Constant::Bool(left == right))
                    }
                    (Binary::NotEqual, left, right) => Ok(Constant::Bool(left != right)),
                    (operator, Constant::Int(a), Constant::Int(b)) => {
                        let a = a.parse::<i64>().map_err(|_| error())?;
                        let b = b.parse::<i64>().map_err(|_| error())?;
                        match operator {
                            Binary::Less => Ok(Constant::Bool(a < b)),
                            Binary::LessEqual => Ok(Constant::Bool(a <= b)),
                            Binary::Greater => Ok(Constant::Bool(a > b)),
                            Binary::GreaterEqual => Ok(Constant::Bool(a >= b)),
                            Binary::Add => a
                                .checked_add(b)
                                .map(|value| Constant::Int(value.to_string()))
                                .ok_or_else(|| {
                                    located(
                                        &expression.origin,
                                        "constant integer arithmetic overflow",
                                    )
                                }),
                            Binary::Sub => a
                                .checked_sub(b)
                                .map(|value| Constant::Int(value.to_string()))
                                .ok_or_else(|| {
                                    located(
                                        &expression.origin,
                                        "constant integer arithmetic overflow",
                                    )
                                }),
                            Binary::Mul => a
                                .checked_mul(b)
                                .map(|value| Constant::Int(value.to_string()))
                                .ok_or_else(|| {
                                    located(
                                        &expression.origin,
                                        "constant integer arithmetic overflow",
                                    )
                                }),
                            Binary::Div if b > 0 => Ok(Constant::Int(a.div_euclid(b).to_string())),
                            Binary::Mod if b > 0 => Ok(Constant::Int(a.rem_euclid(b).to_string())),
                            Binary::Pow if a == 0 && b == 0 => {
                                Err(located(&expression.origin, "0 ^ 0 is undefined"))
                            }
                            Binary::Pow if b >= 0 && (a != 0 || b != 0) => u32::try_from(b)
                                .ok()
                                .and_then(|exponent| a.checked_pow(exponent))
                                .map(|value| Constant::Int(value.to_string()))
                                .ok_or_else(error),
                            Binary::Range if too_wide(a, b) => Err(error()),
                            Binary::Range => Ok(canonical_constant_set(
                                Arc::new(ValueType::Int),
                                if a <= b {
                                    (a..=b)
                                        .map(|value| Constant::Int(value.to_string()))
                                        .collect()
                                } else {
                                    Vec::new()
                                },
                            )),
                            _ => Err(error()),
                        }
                    }
                    _ => Err(error()),
                }
            }
            ExprKind::Builtin(Builtin::Abs, values) => {
                let Constant::Int(value) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let value = value.parse::<i64>().map_err(|_| error())?;
                Ok(Constant::Int(
                    value.checked_abs().ok_or_else(error)?.to_string(),
                ))
            }
            ExprKind::Builtin(builtin @ (Builtin::Div | Builtin::Mod | Builtin::Pow), values) => {
                let Constant::Int(left) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let Constant::Int(right) = self.constant(values[1], locals)? else {
                    return Err(error());
                };
                let left = left.parse::<i64>().map_err(|_| error())?;
                let right = right.parse::<i64>().map_err(|_| error())?;
                if *builtin == Builtin::Pow && left == 0 && right == 0 {
                    return Err(located(&expression.origin, "0 ^ 0 is undefined"));
                }
                let value = match builtin {
                    Builtin::Div if right > 0 => Some(left.div_euclid(right)),
                    Builtin::Mod if right > 0 => Some(left.rem_euclid(right)),
                    Builtin::Pow if right >= 0 && (left != 0 || right != 0) => u32::try_from(right)
                        .ok()
                        .and_then(|exponent| left.checked_pow(exponent)),
                    _ => None,
                }
                .ok_or_else(error)?;
                Ok(Constant::Int(value.to_string()))
            }
            ExprKind::Builtin(Builtin::SetEmpty, _) => {
                let ValueType::Set(element) = &expression.ty else {
                    unreachable!("typed empty set")
                };
                Ok(Constant::Set(element.clone(), Vec::new()))
            }
            ExprKind::Builtin(Builtin::SetOf, values) => {
                let ValueType::Set(element) = &expression.ty else {
                    unreachable!("typed set")
                };
                Ok(canonical_constant_set(
                    element.clone(),
                    values
                        .iter()
                        .map(|value| self.constant(*value, locals))
                        .collect::<Result<_, _>>()?,
                ))
            }
            ExprKind::Builtin(Builtin::SetContains, values) => {
                let Constant::Set(_, items) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let value = self.constant(values[1], locals)?;
                Ok(Constant::Bool(items.binary_search(&value).is_ok()))
            }
            ExprKind::Builtin(Builtin::SetSize, values) => {
                let Constant::Set(_, items) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                Ok(Constant::Int(items.len().to_string()))
            }
            ExprKind::Builtin(Builtin::SetIsSubset, values) => {
                let Constant::Set(_, left) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let Constant::Set(_, right) = self.constant(values[1], locals)? else {
                    return Err(error());
                };
                Ok(Constant::Bool(
                    left.iter().all(|item| right.binary_search(item).is_ok()),
                ))
            }
            ExprKind::Builtin(Builtin::FoldSet, values) => {
                let Constant::Set(_, mut items) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                constant_order::sort(&mut items, |value| value, self.model, self.pick_ranks());
                let mut result = self.constant(values[2], locals)?;
                for item in items {
                    result = self.apply_constant_function(values[1], vec![result, item], locals)?;
                }
                Ok(result)
            }
            ExprKind::Builtin(Builtin::Range, values) => {
                let Constant::Int(start) = self.constant(values[0], locals)? else {
                    return Err(error());
                };
                let Constant::Int(end) = self.constant(values[1], locals)? else {
                    return Err(error());
                };
                let start = start.parse::<i64>().map_err(|_| error())?;
                let end = end.parse::<i64>().map_err(|_| error())?;
                if too_wide(start, end) {
                    return Err(error());
                }
                Ok(canonical_constant_set(
                    Arc::new(ValueType::Int),
                    if start <= end {
                        (start..=end)
                            .map(|value| Constant::Int(value.to_string()))
                            .collect()
                    } else {
                        Vec::new()
                    },
                ))
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let ValueType::Set(element) = &expression.ty else {
                    return Err(error());
                };
                let mut values = Vec::new();
                self.constant_set_map(binders, 0, *value, *predicate, locals, &mut values)?;
                Ok(canonical_constant_set(element.clone(), values))
            }
            ExprKind::Call(symbol, arguments) => {
                let DefinitionKind::Function { parameters, body } =
                    self.definitions[symbol.0].ok_or_else(error)?
                else {
                    return Err(error());
                };
                let values = arguments
                    .iter()
                    .map(|argument| self.constant(*argument, locals))
                    .collect::<Result<Vec<_>, _>>()?;
                for (parameter, value) in parameters.iter().zip(&values) {
                    if let Some(refinement) = self.model.refinements.get(parameter)
                        && !self.constant_in_range(refinement, value, locals)?
                    {
                        return Err(error());
                    }
                }
                let caller = self.constant_caller(id, locals)?;
                let bindings = parameters.iter().copied().zip(values).collect();
                self.with_constant_bindings(locals, bindings, |locals| {
                    self.constant_call_checks(*symbol, id, caller, locals)?;
                    let result = self.constant(*body, locals)?;
                    if let Some(refinement) = self.model.result_refinements.get(symbol)
                        && !self.constant_in_range(refinement, &result, locals)?
                    {
                        return Err(error());
                    }
                    Ok(result)
                })
            }
            ExprKind::Case { value, arms } => {
                let value = self.constant(*value, locals)?;
                for (pattern, body) in arms {
                    let Some(bindings) = self.constant_pattern_bindings(pattern, &value) else {
                        continue;
                    };
                    return self.with_constant_bindings(locals, bindings, |locals| {
                        self.constant(*body, locals)
                    });
                }
                Err(error())
            }
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => {
                let Constant::Set(_, items) = self.constant(*domain, locals)? else {
                    return Err(error());
                };
                self.with_constant_bindings(
                    locals,
                    items
                        .first()
                        .cloned()
                        .map(|item| (*binder, item))
                        .into_iter()
                        .collect(),
                    |locals| {
                        for item in items {
                            locals.insert(*binder, item);
                            let Constant::Bool(item) = self.constant(*value, locals)? else {
                                return Err(error());
                            };
                            if (*universal && !item) || (!*universal && item) {
                                return Ok(Constant::Bool(item));
                            }
                        }
                        Ok(Constant::Bool(*universal))
                    },
                )
            }
            _ => Err(error()),
        }
    }
}

fn too_wide(low: i64, high: i64) -> bool {
    high.saturating_sub(low) > 100_000
}
