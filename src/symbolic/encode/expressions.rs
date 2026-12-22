use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_inner(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let ty = expression.ty.clone();
        if !smt_value_type(&ty) {
            let construct = match &expression.kind {
                ExprKind::Builtin(Builtin::SetEmpty, _) => "empty set expression",
                ExprKind::Map { .. } => "map comprehension",
                ExprKind::SetFilter { .. } => "set filter",
                ExprKind::SetMap { .. } => "set image",
                ExprKind::MapLiteral(entries) if entries.is_empty() => "empty map expression",
                _ if matches!(ty, ValueType::Set(_)) => "set value",
                _ if matches!(ty, ValueType::Map(_, _)) => "map value",
                _ if matches!(ty, ValueType::List(_)) => "list value",
                _ => "value",
            };
            return self.unsupported(
                id,
                &format!("{construct} has unresolved symbolic type {ty:?}"),
            );
        }
        match self.constant(id, &mut HashMap::new()) {
            Ok(value) => {
                let value = constant_with_type(value, &ty);
                let term = Term {
                    text: constant_term(&value, self.model)?,
                    ty,
                };
                if matches!(&value, Constant::Int(text) if outside_tlc_int(text)) {
                    self.observations.push(IntegerObservation {
                        condition: active.into(),
                        term: term.text.clone(),
                        span: expression.origin.clone(),
                    });
                }
                return Ok(term);
            }
            Err(error) if error.contains("constant integer arithmetic overflow") => {
                self.constant_error_site(error, active)?;
                return Ok(Term {
                    text: self.cached_default(&ty)?,
                    ty,
                });
            }
            Err(_) => {}
        }
        match &expression.kind {
            ExprKind::Unreachable(text) => {
                self.errors.push(ErrorSite {
                    condition: active.into(),
                    span: expression.origin.clone(),
                    message: format!("reached unreachable: {text}"),
                });
                Ok(Term {
                    text: self.cached_default(&ty)?,
                    ty,
                })
            }
            ExprKind::Apply(..)
            | ExprKind::Operator(..)
            | ExprKind::Lambda { .. }
            | ExprKind::Call(..) => self.expr_functions(id, depth, environment, active, ty),
            ExprKind::Binary(..) => self.expr_binary(id, depth, environment, active, ty),
            ExprKind::Quant { .. } | ExprKind::Case { .. } => {
                self.expr_control(id, depth, environment, active, ty)
            }
            ExprKind::Field(..)
            | ExprKind::Record(..)
            | ExprKind::Message { .. }
            | ExprKind::RecordUpdate { .. }
            | ExprKind::Tuple(..)
            | ExprKind::Position(..) => self.expr_records(id, depth, environment, active, ty),
            ExprKind::Index(..)
            | ExprKind::Map { .. }
            | ExprKind::MapLiteral(..)
            | ExprKind::MapUpdate { .. } => self.expr_maps(id, depth, environment, active, ty),
            ExprKind::SetFilter { .. } | ExprKind::SetMap { .. } => {
                self.expr_sets(id, depth, environment, active, ty)
            }
            ExprKind::Builtin(builtin, _) => match builtin {
                Builtin::MapSumOn => self.expr_map_sum(id, depth, environment, active),
                Builtin::FoldSet
                | Builtin::FoldFunctionOn
                | Builtin::FoldFunction
                | Builtin::SumBy
                | Builtin::FoldList => self.expr_functions(id, depth, environment, active, ty),
                Builtin::Abs
                | Builtin::Min
                | Builtin::Max
                | Builtin::Div
                | Builtin::Mod
                | Builtin::Pow
                | Builtin::BitAnd
                | Builtin::BitXor
                | Builtin::IntDiv
                | Builtin::CommonPowerOfTwo
                | Builtin::IsPowerOfTwo
                | Builtin::Range => self.expr_numbers(id, depth, environment, active, ty),
                Builtin::MapToList
                | Builtin::MapEmpty
                | Builtin::MapInverse
                | Builtin::BagSum
                | Builtin::MapInsert
                | Builtin::MapKeys
                | Builtin::MapContains
                | Builtin::MapSize => self.expr_maps(id, depth, environment, active, ty),
                Builtin::SetEmpty
                | Builtin::SetOf
                | Builtin::SetInsert
                | Builtin::SetRemove
                | Builtin::SetUnion
                | Builtin::SetIntersect
                | Builtin::SetDifference
                | Builtin::SetContains
                | Builtin::SetIsEmpty
                | Builtin::ChoiceGuard
                | Builtin::SetIsSubset
                | Builtin::SetPick
                | Builtin::SetSize
                | Builtin::SetSubsets => self.expr_sets(id, depth, environment, active, ty),
                Builtin::ListEmpty
                | Builtin::ListOf
                | Builtin::ListLength
                | Builtin::ListIsEmpty
                | Builtin::ListContains
                | Builtin::ListFirst
                | Builtin::ListRest
                | Builtin::ListAppend
                | Builtin::ListConcat
                | Builtin::ListIndex
                | Builtin::ListSlice => self.expr_lists(id, depth, environment, active, ty),
                Builtin::SetToList
                | Builtin::SetMax
                | Builtin::SetMin
                | Builtin::ListMax
                | Builtin::ListMin => self.expr_ordered_collections(id, depth, environment, active),
                Builtin::ListBounded
                | Builtin::ListIsPrefix
                | Builtin::ListIsStrictPrefix
                | Builtin::ListLongestCommonPrefix
                | Builtin::ListRotate
                | Builtin::ListRotations
                | Builtin::ListLexLeq
                | Builtin::ListPermutations => {
                    self.expr_list_order(id, depth, environment, active, ty)
                }
                Builtin::ListFilter
                | Builtin::ListMap
                | Builtin::ListRemoveAt
                | Builtin::ListRemoveAll
                | Builtin::ListToSet
                | Builtin::ListIndexOf => {
                    self.expr_list_transforms(id, depth, environment, active, ty)
                }
            },
            _ => self.expr_values(id, depth, environment, active, ty),
        }
    }

    pub(super) fn finish_expression(
        &mut self,
        expression: &crate::backend::core::Expression,
        term: Term,
        active: &str,
    ) -> Result<Term, String> {
        if matches!(term.ty, ValueType::Int) {
            self.observations.push(IntegerObservation {
                condition: and(&[active.into(), outside_tlc_range(&term.text)]),
                term: term.text.clone(),
                span: expression.origin.clone(),
            });
        }
        Ok(term)
    }

    pub(super) fn unsupported<T>(&self, id: ExprId, feature: &str) -> Result<T, String> {
        Err(located(
            &self.model.expression(id).origin,
            &format!("not supported on --engine symbolic yet: {feature}"),
        ))
    }
}

fn outside_tlc_int(text: &str) -> bool {
    text.parse::<i64>()
        .map_or(true, |value| i32::try_from(value).is_err())
}
