use super::*;
use std::sync::Arc;

impl Resolver<'_> {
    pub(super) fn call_expression(
        &mut self,
        e: &ast::Expr,
        env: &Scope,
        constant: Effect,
    ) -> ast::Result<ExprId> {
        use ast::ExprKind as A;
        let A::Call(f, args) = &e.kind else {
            unreachable!("call dispatch")
        };
        let (kind, ty, effect) = {
            if let A::Lambda(parameters, result, body) = &f.kind {
                let values = args
                    .iter()
                    .map(|argument| self.expr(argument, env))
                    .collect::<ast::Result<Vec<_>>>()?;
                let mut inner = env.clone();
                let mut ids = Vec::with_capacity(parameters.len());
                for (parameter, value) in parameters.iter().zip(&values) {
                    let ty = self.output.expression(*value).ty.clone();
                    let id = self.local(&parameter.name, ty, true, &parameter.span);
                    inner.insert(parameter.name.clone(), id);
                    ids.push(id);
                }
                let body = self.block(body, &inner)?;
                let body_info = self.output.expression(body).clone();
                let mut function_effect = body_info.effect.clone();
                for parameter in &ids {
                    function_effect.parameters.remove(parameter);
                }
                let function_type = ValueType::function(
                    ids.iter()
                        .map(|id| self.output.symbol(*id).ty.clone().unwrap())
                        .collect(),
                    Arc::new(body_info.ty.clone()),
                );
                let function = self.add(
                    f,
                    ExprKind::Lambda {
                        parameters: ids.clone(),
                        body,
                    },
                    function_type,
                    function_effect.clone(),
                );
                self.lambda_refinements(function, parameters, &ids, result.as_ref())?;
                let effect = values.iter().fold(function_effect, |effect, value| {
                    effect.join(&self.output.expression(*value).effect)
                });
                return Ok(self.add(e, ExprKind::Apply(function, values), body_info.ty, effect));
            }
            let callee_name =
                call_name(f).ok_or_else(|| e.span.error("expected a named checked call"))?;
            if !args.is_empty() && self.checked.guard_calls.contains(&e.span) {
                return self.guard_instance(&callee_name, args, env, &e.span);
            }
            let name = self
                .checked
                .resolved_builtin(e)
                .unwrap_or(&callee_name)
                .to_string();
            let values = args
                .iter()
                .map(|a| self.expr(a, env))
                .collect::<ast::Result<Vec<_>>>()?;
            let builtin = match name.as_str() {
                "min" => Some(Builtin::Min),
                "max" => Some(Builtin::Max),
                "int.abs" => Some(Builtin::Abs),
                "int.div" => Some(Builtin::Div),
                "int.mod" => Some(Builtin::Mod),
                "int.pow" => Some(Builtin::Pow),
                "set.range" => Some(Builtin::Range),
                "set.empty" => Some(Builtin::SetEmpty),
                "set.of" => Some(Builtin::SetOf),
                "set.insert" => Some(Builtin::SetInsert),
                "set.contains" => Some(Builtin::SetContains),
                "set.is_empty" => Some(Builtin::SetIsEmpty),
                "set.union" => Some(Builtin::SetUnion),
                "set.intersect" => Some(Builtin::SetIntersect),
                "set.difference" => Some(Builtin::SetDifference),
                "set.remove" => Some(Builtin::SetRemove),
                "set.is_subset" => Some(Builtin::SetIsSubset),
                "set.size" => Some(Builtin::SetSize),
                "set.subsets" => Some(Builtin::SetSubsets),
                "set.pick" => Some(Builtin::SetPick),
                "set.to_list" => Some(Builtin::SetToList),
                "set.max" => Some(Builtin::SetMax),
                "set.min" => Some(Builtin::SetMin),
                "$choice_guard" => Some(Builtin::ChoiceGuard),
                "map.insert" => Some(Builtin::MapInsert),
                "map.sum_on" => Some(Builtin::MapSumOn),
                "map.keys" => Some(Builtin::MapKeys),
                "map.size" => Some(Builtin::MapSize),
                "list.empty" => Some(Builtin::ListEmpty),
                "list.of" => Some(Builtin::ListOf),
                "list.append" => Some(Builtin::ListAppend),
                "list.concat" => Some(Builtin::ListConcat),
                "list.first" => Some(Builtin::ListFirst),
                "list.rest" => Some(Builtin::ListRest),
                "list.length" => Some(Builtin::ListLength),
                "list.is_empty" => Some(Builtin::ListIsEmpty),
                "list.contains" => Some(Builtin::ListContains),
                "list.filter" => Some(Builtin::ListFilter),
                "list.map" => Some(Builtin::ListMap),
                "list.is_prefix" => Some(Builtin::ListIsPrefix),
                "list.is_strict_prefix" => Some(Builtin::ListIsStrictPrefix),
                "list.remove_at" => Some(Builtin::ListRemoveAt),
                "list.remove_all" => Some(Builtin::ListRemoveAll),
                "list.longest_common_prefix" => Some(Builtin::ListLongestCommonPrefix),
                "list.to_set" => Some(Builtin::ListToSet),
                "list.index_of" => Some(Builtin::ListIndexOf),
                "list.rotate" => Some(Builtin::ListRotate),
                "list.rotations" => Some(Builtin::ListRotations),
                "list.lex_leq" => Some(Builtin::ListLexLeq),
                "list.permutations" => Some(Builtin::ListPermutations),
                "list.bounded" => Some(Builtin::ListBounded),
                "list.max" => Some(Builtin::ListMax),
                "list.min" => Some(Builtin::ListMin),
                _ => fold_public(&name)
                    .or_else(|| fold_intrinsic(&name))
                    .or_else(|| library_intrinsic(&name)),
            };
            let builtin = builtin.filter(|_| !self.checked.authored_call(e));
            if let Some(builtin) = builtin {
                let effect = values.iter().fold(constant, |a, id| {
                    a.join(&self.output.expression(*id).effect)
                });
                let argument = |i: usize| self.output.expression(values[i]).ty.clone();
                let ty = match builtin {
                    Builtin::Min
                    | Builtin::Max
                    | Builtin::Abs
                    | Builtin::Div
                    | Builtin::Mod
                    | Builtin::Pow => ValueType::Int,
                    Builtin::Range => ValueType::Set(Arc::new(ValueType::Int)),
                    Builtin::SetContains
                    | Builtin::SetIsEmpty
                    | Builtin::SetIsSubset
                    | Builtin::ChoiceGuard => ValueType::Bool,
                    Builtin::SetInsert
                    | Builtin::SetUnion
                    | Builtin::SetIntersect
                    | Builtin::SetDifference
                    | Builtin::SetRemove
                    | Builtin::MapInsert => argument(0),
                    Builtin::SetSize => ValueType::Int,
                    Builtin::SetSubsets => ValueType::Set(Arc::new(argument(0))),
                    Builtin::SetPick => {
                        let ValueType::Set(value) = argument(0) else {
                            unreachable!()
                        };
                        value.as_ref().clone()
                    }
                    Builtin::SetToList => {
                        let ValueType::Set(value) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::List(value)
                    }
                    Builtin::SetMax | Builtin::SetMin => {
                        let ValueType::Set(value) = argument(0) else {
                            unreachable!()
                        };
                        value.as_ref().clone()
                    }
                    Builtin::MapKeys => {
                        let ValueType::Map(k, _) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::Set(k)
                    }
                    Builtin::MapSize => ValueType::Int,
                    Builtin::ListAppend | Builtin::ListConcat | Builtin::ListRest => argument(0),
                    Builtin::ListFirst => {
                        let ValueType::List(value) = argument(0) else {
                            unreachable!()
                        };
                        value.as_ref().clone()
                    }
                    Builtin::ListIndex => {
                        let ValueType::List(value) = argument(0) else {
                            unreachable!()
                        };
                        value.as_ref().clone()
                    }
                    Builtin::ListSlice => argument(0),
                    Builtin::ListLength => ValueType::Int,
                    Builtin::ListIsEmpty | Builtin::ListContains | Builtin::MapContains => {
                        ValueType::Bool
                    }
                    Builtin::ListFilter => argument(0),
                    Builtin::ListMap => {
                        let ValueType::Function(_, result) = argument(1) else {
                            unreachable!()
                        };
                        ValueType::List(result)
                    }
                    Builtin::ListIsPrefix | Builtin::ListIsStrictPrefix | Builtin::ListLexLeq => {
                        ValueType::Bool
                    }
                    Builtin::ListRemoveAt | Builtin::ListRemoveAll | Builtin::ListRotate => {
                        argument(0)
                    }
                    Builtin::ListLongestCommonPrefix => {
                        let ValueType::Set(value) = argument(0) else {
                            unreachable!()
                        };
                        value.as_ref().clone()
                    }
                    Builtin::ListToSet => {
                        let ValueType::List(value) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::Set(value)
                    }
                    Builtin::ListIndexOf => ValueType::Int,
                    Builtin::ListRotations => ValueType::Set(Arc::new(ValueType::tuple(vec![
                        ValueType::Int,
                        argument(0),
                    ]))),
                    Builtin::ListPermutations => {
                        let ValueType::Set(value) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::Set(Arc::new(ValueType::List(value)))
                    }
                    Builtin::ListBounded => {
                        let ValueType::Set(value) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::Set(Arc::new(ValueType::List(value)))
                    }
                    Builtin::ListMax | Builtin::ListMin => {
                        let ValueType::List(value) = argument(0) else {
                            unreachable!()
                        };
                        value.as_ref().clone()
                    }
                    Builtin::FoldSet => argument(2),
                    Builtin::FoldFunctionOn => argument(3),
                    Builtin::FoldFunction => argument(2),
                    Builtin::SumBy => ValueType::Int,
                    Builtin::FoldList => argument(2),
                    Builtin::MapToList => {
                        let ValueType::Map(_, value) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::List(value)
                    }
                    Builtin::BitAnd
                    | Builtin::BitXor
                    | Builtin::IntDiv
                    | Builtin::CommonPowerOfTwo => ValueType::Int,
                    Builtin::IsPowerOfTwo => ValueType::Bool,
                    Builtin::MapEmpty => {
                        let ty = self
                            .checked
                            .source_type(e)
                            .ok_or_else(|| e.span.error("empty map lost its inferred type"))?;
                        self.value_type(ty, &e.span)?
                    }
                    Builtin::MapInverse => {
                        let ValueType::Map(key, value) = argument(0) else {
                            unreachable!()
                        };
                        ValueType::Map(value, key)
                    }
                    Builtin::BagSum | Builtin::MapSumOn => ValueType::Int,
                    Builtin::ListOf if !values.is_empty() => ValueType::List(Arc::new(argument(0))),
                    Builtin::SetOf if !values.is_empty() => ValueType::Set(Arc::new(argument(0))),
                    Builtin::SetEmpty | Builtin::SetOf | Builtin::ListEmpty | Builtin::ListOf => {
                        let ty = self.checked.source_type(e).ok_or_else(|| {
                            e.span.error("empty collection lost its inferred type")
                        })?;
                        self.value_type(ty, &e.span)?
                    }
                };
                (ExprKind::Builtin(builtin, values), ty, effect)
            } else if env.contains_key(&callee_name) {
                let function = self.expr(f, env)?;
                let ValueType::Function(_, result) = self.output.expression(function).ty.clone()
                else {
                    return Err(e.span.error("expected a function value"));
                };
                let effect = values.iter().fold(
                    self.output.expression(function).effect.clone(),
                    |effect, value| effect.join(&self.output.expression(*value).effect),
                );
                (
                    ExprKind::Apply(function, values),
                    result.as_ref().clone(),
                    effect,
                )
            } else {
                let symbol = *self
                    .globals
                    .get(&callee_name)
                    .ok_or_else(|| e.span.error("unknown helper"))?;
                if self.output.symbol(symbol).kind == SymbolKind::Parameter
                    && let Some(ValueType::Function(_, result)) =
                        self.output.symbol(symbol).ty.clone()
                {
                    let function = self.add(
                        f,
                        ExprKind::Name(symbol),
                        self.output.symbol(symbol).ty.clone().unwrap(),
                        self.output.symbol(symbol).effect.clone(),
                    );
                    let effect = values.iter().fold(
                        self.output.expression(function).effect.clone(),
                        |effect, value| effect.join(&self.output.expression(*value).effect),
                    );
                    (
                        ExprKind::Apply(function, values),
                        result.as_ref().clone(),
                        effect,
                    )
                } else {
                    if self.marks[symbol.0] != 1 {
                        self.declaration(symbol)?;
                    }
                    let signature = self
                        .output
                        .symbol(symbol)
                        .signature
                        .as_ref()
                        .ok_or_else(|| e.span.error("expected function signature"))?;
                    let mut effect = Effect::at(signature.effect.base);
                    for dependency in &signature.effect.parameters {
                        if let Some(index) =
                            signature.parameters.iter().position(|p| p == dependency)
                        {
                            effect = effect.join(&self.output.expression(values[index]).effect);
                        } else {
                            effect = effect.join(&Effect::parameter(*dependency));
                        }
                    }
                    let result = self
                        .checked
                        .source_type(e)
                        .ok_or_else(|| e.span.error("function call lost its inferred type"))?;
                    (
                        ExprKind::Call(symbol, values),
                        self.value_type(result, &e.span)?,
                        effect,
                    )
                }
            }
        };
        self.finish_expression(e, kind, ty, effect)
    }

    pub(super) fn finish_expression(
        &mut self,
        e: &ast::Expr,
        kind: ExprKind,
        ty: ValueType,
        effect: Effect,
    ) -> ast::Result<ExprId> {
        let recursive = if let ExprKind::Call(symbol, arguments) = &kind
            && self.marks[symbol.0] == 1
        {
            let contract = self.output.function_contracts.get(symbol).unwrap();
            let parameter = if contract.decreases.is_some() {
                None
            } else {
                Some(
                    self.structural_parameter(*symbol, arguments)
                        .ok_or_else(|| {
                            e.span
                                .error("recursive call lost its checked structural decrease")
                        })?
                        .0,
                )
            };
            Some(RecursiveCall {
                function: *symbol,
                parameter,
                kind: if contract.decreases.is_some() {
                    None
                } else {
                    Some(self.structural_parameter(*symbol, arguments).unwrap().1)
                },
            })
        } else {
            None
        };
        let id = self.add(e, kind, ty, effect);
        if let Some(recursive) = recursive {
            self.output.recursive_calls.insert(id, recursive);
        }
        Ok(id)
    }
}
