use super::*;

impl Checker<'_> {
    pub(super) fn builtin(
        &mut self,
        name: &str,
        args: &[Expr],
        env: &Env,
        temporal: bool,
        span: &Span,
        callee_span: &Span,
    ) -> Result<Option<Ty>> {
        if let Some(quantifier) = match name {
            "$all_values" => Some("all"),
            "$any_values" => Some("any"),
            "all" if args.len() == 1 => Some("all"),
            "any" if args.len() == 1 => Some("any"),
            _ => None,
        } {
            if args.len() != 1 {
                return Err(span.error(format!("wrong argument count for {quantifier}")));
            }
            let collection = self.expr(&args[0], env, temporal)?;
            let boolean = self.scalar(Type::Bool);
            let kind = match self.model.types.get(collection).clone() {
                Type::Set(element) => {
                    self.model.types.unify_found_first(element, boolean, span)?;
                    "set"
                }
                Type::List(element) => {
                    self.model.types.unify_found_first(element, boolean, span)?;
                    "list"
                }
                Type::Var => {
                    return Err(span.error(format!(
                        "{quantifier} needs a Set(Bool) or List(Bool); give this value a collection type"
                    )));
                }
                _ => {
                    return Err(span.error(format!(
                        "{quantifier} needs a Set(Bool) or List(Bool); this value is {}",
                        self.model.types.show(collection)
                    )));
                }
            };
            let resolved = format!("{quantifier}.values.{kind}");
            self.model.resolved_builtins.insert(span.clone(), resolved);
            return Ok(Some(boolean));
        }
        let collection_extreme = matches!(name, "min" | "max") && args.len() == 1;
        if unprefixed_kinds(name).is_some()
            && (!matches!(name, "min" | "max") || collection_extreme)
        {
            if args.is_empty() {
                return Err(span.error(format!("wrong argument count for {name}")));
            }
            let ts = args
                .iter()
                .map(|e| self.expr(e, env, temporal))
                .collect::<Result<Vec<_>>>()?;
            match unprefixed_builtin(name, self.model.types.get(ts[0])) {
                Some(full) => {
                    if builtin_arity(full).is_some_and(|arity| arity != ts.len()) {
                        return Err(span.error(format!("wrong argument count for {name}")));
                    }
                    let out = if let Some(helper) = crate::modules::option_helper(full) {
                        let (function_type, result) = self.authored_call(
                            helper,
                            &args.iter().collect::<Vec<_>>(),
                            &ts,
                            span,
                        )?;
                        self.model
                            .source_types
                            .insert(callee_span.clone(), function_type);
                        self.model
                            .resolved_calls
                            .insert(span.clone(), helper.into());
                        result
                    } else {
                        let result = self.builtin_types(full, &ts, span)?;
                        self.model
                            .resolved_builtins
                            .insert(span.clone(), full.into());
                        result
                    };
                    return Ok(Some(out));
                }
                None if matches!(self.model.types.get(ts[0]), Type::Var) => {
                    let result = self.model.types.fresh();
                    let selector = ts[0];
                    self.deferred.push(Deferred {
                        kind: DeferredKind::Call {
                            name: name.into(),
                            arguments: args.to_vec(),
                            actuals: ts,
                            callee_span: callee_span.clone(),
                        },
                        selector,
                        result,
                        selector_name: expression_label(&args[0]),
                        span: span.clone(),
                    });
                    return Ok(Some(result));
                }
                None => {
                    return Err(span.error(wrong_selector_message(
                        name,
                        &expression_label(&args[0]),
                        &self.model.types.show(ts[0]),
                    )));
                }
            }
        }
        let arity = match name {
            "all"
            | "any"
            | "set.range"
            | "int.div"
            | "int.mod"
            | "int.pow"
            | "min"
            | "max"
            | "set.contains"
            | "set.insert"
            | "set.union"
            | "set.intersect"
            | "set.difference"
            | "set.remove"
            | "set.is_subset"
            | "set.filter"
            | "set.map"
            | "map.from_keys"
            | "map.sum_on"
            | "list.append"
            | "list.concat"
            | "list.contains"
            | "list.filter"
            | "list.map"
            | "list.is_prefix"
            | "list.is_strict_prefix"
            | "list.remove_at"
            | "list.remove_all"
            | "list.index_of"
            | "list.rotate"
            | "list.lex_leq"
            | "list.bounded" => Some(2),
            "map.insert" => Some(3),
            "int.abs"
            | "map.keys"
            | "map.size"
            | "set.is_empty"
            | "set.size"
            | "set.subsets"
            | "set.pick"
            | "list.first"
            | "list.rest"
            | "list.length"
            | "list.is_empty"
            | "list.longest_common_prefix"
            | "list.to_set"
            | "list.rotations"
            | "list.permutations"
            | "set.to_list"
            | "set.max"
            | "set.min"
            | "list.max"
            | "list.min" => Some(1),
            "set.empty" | "list.empty" => Some(0),
            "set.of" | "list.of" => None,
            _ => return Ok(None),
        };
        if arity.is_some_and(|n| args.len() != n) {
            return Err(span.error(format!("wrong argument count for {name}")));
        }
        if name == "map.insert"
            && let ExprKind::Name(state) = &args[0].kind
            && self.indices.get(state).is_some_and(|index| {
                matches!(
                    self.declarations[*index].kind,
                    DeclKind::State {
                        domain: Some(_),
                        ..
                    }
                )
            })
        {
            return Err(args[0].span.error(format!(
                "{state} has a fixed key set; write one key with {state}[k] = v"
            )));
        }
        let ts = args
            .iter()
            .map(|e| self.expr(e, env, temporal))
            .collect::<Result<Vec<_>>>()?;
        Ok(Some(self.builtin_types(name, &ts, span)?))
    }

    pub(super) fn builtin_types(&mut self, name: &str, ts: &[Ty], span: &Span) -> Result<Ty> {
        let k = self.model.types.fresh();
        let v = self.model.types.fresh();
        let out = match name {
            "all" | "any" => {
                self.want(ts[0], Type::Set(k), span)?;
                let b = self.scalar(Type::Bool);
                self.want(ts[1], Type::Function(vec![k], b), span)?;
                b
            }
            "set.range" | "int.div" | "int.mod" | "int.pow" | "min" | "max" => {
                for t in ts {
                    self.want(*t, Type::Int, span)?;
                }
                if name == "set.range" {
                    self.scalar(Type::Set(ts[0]))
                } else {
                    ts[0]
                }
            }
            "int.abs" => {
                self.want(ts[0], Type::Int, span)?;
                ts[0]
            }
            "map.from_keys" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.want(ts[1], Type::Function(vec![k], v), span)?;
                if self.model.types.contains_function(k) || self.model.types.contains_function(v) {
                    return Err(span.error("function values cannot be stored in a map"));
                }
                self.scalar(Type::Map(k, v))
            }
            "map.insert" => {
                self.apply_type(ts[0], Type::Map(ts[1], ts[2]), span)?;
                ts[0]
            }
            "map.sum_on" => {
                let integer = self.scalar(Type::Int);
                self.want(ts[0], Type::Map(k, integer), span)?;
                self.want(ts[1], Type::Set(k), span)?;
                integer
            }
            "map.keys" => {
                self.want(ts[0], Type::Map(k, v), span)?;
                self.scalar(Type::Set(k))
            }
            "map.size" => {
                self.want(ts[0], Type::Map(k, v), span)?;
                self.scalar(Type::Int)
            }
            "set.empty" => self.scalar(Type::Set(k)),
            "set.of" => {
                for t in ts {
                    self.model.types.unify(k, *t, span)?;
                }
                if self.model.types.contains_function(k) {
                    return Err(span.error("function values cannot be stored in a set"));
                }
                self.scalar(Type::Set(k))
            }
            "set.insert" | "set.contains" => {
                self.apply_type(ts[0], Type::Set(ts[1]), span)?;
                if name == "set.insert" {
                    ts[0]
                } else {
                    self.scalar(Type::Bool)
                }
            }
            "set.is_empty" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.scalar(Type::Bool)
            }
            "set.union" | "set.intersect" | "set.difference" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.want(ts[1], Type::Set(k), span)?;
                ts[0]
            }
            "set.remove" => {
                self.apply_type(ts[0], Type::Set(ts[1]), span)?;
                ts[0]
            }
            "set.is_subset" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.want(ts[1], Type::Set(k), span)?;
                self.scalar(Type::Bool)
            }
            "set.filter" => {
                self.want(ts[0], Type::Set(k), span)?;
                let b = self.scalar(Type::Bool);
                self.want(ts[1], Type::Function(vec![k], b), span)?;
                ts[0]
            }
            "set.map" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.want(ts[1], Type::Function(vec![k], v), span)?;
                if self.model.types.contains_function(v) {
                    return Err(span.error("function values cannot be stored in a set"));
                }
                self.scalar(Type::Set(v))
            }
            "list.filter" => {
                self.want(ts[0], Type::List(k), span)?;
                let b = self.scalar(Type::Bool);
                self.want(ts[1], Type::Function(vec![k], b), span)?;
                ts[0]
            }
            "list.map" => {
                self.want(ts[0], Type::List(k), span)?;
                self.want(ts[1], Type::Function(vec![k], v), span)?;
                self.scalar(Type::List(v))
            }
            "set.size" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.scalar(Type::Int)
            }
            "set.subsets" => {
                self.want(ts[0], Type::Set(k), span)?;
                let inner = self.scalar(Type::Set(k));
                self.scalar(Type::Set(inner))
            }
            "set.pick" => {
                self.want(ts[0], Type::Set(k), span)?;
                k
            }
            "list.empty" => self.scalar(Type::List(k)),
            "list.of" => {
                for t in ts {
                    self.model.types.unify(k, *t, span)?;
                }
                self.scalar(Type::List(k))
            }
            "list.append" => {
                self.apply_type(ts[0], Type::List(ts[1]), span)?;
                ts[0]
            }
            "list.concat" => {
                self.want(ts[0], Type::List(k), span)?;
                self.want(ts[1], Type::List(k), span)?;
                ts[0]
            }
            "list.first" => {
                self.want(ts[0], Type::List(k), span)?;
                k
            }
            "list.rest" => {
                self.want(ts[0], Type::List(k), span)?;
                ts[0]
            }
            "list.length" => {
                self.want(ts[0], Type::List(k), span)?;
                self.scalar(Type::Int)
            }
            "list.is_empty" => {
                self.want(ts[0], Type::List(k), span)?;
                self.scalar(Type::Bool)
            }
            "list.contains" => {
                self.apply_type(ts[0], Type::List(ts[1]), span)?;
                self.scalar(Type::Bool)
            }
            "list.is_prefix" | "list.is_strict_prefix" => {
                self.want(ts[0], Type::List(k), span)?;
                self.want(ts[1], Type::List(k), span)?;
                self.scalar(Type::Bool)
            }
            "list.remove_at" => {
                self.want(ts[0], Type::List(k), span)?;
                self.want(ts[1], Type::Int, span)?;
                ts[0]
            }
            "list.remove_all" => {
                self.apply_type(ts[0], Type::List(ts[1]), span)?;
                ts[0]
            }
            "list.longest_common_prefix" => {
                let list = self.scalar(Type::List(k));
                self.want(ts[0], Type::Set(list), span)?;
                list
            }
            "list.to_set" => {
                self.want(ts[0], Type::List(k), span)?;
                self.scalar(Type::Set(k))
            }
            "list.index_of" => {
                self.apply_type(ts[0], Type::List(ts[1]), span)?;
                self.scalar(Type::Int)
            }
            "list.rotate" => {
                self.want(ts[0], Type::List(k), span)?;
                self.want(ts[1], Type::Int, span)?;
                ts[0]
            }
            "list.rotations" => {
                self.want(ts[0], Type::List(k), span)?;
                let integer = self.scalar(Type::Int);
                let pair = self.scalar(Type::Tuple(vec![integer, ts[0]]));
                self.scalar(Type::Set(pair))
            }
            "list.lex_leq" => {
                let integer = self.scalar(Type::Int);
                self.want(ts[0], Type::List(integer), span)?;
                self.want(ts[1], Type::List(integer), span)?;
                self.scalar(Type::Bool)
            }
            "list.permutations" => {
                self.want(ts[0], Type::Set(k), span)?;
                let list = self.scalar(Type::List(k));
                self.scalar(Type::Set(list))
            }
            "list.bounded" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.want(ts[1], Type::Int, span)?;
                let list = self.scalar(Type::List(k));
                self.scalar(Type::Set(list))
            }
            "set.to_list" | "set.max" | "set.min" => {
                self.want(ts[0], Type::Set(k), span)?;
                self.require_value_order(name, k, span)?;
                if name == "set.to_list" {
                    self.scalar(Type::List(k))
                } else {
                    k
                }
            }
            "list.max" | "list.min" => {
                self.want(ts[0], Type::List(k), span)?;
                self.require_value_order(name, k, span)?;
                k
            }
            _ => unreachable!(),
        };
        Ok(out)
    }

    pub(super) fn unordered_value_type(&mut self, ty: Ty, path: &mut Vec<String>) -> Option<Ty> {
        match self.model.types.get(ty).clone() {
            Type::Int | Type::Bool | Type::Enum(_) => None,
            Type::Record(owner) if path.contains(&owner) => Some(ty),
            Type::Record(owner) => {
                let record = self.model.records[&owner].clone();
                if record.is_message() {
                    return Some(ty);
                }
                path.push(owner);
                let found = record
                    .fields
                    .iter()
                    .find_map(|(_, field)| self.unordered_value_type(*field, path));
                path.pop();
                found
            }
            Type::Parameterized(owner, arguments) => {
                let record = self.record_for_arguments(&owner, &arguments);
                if record.is_message() {
                    return Some(ty);
                }
                record
                    .fields
                    .iter()
                    .find_map(|(_, field)| self.unordered_value_type(*field, path))
            }
            Type::Tuple(values) => values
                .iter()
                .find_map(|value| self.unordered_value_type(*value, path)),
            Type::Var
            | Type::Generic(_)
            | Type::String
            | Type::Set(_)
            | Type::List(_)
            | Type::Map(_, _)
            | Type::Function(_, _) => Some(ty),
            Type::Link(_) => unreachable!("type lookup follows links"),
        }
    }

    pub(super) fn require_value_order(&mut self, name: &str, ty: Ty, span: &Span) -> Result<()> {
        if matches!(self.model.types.get(ty), Type::Var) {
            self.ordered_types
                .push((name.to_string(), ty, span.clone()));
            return Ok(());
        }
        let Some(unordered) = self.unordered_value_type(ty, &mut Vec::new()) else {
            return Ok(());
        };
        let reason = if self
            .recursive_record(unordered, &mut Vec::new(), &mut BTreeSet::new())
            .is_some()
        {
            "a record that contains itself has none"
        } else {
            "numbers, Bool, enums, and records and tuples of them have one"
        };
        Err(span.error(format!(
            "{name} needs an order on {}, which is not defined yet; {reason}",
            self.model.types.show(unordered)
        )))
    }
}

#[cfg(test)]
#[path = "string_builtin_tests.rs"]
mod string_builtin_tests;
