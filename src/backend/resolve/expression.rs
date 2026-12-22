use super::*;

impl Resolver<'_> {
    pub(super) fn expr(&mut self, e: &ast::Expr, env: &Scope) -> ast::Result<ExprId> {
        crate::stack::maybe_grow(|| self.expr_inner(e, env))
    }

    pub(super) fn expr_inner(&mut self, e: &ast::Expr, env: &Scope) -> ast::Result<ExprId> {
        use ast::ExprKind as A;
        if let A::Call(callee, arguments) = &e.kind
            && let A::Name(name) = &callee.kind
            && let Some(name) = name.strip_prefix("$requires$")
        {
            let condition = self.expr(&arguments[0], env)?;
            let value = self.expr(&arguments[1], env)?;
            let function = self.globals[name];
            self.output
                .inlined_requires
                .entry(value)
                .or_default()
                .push(InlinedRequires {
                    function,
                    condition,
                    source: e.span.clone(),
                });
            return Ok(value);
        }
        if let A::Parenthesized(value) = &e.kind {
            return self.expr(value, env);
        }
        let constant = Effect::at(Level::Constant);
        let (kind, ty, effect) = match &e.kind {
            A::Int(v) => (
                ExprKind::Literal(Literal::Int(v.clone())),
                ValueType::Int,
                constant,
            ),
            A::Bool(v) => (
                ExprKind::Literal(Literal::Bool(*v)),
                ValueType::Bool,
                constant,
            ),
            A::String(v) => (
                ExprKind::Literal(Literal::String(v.clone())),
                ValueType::String,
                constant,
            ),
            A::Unreachable(text) => {
                let ty = self
                    .checked
                    .source_type(e)
                    .ok_or_else(|| e.span.error("unreachable lost its inferred type"))?;
                (
                    ExprKind::Unreachable(text.clone()),
                    self.value_type(ty, &e.span)?,
                    constant,
                )
            }
            A::Name(name) => {
                if let Some(owner_name) = self.checked.constructors.get(name) {
                    let owner = self.globals[owner_name];
                    if self.checked.records.contains_key(owner_name) {
                        (
                            ExprKind::Message {
                                constructor: name.clone(),
                                fields: vec![],
                            },
                            ValueType::Record(owner),
                            constant,
                        )
                    } else {
                        (
                            ExprKind::Literal(Literal::Enum {
                                owner,
                                variant: name.clone(),
                            }),
                            ValueType::Enum(owner),
                            constant,
                        )
                    }
                } else {
                    let id = env
                        .get(name)
                        .copied()
                        .or_else(|| self.globals.get(name).copied())
                        .ok_or_else(|| e.span.error("unknown resolved name"))?;
                    if self.output.symbol(id).kind == SymbolKind::Function {
                        self.declaration(id)?;
                        let signature = self.output.symbol(id).signature.as_ref().unwrap();
                        let ty = ValueType::function(
                            signature
                                .parameters
                                .iter()
                                .map(|parameter| self.output.symbol(*parameter).ty.clone().unwrap())
                                .collect(),
                            Arc::new(signature.result.clone()),
                        );
                        (ExprKind::Operator(id), ty, Effect::at(Level::Constant))
                    } else {
                        if id.0 < self.checked.declarations.len()
                            && self.output.symbol(id).kind != SymbolKind::State
                            && self.output.symbol(id).kind != SymbolKind::Parameter
                        {
                            self.declaration(id)?;
                        }
                        let s = self.output.symbol(id);
                        if matches!(s.kind, SymbolKind::Action | SymbolKind::Branch) {
                            return Ok(self.add(
                                e,
                                ExprKind::Call(id, vec![]),
                                ValueType::Bool,
                                Effect::at(Level::Action),
                            ));
                        }
                        (
                            ExprKind::Name(id),
                            s.ty.clone()
                                .ok_or_else(|| e.span.error("expected a value symbol"))?,
                            s.effect.clone(),
                        )
                    }
                }
            }
            A::Prime(name) => {
                let id = *self
                    .globals
                    .get(name)
                    .ok_or_else(|| e.span.error("unknown resolved primed state"))?;
                if self.output.symbol(id).kind == SymbolKind::Derived {
                    if self.in_step_invariant(&e.span) {
                        let value = self.expanded_derived(id, &e.span, &mut BTreeSet::new())?;
                        let ty = self.output.expression(value).ty.clone();
                        (ExprKind::After(value), ty, Effect::at(Level::Action))
                    } else {
                        let value = self.primed_derived(id, &e.span, &mut BTreeSet::new())?;
                        let info = self.output.expression(value).clone();
                        (info.kind, info.ty, info.effect)
                    }
                } else {
                    let symbol = self.output.symbol(id);
                    (
                        ExprKind::Prime(id),
                        symbol
                            .ty
                            .clone()
                            .ok_or_else(|| e.span.error("expected a typed state"))?,
                        Effect::at(Level::Action),
                    )
                }
            }
            A::After(value) => {
                let value = self.expr(value, env)?;
                let info = self.output.expression(value);
                (
                    ExprKind::After(value),
                    info.ty.clone(),
                    Effect::at(Level::Action),
                )
            }
            A::Unary(op, a) => {
                let a = self.expr(a, env)?;
                let info = self.output.expression(a);
                (
                    ExprKind::Unary(if op == "!" { Unary::Not } else { Unary::Neg }, a),
                    info.ty.clone(),
                    info.effect.clone(),
                )
            }
            A::Binary(op, a, b) => {
                let a = self.expr(a, env)?;
                let b = self.expr(b, env)?;
                let left = self.output.expression(a);
                let right = self.output.expression(b);
                let effect = left.effect.clone().join(&right.effect);
                let collection = match op.as_str() {
                    "+" if matches!(left.ty, ValueType::List(_)) => Some(Builtin::ListConcat),
                    "union" => Some(Builtin::SetUnion),
                    "intersect" => Some(Builtin::SetIntersect),
                    "-" if matches!(left.ty, ValueType::Set(_)) => Some(Builtin::SetDifference),
                    "subseteq" => Some(Builtin::SetIsSubset),
                    "in" | "notin" => Some(match right.ty {
                        ValueType::Set(_) => Builtin::SetContains,
                        ValueType::List(_) => Builtin::ListContains,
                        ValueType::Map(_, _) => Builtin::MapContains,
                        _ => unreachable!("checked membership selector"),
                    }),
                    _ => None,
                };
                if let Some(builtin) = collection {
                    let ty = match builtin {
                        Builtin::SetIsSubset
                        | Builtin::SetContains
                        | Builtin::ListContains
                        | Builtin::MapContains => ValueType::Bool,
                        _ => left.ty.clone(),
                    };
                    let arguments = if matches!(op.as_str(), "in" | "notin") {
                        vec![b, a]
                    } else {
                        vec![a, b]
                    };
                    let membership =
                        self.add(e, ExprKind::Builtin(builtin, arguments), ty, effect.clone());
                    if op == "notin" {
                        return Ok(self.add(
                            e,
                            ExprKind::Unary(Unary::Not, membership),
                            ValueType::Bool,
                            effect,
                        ));
                    }
                    return Ok(membership);
                }
                let op = match op.as_str() {
                    "+" => Binary::Add,
                    "-" => Binary::Sub,
                    "*" => Binary::Mul,
                    "//" => Binary::Div,
                    "%" => Binary::Mod,
                    "^" => Binary::Pow,
                    "<" => Binary::Less,
                    ">" => Binary::Greater,
                    "<=" => Binary::LessEqual,
                    ">=" => Binary::GreaterEqual,
                    "==" => Binary::Equal,
                    "!=" => Binary::NotEqual,
                    "<=>" => Binary::Equivalent,
                    "&&" => Binary::And,
                    "||" => Binary::Or,
                    "=>" => Binary::Implies,
                    ".." => Binary::Range,
                    _ => {
                        return Err(e
                            .span
                            .error("unsupported trace operator outside the recognized spec"));
                    }
                };
                let ty = match op {
                    Binary::Add
                    | Binary::Sub
                    | Binary::Mul
                    | Binary::Div
                    | Binary::Mod
                    | Binary::Pow => ValueType::Int,
                    Binary::Range => ValueType::Set(Arc::new(ValueType::Int)),
                    _ => ValueType::Bool,
                };
                (ExprKind::Binary(op, a, b), ty, effect)
            }
            A::Temporal(op, b) => {
                let body = self.block(b, env)?;
                (
                    ExprKind::Unary(
                        if op == "always" {
                            Unary::Always
                        } else {
                            Unary::Eventually
                        },
                        body,
                    ),
                    ValueType::Bool,
                    Effect::at(Level::Temporal),
                )
            }
            A::Tuple(values) => {
                let values = values
                    .iter()
                    .map(|value| self.expr(value, env))
                    .collect::<ast::Result<Vec<_>>>()?;
                let ty = ValueType::tuple(
                    values
                        .iter()
                        .map(|value| self.output.expression(*value).ty.clone())
                        .collect(),
                );
                let effect = values.iter().fold(constant, |effect, value| {
                    effect.join(&self.output.expression(*value).effect)
                });
                (ExprKind::Tuple(values), ty, effect)
            }
            A::Index(map, key) => {
                let map = self.expr(map, env)?;
                let key = self.expr(key, env)?;
                let m = self.output.expression(map);
                let k = self.output.expression(key);
                let effect = m.effect.clone().join(&k.effect);
                match &m.ty {
                    ValueType::Map(_, ty) => (ExprKind::Index(map, key), (**ty).clone(), effect),
                    ValueType::List(value) => (
                        ExprKind::Builtin(Builtin::ListIndex, vec![map, key]),
                        value.as_ref().clone(),
                        effect,
                    ),
                    _ => return Err(e.span.error("expected typed map or list lookup")),
                }
            }
            A::Position(tuple, position) => {
                let tuple = self.expr(tuple, env)?;
                let info = self.output.expression(tuple);
                let ValueType::Tuple(values) = &info.ty else {
                    return Err(e.span.error("expected typed tuple position"));
                };
                (
                    ExprKind::Position(tuple, *position),
                    values[*position].clone(),
                    info.effect.clone(),
                )
            }
            A::Slice(list, start, stop) => {
                let list = self.expr(list, env)?;
                let info = self.output.expression(list).clone();
                let ValueType::List(_) = info.ty else {
                    return Err(e.span.error("expected typed list slice"));
                };
                let start = if let Some(start) = start {
                    self.expr(start, env)?
                } else {
                    self.output.expressions.push(Expression {
                        kind: ExprKind::Literal(Literal::Int("0".into())),
                        ty: ValueType::Int,
                        effect: Effect::at(Level::Constant),
                        origin: e.span.clone(),
                    });
                    ExprId(self.output.expressions.len() - 1)
                };
                let stop = if let Some(stop) = stop {
                    self.expr(stop, env)?
                } else {
                    self.output.expressions.push(Expression {
                        kind: ExprKind::Builtin(Builtin::ListLength, vec![list]),
                        ty: ValueType::Int,
                        effect: info.effect.clone(),
                        origin: e.span.clone(),
                    });
                    ExprId(self.output.expressions.len() - 1)
                };
                let effect = info
                    .effect
                    .clone()
                    .join(&self.output.expression(start).effect)
                    .join(&self.output.expression(stop).effect);
                (
                    ExprKind::Builtin(Builtin::ListSlice, vec![list, start, stop]),
                    info.ty,
                    effect,
                )
            }
            A::Member(record, field) => {
                let record = self.expr(record, env)?;
                let info = self.output.expression(record);
                let ty = self
                    .checked
                    .source_type(e)
                    .ok_or_else(|| e.span.error("record field lost its inferred type"))?;
                let resolved = self.checked.resolved_builtin(e);
                let kind = match resolved {
                    Some("set.size") => ExprKind::Builtin(Builtin::SetSize, vec![record]),
                    Some("list.length") => ExprKind::Builtin(Builtin::ListLength, vec![record]),
                    Some("map.size") => ExprKind::Builtin(Builtin::MapSize, vec![record]),
                    Some("map.keys") => ExprKind::Builtin(Builtin::MapKeys, vec![record]),
                    Some("set.subsets") => ExprKind::Builtin(Builtin::SetSubsets, vec![record]),
                    Some(other) => {
                        return Err(e.span.error(format!("unsupported resolved member {other}")));
                    }
                    None => ExprKind::Field(record, field.clone()),
                };
                (kind, self.value_type(ty, &e.span)?, info.effect.clone())
            }
            A::Record {
                constructor,
                copy,
                fields,
            } => {
                let owner_name = &self.checked.constructors[constructor];
                let owner = self.globals[owner_name];
                let mut effect = constant;
                let mut resolved = BTreeMap::new();
                for (name, value, _) in fields {
                    let value = self.expr(value, env)?;
                    effect = effect.join(&self.output.expression(value).effect);
                    resolved.insert(name.clone(), value);
                }
                let record = &self.checked.records[owner_name];
                let constructor_fields = record
                    .constructor_fields(constructor)
                    .expect("checked constructor fields");
                let ordered = constructor_fields
                    .iter()
                    .filter_map(|(name, _)| {
                        resolved.remove(name).map(|value| (name.clone(), value))
                    })
                    .collect::<Vec<_>>();
                if let Some(copy) = copy {
                    let source = self.expr(copy, env)?;
                    effect = effect.join(&self.output.expression(source).effect);
                    (
                        ExprKind::RecordUpdate {
                            source,
                            fields: ordered,
                        },
                        ValueType::Record(owner),
                        effect,
                    )
                } else if record.is_message() {
                    (
                        ExprKind::Message {
                            constructor: constructor.clone(),
                            fields: ordered,
                        },
                        ValueType::Record(owner),
                        effect,
                    )
                } else {
                    (ExprKind::Record(ordered), ValueType::Record(owner), effect)
                }
            }
            A::MapLiteral { spread, entries } => {
                let mut effect = constant;
                let mut resolved = Vec::new();
                for (index, (key, value)) in entries.iter().enumerate() {
                    let key = self.map_key(&e.span, index, key, env)?;
                    let value = self.expr(value, env)?;
                    effect = effect
                        .join(&self.output.expression(key).effect)
                        .join(&self.output.expression(value).effect);
                    resolved.push((key, value));
                }
                let ty = self
                    .checked
                    .source_type(e)
                    .ok_or_else(|| e.span.error("map literal lost its inferred type"))?;
                let ty = self.value_type(ty, &e.span)?;
                if let Some(source) = spread {
                    let fixed = matches!(&source.kind,A::Name(name) if self.checked.declarations.iter().any(|declaration| declaration.name==*name && matches!(declaration.kind,ast::DeclKind::State{domain:Some(_),..})));
                    let source = self.expr(source, env)?;
                    effect = effect.join(&self.output.expression(source).effect);
                    (
                        ExprKind::MapUpdate {
                            source,
                            entries: resolved,
                            fixed,
                        },
                        ty,
                        effect,
                    )
                } else {
                    (ExprKind::MapLiteral(resolved), ty, effect)
                }
            }
            A::Quant {
                binder,
                domain,
                value,
                temporal: false,
                ..
            } => {
                let mut domain = self.expr(domain, env)?;
                let mut d = self.output.expression(domain).clone();
                if let ValueType::List(element) = d.ty.clone() {
                    domain = self.add_at(
                        &e.span,
                        ExprKind::Builtin(Builtin::ListToSet, vec![domain]),
                        ValueType::Set(element),
                        d.effect.clone(),
                    );
                    d = self.output.expression(domain).clone();
                }
                let ValueType::Set(key) = d.ty else {
                    return Err(e.span.error("expected finite set or list domain"));
                };
                let binder_id = self.local(binder, key.as_ref().clone(), false, &e.span);
                let mut inner = env.clone();
                inner.insert(binder.clone(), binder_id);
                let value = self.block(value, &inner)?;
                let v = self.output.expression(value);
                let effect = d.effect.join(&v.effect);
                let A::Quant { universal, .. } = e.kind else {
                    unreachable!()
                };
                (
                    ExprKind::Quant {
                        universal,
                        binder: binder_id,
                        domain,
                        value,
                    },
                    ValueType::Bool,
                    effect,
                )
            }
            A::Map { binders, value } => {
                let (binders, inner, keys, effect) =
                    self.comprehension_binders(binders, env, &e.span)?;
                let value = self.block(value, &inner)?;
                let v = self.output.expression(value);
                let effect = effect.join(&v.effect);
                let key = if keys.len() == 1 {
                    keys[0].clone()
                } else {
                    ValueType::tuple(keys)
                };
                (
                    ExprKind::Map { binders, value },
                    ValueType::Map(Arc::new(key), Arc::new(v.ty.clone())),
                    effect,
                )
            }
            A::SetFilter { binders, predicate } => {
                let (binders, inner, keys, effect) =
                    self.comprehension_binders(binders, env, &e.span)?;
                let predicate = self.block(predicate, &inner)?;
                let p = self.output.expression(predicate);
                let effect = effect.join(&p.effect);
                let key = if keys.len() == 1 {
                    keys[0].clone()
                } else {
                    ValueType::tuple(keys)
                };
                (
                    ExprKind::SetFilter { binders, predicate },
                    ValueType::Set(Arc::new(key)),
                    effect,
                )
            }
            A::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut inner = env.clone();
                let mut resolved = vec![];
                let mut effect = constant;
                for ast::Binder {
                    name,
                    pattern,
                    domain,
                    ..
                } in binders
                {
                    debug_assert!(
                        pattern.is_none(),
                        "set image pattern survived normalization"
                    );
                    let domain = self.expr(domain, &inner)?;
                    let d = self.output.expression(domain).clone();
                    let ValueType::Set(key) = d.ty else {
                        return Err(e.span.error("expected finite set domain"));
                    };
                    let binder_id = self.local(name, key.as_ref().clone(), false, &e.span);
                    inner.insert(name.clone(), binder_id);
                    effect = effect.join(&d.effect);
                    resolved.push((binder_id, domain));
                }
                let predicate = predicate
                    .as_ref()
                    .map(|predicate| self.block(predicate, &inner))
                    .transpose()?;
                if let Some(predicate) = predicate {
                    effect = effect.join(&self.output.expression(predicate).effect);
                }
                let value = self.expr(value, &inner)?;
                let v = self.output.expression(value);
                effect = effect.join(&v.effect);
                (
                    ExprKind::SetMap {
                        binders: resolved,
                        value,
                        predicate,
                    },
                    ValueType::Set(Arc::new(v.ty.clone())),
                    effect,
                )
            }
            A::ListFilter { binders, predicate } => {
                return self.list_comprehension(e, binders, None, Some(predicate), env);
            }
            A::ListMap {
                binders,
                value,
                predicate,
            } => {
                return self.list_comprehension(e, binders, Some(value), predicate.as_deref(), env);
            }
            A::Case(..) => self.case_expression(e, env)?,
            A::Call(..) => return self.call_expression(e, env, constant),
            A::Lambda(parameters, result, body) => {
                return self.lambda(e, parameters, result.as_ref(), body, env);
            }
            _ => {
                return Err(e.span.error(
                    "unsupported trace or field expression outside the recognized spec pattern",
                ));
            }
        };
        self.finish_expression(e, kind, ty, effect)
    }
}
