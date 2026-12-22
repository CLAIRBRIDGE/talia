use super::*;

#[derive(Clone, Copy)]
enum Operation {
    DyadicAdd,
    DyadicHalf,
    DyadicIs,
    DyadicSum,
    BitAnd,
    BitXor,
    Range,
    Injective,
    Sum,
    SumOn,
}

pub(super) struct Function {
    symbol: SymbolId,
    operation: Operation,
    record: Option<(SymbolId, usize, usize)>,
    arithmetic: Vec<(Binary, Span)>,
    division: Option<Span>,
    maximum: Option<Span>,
    body_source: Span,
    add: Option<SymbolId>,
}

pub(super) fn functions(model: &core::Model) -> Vec<Option<Arc<Function>>> {
    let mut output = vec![None; model.symbols.len()];
    let find = |name: &str| {
        model
            .symbols
            .iter()
            .position(|s| s.source_name == name)
            .map(SymbolId)
    };
    for definition in &model.definitions {
        let DefinitionKind::Function { parameters, body } = &definition.kind else {
            continue;
        };
        let symbol = definition.symbol;
        let operation = match model.symbol(symbol).source_name.as_str() {
            "talia__dyadic__add" => Operation::DyadicAdd,
            "talia__dyadic__half" => Operation::DyadicHalf,
            "talia__dyadic__is_dyadic" => Operation::DyadicIs,
            "talia__dyadic__sum" => Operation::DyadicSum,
            "talia__bits__and" => Operation::BitAnd,
            "talia__bits__xor" => Operation::BitXor,
            "talia__functions__range" => Operation::Range,
            "talia__functions__is_injective" => Operation::Injective,
            "talia__functions__sum" => Operation::Sum,
            "talia__functions__sum_on" => Operation::SumOn,
            _ => continue,
        };
        let signature = model.symbol(symbol).signature.as_ref().unwrap();
        let record_type = if matches!(operation, Operation::DyadicIs) {
            model.symbol(parameters[0]).ty.as_ref().unwrap()
        } else {
            &signature.result
        };
        let record = if let ValueType::Record(owner) = record_type {
            let record = &model.records[owner];
            let mut names: Vec<_> = record.fields.iter().map(|(n, _)| n.as_str()).collect();
            names.sort();
            Some((
                *owner,
                names.iter().position(|n| *n == "num").unwrap(),
                names.iter().position(|n| *n == "den").unwrap(),
            ))
        } else {
            None
        };
        let mut function = Function {
            symbol,
            operation,
            record,
            arithmetic: vec![],
            division: None,
            maximum: None,
            body_source: model.expression(*body).origin.clone(),
            add: match operation {
                Operation::DyadicSum => find("talia__dyadic__add"),
                Operation::Sum | Operation::SumOn => find("talia__functions__add_int"),
                _ => None,
            },
        };
        collect_spans(model, *body, &mut BTreeSet::new(), &mut function);
        function
            .arithmetic
            .sort_by_key(|(op, s)| (s.line, s.column, *op == Binary::Mul));
        function
            .arithmetic
            .dedup_by(|(a, x), (b, y)| a == b && x.line == y.line && x.column == y.column);
        output[symbol.0] = Some(Arc::new(function));
    }
    output
}

fn collect_spans(model: &core::Model, id: ExprId, seen: &mut BTreeSet<ExprId>, f: &mut Function) {
    if !seen.insert(id) {
        return;
    }
    let expression = model.expression(id);
    let mut children = Vec::new();
    match &expression.kind {
        ExprKind::Binary(op, left, right) => {
            if matches!(op, Binary::Add | Binary::Mul) {
                f.arithmetic.push((*op, expression.origin.clone()));
            }
            children.extend([*left, *right]);
        }
        ExprKind::Builtin(op, arguments) => {
            if *op == Builtin::Max {
                f.maximum = Some(expression.origin.clone());
            }
            if *op == Builtin::IntDiv {
                f.division = Some(expression.origin.clone());
            }
            children.extend(arguments);
        }
        ExprKind::Call(_, arguments) => children.extend(arguments),
        ExprKind::Field(value, _) => children.push(*value),
        ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
            children.extend(fields.iter().map(|(_, id)| *id))
        }
        _ => {}
    }
    for child in children {
        collect_spans(model, child, seen, f);
    }
}

impl Function {
    fn parts(&self, value: Value<'_>) -> (i64, i64) {
        let Value::Record(_, fields) = value else {
            unreachable!("library rational is a record")
        };
        let (_, num, den) = self.record.unwrap();
        let (Value::Int(num), Value::Int(den)) = (fields[num], fields[den]) else {
            unreachable!("integer rational fields")
        };
        (num, den)
    }

    fn rational<'a>(&self, e: &Explorer<'a>, num: i64, den: i64) -> Value<'a> {
        let (owner, num_index, den_index) = self.record.unwrap();
        let mut fields = [Value::Int(0); 2];
        fields[num_index] = Value::Int(num);
        fields[den_index] = Value::Int(den);
        Value::Record(owner, e.arena.values_from_slice(&fields))
    }

    fn arithmetic_span(&self, operation: Binary, index: usize) -> &Span {
        &self
            .arithmetic
            .iter()
            .filter(|(op, _)| *op == operation)
            .nth(index)
            .expect("library arithmetic has its original source span")
            .1
    }

    fn checked(
        &self,
        e: &Explorer<'_>,
        value: Option<i64>,
        source: &Span,
        record: bool,
    ) -> Result<i64, RuntimeError> {
        let value = value.ok_or_else(|| RuntimeError {
            stop: None,
            message: NATIVE_INTEGER_LIMIT.into(),
            source: source.clone(),
        })?;
        if record {
            e.integer_range.record(value, source);
        }
        Ok(value)
    }

    fn add(
        &self,
        e: &Explorer<'_>,
        left: (i64, i64),
        right: (i64, i64),
    ) -> Result<(i64, i64), RuntimeError> {
        let den = left.1.max(right.1);
        e.integer_range.record(den, self.maximum.as_ref().unwrap());
        let division = self.division.as_ref().unwrap();
        let lscale = self.checked(e, den.checked_div(left.1), division, false)?;
        let left = self.checked(
            e,
            left.0.checked_mul(lscale),
            self.arithmetic_span(Binary::Mul, 0),
            true,
        )?;
        let rscale = self.checked(e, den.checked_div(right.1), division, false)?;
        let right = self.checked(
            e,
            right.0.checked_mul(rscale),
            self.arithmetic_span(Binary::Mul, 1),
            true,
        )?;
        let num = self.checked(
            e,
            left.checked_add(right),
            self.arithmetic_span(Binary::Add, 0),
            true,
        )?;
        Ok(reduce(num, den))
    }

    pub(super) fn run<'a>(
        &self,
        e: &Explorer<'a>,
        values: &[Value<'a>],
        cache: &mut EvalCache<'a>,
        source: &Span,
    ) -> Result<Value<'a>, RuntimeError> {
        use Operation::*;
        match self.operation {
            DyadicIs => Ok(Value::Bool(is_dyadic(self.parts(values[0]).1))),
            DyadicAdd | DyadicHalf => {
                let left = self.parts(values[0]);
                let right = matches!(self.operation, DyadicAdd).then(|| self.parts(values[1]));
                if !is_dyadic(left.1) || right.is_some_and(|v| !is_dyadic(v.1)) {
                    return Err(e.requires_error(self.symbol, source));
                }
                let (num, den) = if let Some(right) = right {
                    self.add(e, left, right)?
                } else {
                    let den = self.checked(
                        e,
                        left.1.checked_mul(2),
                        self.arithmetic_span(Binary::Mul, 0),
                        true,
                    )?;
                    reduce(left.0, den)
                };
                if (num, den) == left {
                    Ok(values[0])
                } else if right == Some((num, den)) {
                    Ok(values[1])
                } else {
                    Ok(self.rational(e, num, den))
                }
            }
            DyadicSum => {
                let map = e.map_value(&values[0], source)?;
                if map.values().any(|v| !is_dyadic(self.parts(*v).1)) {
                    return Err(e.requires_error(self.symbol, source));
                }
                let mut keys: Vec<_> = map.keys().copied().collect();
                keys.sort_by_cached_key(|v| e.order_key(*v, &mut cache.ordering));
                let add = e.library_functions[self.add.unwrap().0].as_ref().unwrap();
                let mut result = (0, 1);
                for key in keys {
                    e.poll_work()?;
                    result = add.add(e, result, self.parts(map[&key]))?;
                }
                Ok(self.rational(e, result.0, result.1))
            }
            BitAnd | BitXor => {
                let (Value::Int(left), Value::Int(right)) = (values[0], values[1]) else {
                    unreachable!("integer bit arguments")
                };
                if left < 0 || right < 0 {
                    return Err(e.requires_error(self.symbol, source));
                }
                Ok(Value::Int(if matches!(self.operation, BitAnd) {
                    left & right
                } else {
                    left ^ right
                }))
            }
            Range => {
                let map = e.map_value(&values[0], source)?;
                Ok(Value::Set(map.values().copied().collect_set(e.arena)))
            }
            Injective => {
                let map = e.map_value(&values[0], source)?;
                let mut seen = HashSet::default();
                Ok(Value::Bool(map.values().all(|v| seen.insert(*v))))
            }
            Sum | SumOn => {
                let map = e.map_value(&values[0], source)?;
                let mut keys: Vec<_> = if matches!(self.operation, SumOn) {
                    e.set_value(&values[1], source)?.iter().copied().collect()
                } else {
                    map.keys().copied().collect()
                };
                keys.sort_by_cached_key(|v| e.order_key(*v, &mut cache.ordering));
                let add = self.add.unwrap();
                let DefinitionKind::Function { body, .. } = e.definitions[add.0].unwrap() else {
                    unreachable!("integer addition helper")
                };
                let span = &e.model.expression(*body).origin;
                let mut result = 0_i64;
                for key in keys {
                    e.poll_work()?;
                    let value = map.get(&key).ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "map lookup key is absent".into(),
                        source: self.body_source.clone(),
                    })?;
                    let Value::Int(value) = value else {
                        unreachable!("integer map values")
                    };
                    result = self.checked(e, result.checked_add(*value), span, true)?;
                }
                Ok(Value::Int(result))
            }
        }
    }
}

fn is_dyadic(den: i64) -> bool {
    den > 0 && den.count_ones() == 1
}

fn reduce(num: i64, den: i64) -> (i64, i64) {
    let factor = 1_i64 << num.trailing_zeros().min(den.trailing_zeros()).min(62);
    (num / factor, den / factor)
}
