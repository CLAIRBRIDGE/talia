use super::*;
pub fn source(model: &Model) -> ast::Result<()> {
    for symbol in &model.symbols {
        if symbol.kind != SymbolKind::Local && symbol.ty.as_ref().is_some_and(|ty| !ty.complete()) {
            return Err(symbol
                .origin
                .error("typed IR: unresolved global value type"));
        }
        if let Some(signature) = &symbol.signature {
            let incomplete = !signature.result.complete()
                || signature
                    .parameters
                    .iter()
                    .any(|parameter| !model.symbol(*parameter).ty.as_ref().unwrap().complete());
            if incomplete {
                let mut variables = BTreeSet::new();
                type_variables(&signature.result, &mut variables);
                for parameter in &signature.parameters {
                    type_variables(
                        model.symbol(*parameter).ty.as_ref().unwrap(),
                        &mut variables,
                    );
                }
                let declared = signature
                    .type_parameters
                    .iter()
                    .copied()
                    .collect::<BTreeSet<_>>();
                if symbol.kind != SymbolKind::Function
                    || declared.is_empty()
                    || variables != declared
                {
                    return Err(symbol
                        .origin
                        .error("typed IR: unresolved function interface"));
                }
            }
        }
    }
    for expression in &model.expressions {
        let fail = |message: &str| expression.origin.error(format!("typed IR: {message}"));
        let get = |id: ExprId| {
            model
                .expressions
                .get(id.0)
                .ok_or_else(|| fail("invalid expression reference"))
        };
        let bool_type = |ty: &ValueType| {
            if *ty == ValueType::Bool {
                Ok(())
            } else {
                Err(fail("expected Boolean expression"))
            }
        };
        match &expression.kind {
            ExprKind::Literal(Literal::Int(value)) => {
                if expression.ty != ValueType::Int
                    || value.is_empty()
                    || !value.bytes().all(|b| b.is_ascii_digit())
                {
                    return Err(fail("invalid integer literal"));
                }
            }
            ExprKind::Literal(Literal::Bool(_)) => bool_type(&expression.ty)?,
            ExprKind::Literal(Literal::String(_)) => {
                if expression.ty != ValueType::String {
                    return Err(fail("invalid string type"));
                }
            }
            ExprKind::Literal(Literal::Enum { owner, .. }) => {
                if expression.ty != ValueType::Enum(*owner) {
                    return Err(fail("invalid enum type"));
                }
            }
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                if model.symbols.get(symbol.0).and_then(|s| s.ty.as_ref()) != Some(&expression.ty) {
                    return Err(fail("invalid value symbol type"));
                }
            }
            ExprKind::Operator(symbol) => {
                let signature = model
                    .symbol(*symbol)
                    .signature
                    .as_ref()
                    .ok_or_else(|| fail("operator has no signature"))?;
                let expected = ValueType::function(
                    signature
                        .parameters
                        .iter()
                        .map(|parameter| model.symbol(*parameter).ty.clone().unwrap())
                        .collect(),
                    Arc::new(signature.result.clone()),
                );
                if expression.ty != expected {
                    return Err(fail("invalid operator type"));
                }
            }
            ExprKind::Lambda { parameters, body } => {
                let ValueType::Function(arguments, result) = &expression.ty else {
                    return Err(fail("lambda has non-function type"));
                };
                if parameters.len() != arguments.len()
                    || parameters
                        .iter()
                        .zip(arguments.iter())
                        .any(|(parameter, argument)| {
                            model.symbol(*parameter).ty.as_ref() != Some(argument)
                        })
                    || &get(*body)?.ty != result.as_ref()
                {
                    return Err(fail("invalid lambda type"));
                }
            }
            ExprKind::After(value) => {
                let value = get(*value)?;
                if value.ty != expression.ty {
                    return Err(fail("invalid after-state expression type"));
                }
            }
            ExprKind::Unary(op, value) => {
                let value = get(*value)?;
                match op {
                    Unary::Not | Unary::Always | Unary::Eventually => {
                        bool_type(&value.ty)?;
                        bool_type(&expression.ty)?;
                    }
                    Unary::Neg => {
                        if value.ty != ValueType::Int || expression.ty != ValueType::Int {
                            return Err(fail("invalid arithmetic type"));
                        }
                    }
                }
            }
            ExprKind::Binary(op, a, b) => {
                let a = get(*a)?;
                let b = get(*b)?;
                match op {
                    Binary::And | Binary::Or | Binary::Implies | Binary::Equivalent => {
                        bool_type(&a.ty)?;
                        bool_type(&b.ty)?;
                        bool_type(&expression.ty)?;
                    }
                    Binary::Equal | Binary::NotEqual => {
                        if a.ty != b.ty {
                            return Err(fail("equality operand types differ"));
                        }
                        bool_type(&expression.ty)?;
                    }
                    _ => {
                        if a.ty != ValueType::Int || b.ty != ValueType::Int {
                            return Err(fail("invalid numeric operands"));
                        }
                        let expected = match op {
                            Binary::Add
                            | Binary::Sub
                            | Binary::Mul
                            | Binary::Div
                            | Binary::Mod
                            | Binary::Pow => ValueType::Int,
                            Binary::Range => ValueType::Set(Arc::new(ValueType::Int)),
                            _ => ValueType::Bool,
                        };
                        if expression.ty != expected {
                            return Err(fail("invalid numeric result type"));
                        }
                    }
                }
            }
            ExprKind::Call(symbol, args) => {
                let signature = model
                    .symbol(*symbol)
                    .signature
                    .as_ref()
                    .ok_or_else(|| fail("missing function signature"))?;
                if args.len() != signature.parameters.len() {
                    return Err(fail("invalid function application"));
                }
                let mut variables = BTreeMap::new();
                for (arg, param) in args.iter().zip(&signature.parameters) {
                    let value = get(*arg)?;
                    if !fits_type(
                        model.symbol(*param).ty.as_ref().unwrap(),
                        &value.ty,
                        &mut variables,
                    ) {
                        return Err(fail("function argument type differs"));
                    }
                    if value.effect.base == Level::Temporal {
                        return Err(fail("temporal helper argument survived normalization"));
                    }
                }
                if !fits_type(&signature.result, &expression.ty, &mut variables) {
                    return Err(fail("function result type differs"));
                }
            }
            ExprKind::Apply(function, args) => {
                let ValueType::Function(parameters, result) = &get(*function)?.ty else {
                    return Err(fail("application target is not a function"));
                };
                if args.len() != parameters.len()
                    || args
                        .iter()
                        .zip(parameters.iter())
                        .any(|(argument, parameter)| &get(*argument).unwrap().ty != parameter)
                    || expression.ty != **result
                {
                    return Err(fail("invalid higher-order application"));
                }
            }
            ExprKind::Index(map, key) => {
                let ValueType::Map(k, v) = &get(*map)?.ty else {
                    return Err(fail("lookup of non-map"));
                };
                if **k != get(*key)?.ty || **v != expression.ty {
                    return Err(fail("invalid map lookup types"));
                }
            }
            ExprKind::Tuple(values) => {
                let ValueType::Tuple(types) = &expression.ty else {
                    return Err(fail("tuple expression has non-tuple type"));
                };
                if values.len() != types.len()
                    || values
                        .iter()
                        .zip(types.iter())
                        .any(|(value, ty)| get(*value).is_ok_and(|value| &value.ty != ty))
                {
                    return Err(fail("invalid tuple element types"));
                }
            }
            ExprKind::Position(tuple, position) => {
                let ValueType::Tuple(types) = &get(*tuple)?.ty else {
                    return Err(fail("position read of non-tuple"));
                };
                if types.get(*position) != Some(&expression.ty) {
                    return Err(fail("invalid tuple position type"));
                }
            }
            ExprKind::Map { binders, value } => {
                let mut keys = Vec::with_capacity(binders.len());
                for (binder, domain) in binders {
                    let ValueType::Set(key) = &get(*domain)?.ty else {
                        return Err(fail("non-set map domain"));
                    };
                    if model.symbol(*binder).ty.as_ref() != Some(key) {
                        return Err(fail("invalid map binder type"));
                    }
                    keys.push((**key).clone());
                }
                let key = if keys.len() == 1 {
                    keys.remove(0)
                } else {
                    ValueType::tuple(keys)
                };
                if expression.ty != ValueType::Map(Arc::new(key), Arc::new(get(*value)?.ty.clone()))
                {
                    return Err(fail("invalid map construction types"));
                }
                if get(*value)?.effect.base == Level::Temporal {
                    return Err(fail("temporal map value survived normalization"));
                }
            }
            ExprKind::SetFilter { binders, predicate } => {
                let mut keys = Vec::with_capacity(binders.len());
                for (binder, domain) in binders {
                    let ValueType::Set(key) = &get(*domain)?.ty else {
                        return Err(fail("non-set filter domain"));
                    };
                    if model.symbol(*binder).ty.as_ref() != Some(key) {
                        return Err(fail("invalid set filter binder type"));
                    }
                    keys.push((**key).clone());
                }
                let key = if keys.len() == 1 {
                    keys.remove(0)
                } else {
                    ValueType::tuple(keys)
                };
                if get(*predicate)?.ty != ValueType::Bool
                    || expression.ty != ValueType::Set(Arc::new(key))
                {
                    return Err(fail("invalid set filter types"));
                }
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                for (binder, domain) in binders {
                    let ValueType::Set(key) = &get(*domain)?.ty else {
                        return Err(fail("non-set image domain"));
                    };
                    if model.symbol(*binder).ty.as_ref() != Some(key) {
                        return Err(fail("invalid set image binder type"));
                    }
                }
                if let Some(predicate) = predicate {
                    bool_type(&get(*predicate)?.ty)?;
                }
                if expression.ty != ValueType::Set(Arc::new(get(*value)?.ty.clone())) {
                    return Err(fail("invalid set image types"));
                }
            }
            ExprKind::Quant {
                binder,
                domain,
                value,
                ..
            } => {
                let domain = get(*domain)?;
                let value = get(*value)?;
                let ValueType::Set(key) = &domain.ty else {
                    return Err(fail("non-set quantifier domain"));
                };
                if model.symbol(*binder).ty.as_ref() != Some(key) {
                    return Err(fail("invalid quantifier binder type"));
                }
                bool_type(&value.ty)?;
                bool_type(&expression.ty)?;
                if value.effect.base == Level::Temporal && domain.effect.base != Level::Constant {
                    return Err(fail("nonconstant temporal domain survived normalization"));
                }
            }
            ExprKind::Case { value, arms } => {
                if get(*value)?.effect.base == Level::Temporal {
                    return Err(fail("temporal case input survived normalization"));
                }
                for (_, body) in arms {
                    if get(*body)?.ty != expression.ty {
                        return Err(fail("case result types differ"));
                    }
                }
            }
            ExprKind::Field(record, field) => {
                let ValueType::Record(owner) = get(*record)?.ty else {
                    return Err(fail("field access on non-record"));
                };
                let expected = model.records[&owner]
                    .fields
                    .iter()
                    .find(|(name, _)| name == field)
                    .map(|(_, ty)| ty)
                    .ok_or_else(|| fail("unknown record field"))?;
                if expected != &expression.ty {
                    return Err(fail("record field result type differs"));
                }
            }
            ExprKind::Record(fields) => {
                let ValueType::Record(owner) = &expression.ty else {
                    return Err(fail("record expression has non-record type"));
                };
                for (name, value) in fields {
                    let expected = model.records[owner]
                        .fields
                        .iter()
                        .find(|(field, _)| field == name)
                        .map(|(_, ty)| ty)
                        .ok_or_else(|| fail("unknown constructed record field"))?;
                    if &get(*value)?.ty != expected {
                        return Err(fail("constructed record field type differs"));
                    }
                }
            }
            ExprKind::Message {
                constructor,
                fields,
            } => {
                let ValueType::Record(owner) = &expression.ty else {
                    return Err(fail("message expression has non-record type"));
                };
                let declared = model.records[owner]
                    .constructor_fields(constructor)
                    .ok_or_else(|| fail("unknown message constructor"))?;
                for (name, value) in fields {
                    let expected = declared
                        .iter()
                        .find(|(field, _)| field == name)
                        .map(|(_, ty)| ty)
                        .ok_or_else(|| fail("unknown constructed message field"))?;
                    if &get(*value)?.ty != expected {
                        return Err(fail("constructed message field type differs"));
                    }
                }
            }
            ExprKind::RecordUpdate { source, fields } => {
                if get(*source)?.ty != expression.ty {
                    return Err(fail("record copy source type differs"));
                }
                let ValueType::Record(owner) = &expression.ty else {
                    return Err(fail("record update has non-record type"));
                };
                for (name, value) in fields {
                    let expected = model.records[owner]
                        .fields
                        .iter()
                        .find(|(field, _)| field == name)
                        .map(|(_, ty)| ty)
                        .ok_or_else(|| fail("unknown updated record field"))?;
                    if &get(*value)?.ty != expected {
                        return Err(fail("updated record field type differs"));
                    }
                }
            }
            ExprKind::MapLiteral(entries) => {
                let ValueType::Map(key, value) = &expression.ty else {
                    return Err(fail("map literal has non-map type"));
                };
                for (entry_key, entry_value) in entries {
                    if &get(*entry_key)?.ty != key.as_ref()
                        || &get(*entry_value)?.ty != value.as_ref()
                    {
                        return Err(fail("map literal entry type differs"));
                    }
                }
            }
            ExprKind::MapUpdate {
                source, entries, ..
            } => {
                if get(*source)?.ty != expression.ty {
                    return Err(fail("map update source type differs"));
                }
                let ValueType::Map(key, value) = &expression.ty else {
                    return Err(fail("map update has non-map type"));
                };
                for (entry_key, entry_value) in entries {
                    if &get(*entry_key)?.ty != key.as_ref()
                        || &get(*entry_value)?.ty != value.as_ref()
                    {
                        return Err(fail("map update entry type differs"));
                    }
                }
            }
            ExprKind::Builtin(_, _) | ExprKind::Unreachable(_) => {}
        }
    }
    for definition in &model.definitions {
        match &definition.kind {
            DefinitionKind::Init(_) => {}
            DefinitionKind::Spec { fairness, .. } => {
                for clause in fairness {
                    for variable in &clause.variables {
                        if !model.states.contains(variable) {
                            return Err(model
                                .symbol(*variable)
                                .origin
                                .error("typed IR: fairness frame contains a non-state symbol"));
                        }
                    }
                    let target = model.symbol(clause.target);
                    if !matches!(target.kind, SymbolKind::Action | SymbolKind::Branch) {
                        return Err(clause
                            .origin
                            .error("typed IR: fairness target is not an action"));
                    }
                    let signature = target.signature.as_ref().ok_or_else(|| {
                        clause
                            .origin
                            .error("typed IR: fairness target has no signature")
                    })?;
                    if signature.parameters.len() != clause.arguments.len() {
                        return Err(clause
                            .origin
                            .error("typed IR: fairness target argument count differs"));
                    }
                    for (argument, parameter) in clause.arguments.iter().zip(&signature.parameters)
                    {
                        if model.expression(*argument).ty
                            != *model.symbol(*parameter).ty.as_ref().unwrap()
                        {
                            return Err(clause
                                .origin
                                .error("typed IR: fairness target argument type differs"));
                        }
                    }
                    for (binder, domain) in &clause.bounds {
                        let ValueType::Set(key) = &model.expression(*domain).ty else {
                            return Err(clause
                                .origin
                                .error("typed IR: fairness binder has a non-set domain"));
                        };
                        if model.symbol(*binder).ty.as_ref() != Some(key) {
                            return Err(clause
                                .origin
                                .error("typed IR: fairness binder type differs"));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for action in &model.actions {
        if let ActionKind::Updates(updates) = &action.kind {
            writes(model, updates)?;
        }
    }
    Ok(())
}
