use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_maps(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(Builtin::MapToList, arguments) => {
                let map = self.expr(arguments[0], depth, environment, active)?;
                let length = self.expr(arguments[1], depth, environment, active)?;
                let (ValueType::Map(key, value), ValueType::List(element)) = (&map.ty, &ty) else {
                    unreachable!("typed map-to-list")
                };
                debug_assert!(matches!(key.as_ref(), ValueType::Int));
                debug_assert_eq!(value, element);
                self.errors.push(ErrorSite {
                    condition: and(&[
                        active.into(),
                        format!(
                            "(or (< {} 0) (> {} {}))",
                            length.text, length.text, self.list_bound
                        ),
                    ]),
                    span: expression.origin.clone(),
                    message: format!(
                        "list exceeds the computed symbolic capacity of {}",
                        self.list_bound
                    ),
                });
                let domain = format!("({} {})", map_domain_selector(key, value), map.text);
                let values = format!("({} {})", map_values_selector(key, value), map.text);
                for index in 0..self.list_bound {
                    self.errors.push(ErrorSite {
                        condition: and(&[
                            active.into(),
                            format!("(< {index} {})", length.text),
                            format!("(not (select {domain} {index}))"),
                        ]),
                        span: expression.origin.clone(),
                        message: "map lookup key is absent".into(),
                    });
                }
                let array = bounded_array(
                    element,
                    &self.cached_default(element)?,
                    self.list_bound,
                    |index| format!("(select {values} {index})"),
                )?;
                Term {
                    text: format!("({} {array} {})", list_constructor(element), length.text),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::MapEmpty, _) => {
                let text = self.cached_default(&ty)?;
                if self.finite_nested_keys && key_slots::supports_slots(&ty) {
                    self.remember_slots(&text, Some(key_slots::KeySlots::default()));
                }
                Term { text, ty }
            }
            ExprKind::Builtin(Builtin::MapInverse, arguments) => {
                let source = self.expr(arguments[0], depth, environment, active)?;
                let (ValueType::Map(source_key, source_value), ValueType::Map(key, value)) =
                    (&source.ty, &ty)
                else {
                    unreachable!("typed map inverse")
                };
                debug_assert_eq!(source_key, value);
                debug_assert_eq!(source_value, key);
                let source_values = format!(
                    "({} {})",
                    map_values_selector(source_key, source_value),
                    source.text
                );
                let items = self.fold_map_items(arguments[0], depth, environment, active)?;
                let mut text = collections::CollectionChain::new(self.cached_default(&ty)?);
                for item in items.into_iter().rev() {
                    let projected = format!("(select {source_values} {})", item.value.text);
                    text.wrap(&[&projected, &item.value.text, &item.condition], |previous| {
                    let old_domain = format!("({} {previous})", map_domain_selector(key, value));
                    let old_values = format!("({} {previous})", map_values_selector(key, value));
                    let old_size = format!("({} {previous})", map_size_selector(key, value));
                    let inserted = format!(
                        "({} (store {old_values} {projected} {}) (store {old_domain} {projected} true) (+ {old_size} (ite (select {old_domain} {projected}) 0 1)))",
                        map_constructor(key, value),
                        item.value.text
                    );
                    format!(")) (ite {} {inserted} {previous}))", item.condition)
                    });
                }
                Term {
                    text: text.finish(),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::BagSum, arguments) => {
                let map = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::Map(key, value) = &map.ty else {
                    unreachable!("typed bag sum")
                };
                debug_assert!(matches!(key.as_ref(), ValueType::Int));
                debug_assert!(matches!(value.as_ref(), ValueType::Int));
                let values = format!("({} {})", map_values_selector(key, value), map.text);
                let items = self.fold_map_items(arguments[0], depth, environment, active)?;
                let mut terms = Vec::new();
                for item in items {
                    let weighted = format!(
                        "(* {} (select {values} {}))",
                        item.value.text, item.value.text
                    );
                    terms.push(format!("(ite {} {weighted} 0)", item.condition));
                }
                Term {
                    text: if terms.is_empty() {
                        "0".into()
                    } else {
                        format!("(+ {})", terms.join(" "))
                    },
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::MapInsert, arguments) => {
                let map = self.expr(arguments[0], depth, environment, active)?;
                let key_term = self.expr(arguments[1], depth, environment, active)?;
                let value_term = self.expr(arguments[2], depth, environment, active)?;
                let ValueType::Map(key, value) = &map.ty else {
                    unreachable!("typed map insert")
                };
                Term {
                    text: format!(
                        "({} (store ({} {}) {} {}) (store ({} {}) {} true) (+ ({} {}) (ite (select ({} {}) {}) 0 1)))",
                        map_constructor(key, value),
                        map_values_selector(key, value),
                        map.text,
                        key_term.text,
                        value_term.text,
                        map_domain_selector(key, value),
                        map.text,
                        key_term.text,
                        map_size_selector(key, value),
                        map.text,
                        map_domain_selector(key, value),
                        map.text,
                        key_term.text,
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::MapKeys, arguments) => {
                let map = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::Map(key, value) = &map.ty else {
                    unreachable!("typed map keys")
                };
                Term {
                    text: format!("({} {})", map_domain_selector(key, value), map.text),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::MapContains, arguments) => {
                let map = self.expr(arguments[0], depth, environment, active)?;
                let wanted = self.expr(arguments[1], depth, environment, active)?;
                let ValueType::Map(key, value) = &map.ty else {
                    unreachable!("typed map contains")
                };
                Term {
                    text: format!(
                        "(select ({} {}) {})",
                        map_domain_selector(key, value),
                        map.text,
                        wanted.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::MapSize, arguments) => {
                let map = self.expr(arguments[0], depth, environment, active)?;
                let ValueType::Map(key, value) = &map.ty else {
                    unreachable!("typed map size")
                };
                Term {
                    text: format!("({} {})", map_size_selector(key, value), map.text),
                    ty,
                }
            }
            ExprKind::Index(map, key) => {
                let map_term = self.expr(*map, depth, environment, active)?;
                let key_term = self.expr(*key, depth, environment, active)?;
                let ValueType::Map(key_ty, value_ty) = &map_term.ty else {
                    unreachable!("typed map index")
                };
                let membership = format!(
                    "(select ({} {}) {})",
                    map_domain_selector(key_ty, value_ty),
                    map_term.text,
                    key_term.text
                );
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(not {membership})")]),
                    span: expression.origin.clone(),
                    message: "map lookup key is absent".into(),
                });
                let text = format!(
                    "(select ({} {}) {})",
                    map_values_selector(key_ty, value_ty),
                    map_term.text,
                    key_term.text
                );
                if self.finite_nested_keys && key_slots::nested_map(&map_term.ty) {
                    let row = self
                        .slots_for(&map_term.text)
                        .and_then(|f| f.selected(&key_term.text));
                    self.remember_slots(&text, row);
                }
                Term { text, ty }
            }
            ExprKind::Map { binders, value } => {
                let ValueType::Map(key, value_type) = &ty else {
                    unreachable!("typed map comprehension")
                };
                let mut items = Vec::new();
                self.map_items(
                    binders,
                    0,
                    *value,
                    depth,
                    environment,
                    active,
                    "true",
                    &mut Vec::new(),
                    &mut items,
                )?;
                let text = format!(
                    "((as const (Array {} {})) {})",
                    self.cached_sort(key)?,
                    self.cached_sort(value_type)?,
                    self.cached_default(value_type)?
                );
                let domain = format!("((as const (Array {} Bool)) false)", self.cached_sort(key)?);
                let keys = items
                    .iter()
                    .map(|(item_key, _, condition)| (item_key.text.clone(), condition.clone()))
                    .collect::<Vec<_>>();
                let size =
                    self.first_items(&format!("map_{}_{depth}", self.binder_key(id)), key, &keys)?;
                let mut text = collections::CollectionChain::new(text);
                let mut domain = collections::CollectionChain::new(domain);
                let mut fact = (self.finite_nested_keys && key_slots::supports_slots(&ty))
                    .then(key_slots::KeySlots::default);
                if let Some(fact) = &mut fact
                    && matches!(value_type.as_ref(), ValueType::Map(..))
                {
                    fact.empty_row_slots(items.iter().map(|(key, _, _)| key.text.as_str()));
                }
                for (item_key, value, condition) in items {
                    if let Some(fact) = &mut fact {
                        fact.write(
                            &[&item_key.text],
                            self.slots_for(&value.text),
                            false,
                            &condition,
                        );
                    }
                    text.store(&item_key.text, &value.text, &condition);
                    domain.store(&item_key.text, "true", &condition);
                }
                let text = text.finish();
                let domain = domain.finish();
                let text = format!(
                    "({} {text} {domain} {})",
                    map_constructor(key, value_type),
                    size.wrap(&size.count())
                );
                self.remember_slots(&text, fact);
                self.remember_store_keys(&text, keys.into_iter().map(|(key, _)| key).collect());
                Term { text, ty }
            }
            ExprKind::MapLiteral(entries) => {
                let ValueType::Map(key_ty, value_ty) = &ty else {
                    unreachable!("typed map literal")
                };
                let mut values = format!(
                    "((as const (Array {} {})) {})",
                    self.cached_sort(key_ty)?,
                    self.cached_sort(value_ty)?,
                    self.cached_default(value_ty)?
                );
                let mut domain = format!(
                    "((as const (Array {} Bool)) false)",
                    self.cached_sort(key_ty)?
                );
                let value_sort = format!(
                    "(Array {} {})",
                    self.cached_sort(key_ty)?,
                    self.cached_sort(value_ty)?
                );
                let domain_sort = format!("(Array {} Bool)", self.cached_sort(key_ty)?);
                let mut size = "0".to_string();
                let mut earlier: Vec<(String, Span)> = Vec::new();
                for (key, value) in entries {
                    let span = self.model.expression(*key).origin.clone();
                    let key = self.expr(*key, depth, environment, active)?;
                    self.repeated_key_sites(&earlier, &key.text, &span, active);
                    earlier.push((key.text.clone(), span));
                    let value = self.expr(*value, depth, environment, active)?;
                    values = self.bind_shared(
                        format!("(store {values} {} {})", key.text, value.text),
                        value_sort.clone(),
                    );
                    size = self.bind_shared(
                        format!("(+ {size} (ite (select {domain} {}) 0 1))", key.text),
                        "Int".into(),
                    );
                    domain = self.bind_shared(
                        format!("(store {domain} {} true)", key.text),
                        domain_sort.clone(),
                    );
                }
                let text = format!(
                    "({} {values} {domain} {size})",
                    map_constructor(key_ty, value_ty)
                );
                self.remember_store_keys(&text, earlier.into_iter().map(|(key, _)| key).collect());
                Term { text, ty }
            }
            ExprKind::MapUpdate {
                source,
                entries,
                fixed,
            } => {
                let source = self.expr(*source, depth, environment, active)?;
                let ValueType::Map(key_ty, value_ty) = &source.ty else {
                    unreachable!("typed map update")
                };
                let mut values = format!(
                    "({} {})",
                    map_values_selector(key_ty, value_ty),
                    source.text
                );
                let mut domain = format!(
                    "({} {})",
                    map_domain_selector(key_ty, value_ty),
                    source.text
                );
                let mut size = format!("({} {})", map_size_selector(key_ty, value_ty), source.text);
                let value_sort = format!(
                    "(Array {} {})",
                    self.cached_sort(key_ty)?,
                    self.cached_sort(value_ty)?
                );
                let domain_sort = format!("(Array {} Bool)", self.cached_sort(key_ty)?);
                let mut fact = if self.finite_nested_keys && key_slots::supports_slots(&ty) {
                    self.slots_for(&source.text).cloned()
                } else {
                    None
                };
                for (key, value) in entries {
                    let key_term = self.expr(*key, depth, environment, active)?;
                    if *fixed {
                        self.errors.push(ErrorSite {
                            condition: and(&[
                                active.into(),
                                format!("(not (select {domain} {}))", key_term.text),
                            ]),
                            span: self.model.expression(*key).origin.clone(),
                            message: "map update key is outside the fixed domain".into(),
                        });
                    }
                    let value_term = self.expr(*value, depth, environment, active)?;
                    if let Some(fact) = &mut fact {
                        fact.write(
                            &[&key_term.text],
                            self.slots_for(&value_term.text),
                            *fixed,
                            "true",
                        );
                    }
                    values = self.bind_shared(
                        format!("(store {values} {} {})", key_term.text, value_term.text),
                        value_sort.clone(),
                    );
                    if !fixed {
                        size = self.bind_shared(
                            format!("(+ {size} (ite (select {domain} {}) 0 1))", key_term.text),
                            "Int".into(),
                        );
                        domain = self.bind_shared(
                            format!("(store {domain} {} true)", key_term.text),
                            domain_sort.clone(),
                        );
                    }
                }
                let text = format!(
                    "({} {values} {domain} {size})",
                    map_constructor(key_ty, value_ty)
                );
                self.remember_slots(&text, fact);
                Term { text, ty }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
