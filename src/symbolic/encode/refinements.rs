use super::*;
use crate::backend::core;

#[cfg(test)]
#[path = "tests/closed_refinements.rs"]
mod closed_refinements;

impl<'a> Encoder<'a> {
    pub(super) fn refinement_predicate(
        &mut self,
        ty: &ValueType,
        refinement: &core::Refinement,
        value: &str,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<String, String> {
        use core::Refinement as R;
        match refinement {
            R::Range { low, high, .. } => {
                let path = std::mem::take(&mut self.record_path);
                let bounds = self
                    .expr(*low, depth, environment, active)
                    .and_then(|low| Ok((low, self.expr(*high, depth, environment, active)?)));
                self.record_path = path;
                let (low, high) = bounds?;
                Ok(format!(
                    "(and (<= {} {value}) (<= {value} {}))",
                    low.text, high.text
                ))
            }
            R::Tuple(refinements) => {
                let ValueType::Tuple(elements) = ty else {
                    unreachable!("tuple refinement type")
                };
                let mut predicates = Vec::new();
                for (position, (element, refinement)) in
                    elements.iter().zip(refinements).enumerate()
                {
                    let selected = format!("({} {value})", tuple_selector(ty, position));
                    predicates.push(self.refinement_predicate(
                        element,
                        refinement,
                        &selected,
                        depth,
                        environment,
                        active,
                    )?);
                }
                Ok(refinement_conjunction(predicates))
            }
            R::Set(element_refinement) => {
                let ValueType::Set(element) = ty else {
                    unreachable!("set refinement type")
                };
                self.set_refinement_predicate(
                    element,
                    element_refinement,
                    value,
                    depth,
                    environment,
                    active,
                )
            }
            R::List(element_refinement) => {
                let ValueType::List(element) = ty else {
                    unreachable!("list refinement type")
                };
                let values = format!("({} {value})", list_values_selector(element));
                let length = format!("({} {value})", list_length_selector(element));
                let predicates = (0..self.list_bound)
                    .map(|index| {
                        self.refinement_predicate(
                            element,
                            element_refinement,
                            &format!("(select {values} {index})"),
                            depth,
                            environment,
                            active,
                        )
                        .map(|predicate| format!("(=> (< {index} {length}) {predicate})"))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(and(&[
                    format!("(and (<= 0 {length}) (<= {length} {}))", self.list_bound),
                    and(&predicates),
                ]))
            }
            R::Map(key_refinement, value_refinement) => {
                let ValueType::Map(key, element) = ty else {
                    unreachable!("map refinement type")
                };
                self.map_refinement_predicate(
                    key,
                    key_refinement,
                    element,
                    value_refinement,
                    value,
                    depth,
                    environment,
                    active,
                )
            }
            R::Constructors(constructors) => {
                let ValueType::Record(owner) = ty else {
                    unreachable!("constructor refinement type")
                };
                self.record_refinement_predicate(
                    *owner,
                    constructors,
                    value,
                    depth,
                    environment,
                    active,
                )
            }
            R::None => match ty {
                ValueType::Record(owner) => {
                    let model = self.model;
                    self.record_refinement_predicate(
                        *owner,
                        &model.records[owner].constructor_refinements,
                        value,
                        depth,
                        environment,
                        active,
                    )
                }
                ValueType::Tuple(elements) => {
                    let mut predicates = Vec::new();
                    for (position, element) in elements.iter().enumerate() {
                        let selected = format!("({} {value})", tuple_selector(ty, position));
                        predicates.push(self.refinement_predicate(
                            element,
                            &R::None,
                            &selected,
                            depth,
                            environment,
                            active,
                        )?);
                    }
                    Ok(refinement_conjunction(predicates))
                }
                ValueType::Set(element) => self.set_refinement_predicate(
                    element,
                    &R::None,
                    value,
                    depth,
                    environment,
                    active,
                ),
                ValueType::List(element) => {
                    let values = format!("({} {value})", list_values_selector(element));
                    let length = format!("({} {value})", list_length_selector(element));
                    let predicates = (0..self.list_bound)
                        .map(|index| {
                            self.refinement_predicate(
                                element,
                                &R::None,
                                &format!("(select {values} {index})"),
                                depth,
                                environment,
                                active,
                            )
                            .map(|predicate| format!("(=> (< {index} {length}) {predicate})"))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok(and(&[
                        format!("(and (<= 0 {length}) (<= {length} {}))", self.list_bound),
                        and(&predicates),
                    ]))
                }
                ValueType::Map(key, element) => self.map_refinement_predicate(
                    key,
                    &R::None,
                    element,
                    &R::None,
                    value,
                    depth,
                    environment,
                    active,
                ),
                _ => Ok("true".into()),
            },
        }
    }

    fn record_refinement_predicate(
        &mut self,
        owner: SymbolId,
        refinements: &std::collections::BTreeMap<String, Vec<core::Refinement>>,
        value: &str,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<String, String> {
        if self.record_path.contains(&owner) {
            return Ok("true".into());
        }
        self.record_path.push(owner);
        let predicate =
            self.record_fields_predicate(owner, refinements, value, depth, environment, active);
        self.record_path.pop();
        predicate
    }

    fn record_fields_predicate(
        &mut self,
        owner: SymbolId,
        refinements: &std::collections::BTreeMap<String, Vec<core::Refinement>>,
        value: &str,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<String, String> {
        let record = &self.model.records[&owner];
        let constructors = record
            .constructors
            .iter()
            .map(|(constructor, fields)| {
                let tests = fields
                    .iter()
                    .zip(&refinements[constructor])
                    .map(|((field, ty), refinement)| {
                        let selected =
                            format!("({} {value})", record_selector(owner, constructor, field));
                        self.refinement_predicate(
                            ty,
                            refinement,
                            &selected,
                            depth,
                            environment,
                            active,
                        )
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                let valid = refinement_conjunction(tests);
                if valid == "true" {
                    return Ok(valid);
                }
                Ok(format!(
                    "(=> ((_ is {}) {value}) {valid})",
                    record_constructor(owner, constructor)
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(refinement_conjunction(constructors))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn map_refinement_predicate(
        &mut self,
        key: &ValueType,
        key_refinement: &core::Refinement,
        element: &ValueType,
        element_refinement: &core::Refinement,
        map: &str,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<String, String> {
        let domain = format!("({} {map})", map_domain_selector(key, element));
        let values = format!("({} {map})", map_values_selector(key, element));
        let size = format!("({} {map})", map_size_selector(key, element));
        let mut predicates = vec![format!("(<= 0 {size})")];
        let mut binder = None;
        let slots = if *key == ValueType::Int
            && matches!(key_refinement, core::Refinement::None)
            && matches!(element_refinement, core::Refinement::None)
            && key_slots::plain_map_refinement(element)
        {
            self.slots_for(map)
                .filter(|fact| fact.is_nested(element))
                .cloned()
        } else {
            None
        };
        let key_terms = if let Some(slots) = &slots {
            slots.slots.keys().cloned().collect()
        } else {
            let name = format!("map_refine_{}", self.next_fresh);
            self.next_fresh += 1;
            binder = Some((name.clone(), self.cached_sort(key)?));
            vec![name]
        };
        let mut valid_at = |key_text: &str| {
            let k = self.refinement_predicate(
                key,
                key_refinement,
                key_text,
                depth,
                environment,
                active,
            )?;
            let value = format!("(select {values} {key_text})");
            if matches!(element, ValueType::Map(..)) {
                self.remember_slots(
                    &value,
                    slots.as_ref().and_then(|slots| slots.selected(key_text)),
                );
            }
            let v = self.refinement_predicate(
                element,
                element_refinement,
                &value,
                depth,
                environment,
                active,
            )?;
            Ok::<_, String>((refinement_conjunction(vec![k, v.clone()]), v))
        };
        let valids = key_terms
            .into_iter()
            .map(|key_text| Ok((valid_at(&key_text)?, key_text)))
            .collect::<Result<Vec<_>, String>>()?;
        for ((valid, value_valid), key_text) in valids {
            if valid == "true" && (binder.is_none() || !key_slots::holds_set(key)) {
                continue;
            }
            if let Some((binder, sort)) = &binder {
                let map_sort = ValueType::Map(Arc::new(key.clone()), Arc::new(element.clone()));
                match self.written_refinement(
                    &map_sort,
                    map,
                    &domain,
                    binder,
                    (&valid, &value_valid),
                    key_refinement,
                )? {
                    Some(written) => predicates.push(written),
                    None if valid == "true" => {}
                    None => predicates.push(format!(
                        "(forall (({binder} {sort})) (=> (select {domain} {binder}) {valid}))"
                    )),
                }
            } else {
                predicates.push(format!("(=> (select {domain} {key_text}) {valid})"));
            }
        }
        if let Some(keys) = self.finite_terms(key, key_refinement)? {
            let terms = keys
                .iter()
                .map(|key| format!("(ite (select {domain} {}) 1 0)", key.text))
                .collect::<Vec<_>>();
            let cardinality = if terms.is_empty() {
                "0".into()
            } else {
                format!("(+ {})", terms.join(" "))
            };
            predicates.push(format!("(= {size} {cardinality})"));
        }
        Ok(and(&predicates))
    }

    pub(super) fn first_range_origin(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
    ) -> Option<Span> {
        self.first_range_origin_in(ty, refinement, &mut std::collections::BTreeSet::new())
    }

    fn first_range_origin_in(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
    ) -> Option<Span> {
        use core::Refinement as R;
        match (refinement, ty) {
            (R::Range { origin, .. }, _) => Some(origin.clone()),
            (R::Constructors(_), _) => refinement.first_origin().cloned(),
            (R::Set(element), ValueType::Set(element_ty))
            | (R::List(element), ValueType::List(element_ty)) => {
                self.first_range_origin_in(element_ty, element, visiting)
            }
            (R::Map(key, value), ValueType::Map(key_ty, value_ty)) => self
                .first_range_origin_in(key_ty, key, visiting)
                .or_else(|| self.first_range_origin_in(value_ty, value, visiting)),
            (R::Tuple(refinements), ValueType::Tuple(types)) => types
                .iter()
                .zip(refinements)
                .find_map(|(ty, refinement)| self.first_range_origin_in(ty, refinement, visiting)),
            (R::None, ValueType::Set(element) | ValueType::List(element)) => {
                self.first_range_origin_in(element, &R::None, visiting)
            }
            (R::None, ValueType::Map(key, value)) => self
                .first_range_origin_in(key, &R::None, visiting)
                .or_else(|| self.first_range_origin_in(value, &R::None, visiting)),
            (R::None, ValueType::Tuple(types)) => types
                .iter()
                .find_map(|ty| self.first_range_origin_in(ty, &R::None, visiting)),
            (R::None, ValueType::Record(owner)) if visiting.insert(*owner) => {
                let record = &self.model.records[owner];
                let found = record
                    .constructors
                    .iter()
                    .find_map(|(constructor, fields)| {
                        fields
                            .iter()
                            .zip(&record.constructor_refinements[constructor])
                            .find_map(|((_, ty), refinement)| {
                                self.first_range_origin_in(ty, refinement, visiting)
                            })
                    });
                visiting.remove(owner);
                found
            }
            _ => None,
        }
    }

    pub(super) fn constant_fields_fit(
        &self,
        owner: SymbolId,
        constructor: &str,
        fields: &[(String, ExprId)],
        values: &[(String, Constant)],
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<(), String> {
        let record = &self.model.records[&owner];
        let declared = record.constructors[constructor]
            .iter()
            .zip(&record.constructor_refinements[constructor]);
        for ((field, ty), refinement) in declared {
            let Some(index) = fields.iter().position(|(name, _)| name == field) else {
                continue;
            };
            if !self.constant_fits(ty, refinement, &values[index].1, locals) {
                return Err(located(
                    &self.model.expression(fields[index].1).origin,
                    &format!("{field} is outside its declared range"),
                ));
            }
        }
        Ok(())
    }

    fn constant_fits(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        value: &Constant,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> bool {
        use core::Refinement as R;
        let mut integer = |id: ExprId| match self.constant(id, locals) {
            Ok(Constant::Int(text)) => text.parse::<i128>().ok(),
            _ => None,
        };
        match (refinement, ty, value) {
            (R::Range { low, high, .. }, _, Constant::Int(value)) => {
                match (integer(*low), integer(*high), value.parse::<i128>().ok()) {
                    (Some(low), Some(high), Some(value)) => low <= value && value <= high,
                    _ => true,
                }
            }
            (R::Set(element), ValueType::Set(element_ty), Constant::Set(_, items))
            | (R::List(element), ValueType::List(element_ty), Constant::List(_, items)) => items
                .iter()
                .all(|item| self.constant_fits(element_ty, element, item, locals)),
            (R::Map(key, value), ValueType::Map(key_ty, value_ty), Constant::Map(_, _, items)) => {
                items.iter().all(|(item_key, item_value)| {
                    self.constant_fits(key_ty, key, item_key, locals)
                        && self.constant_fits(value_ty, value, item_value, locals)
                })
            }
            (R::Tuple(refinements), ValueType::Tuple(types), Constant::Tuple(items)) => types
                .iter()
                .zip(refinements)
                .zip(items)
                .all(|((ty, refinement), item)| self.constant_fits(ty, refinement, item, locals)),
            (
                R::Constructors(by_constructor),
                ValueType::Record(owner),
                Constant::Record(_, name, items),
            ) => {
                let record = &self.model.records[owner];
                record.constructors[name]
                    .iter()
                    .zip(&by_constructor[name])
                    .all(|((field, ty), refinement)| {
                        items
                            .iter()
                            .find(|(item, _)| item == field)
                            .is_none_or(|(_, item)| {
                                self.constant_fits(ty, refinement, item, locals)
                            })
                    })
            }
            _ => true,
        }
    }
}

fn refinement_conjunction(mut predicates: Vec<String>) -> String {
    predicates.retain(|term| term != "true");
    and(&predicates)
}
