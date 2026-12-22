use super::*;
use std::sync::Arc;

impl<'a> Encoder<'a> {
    pub(super) fn bounded_list_inputs(
        &mut self,
        id: ExprId,
        elements: ExprId,
        bound: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(Term, Term, Arc<ValueType>, Vec<Term>), String> {
        let expression = self.model.expression(id);
        let elements_id = elements;
        let elements = self.expr(elements_id, depth, environment, active)?;
        let bound = self.expr(bound, depth, environment, active)?;
        let ValueType::Set(element_type) = elements.ty.clone() else {
            unreachable!("typed list.bounded elements")
        };
        self.errors.push(ErrorSite {
            condition: and(&[active.into(), format!("(< {} 0)", bound.text)]),
            span: expression.origin.clone(),
            message: "list.bounded length must be nonnegative".into(),
        });
        self.errors.push(ErrorSite {
            condition: and(&[
                active.into(),
                format!("(> {} {})", bound.text, self.list_bound),
            ]),
            span: expression.origin.clone(),
            message: format!(
                "list exceeds the computed symbolic capacity of {}",
                self.list_bound
            ),
        });
        let mut candidates = match self.domain(elements_id, depth, environment, active) {
            Ok(items) => items.into_iter().map(|item| item.value).collect::<Vec<_>>(),
            Err(domain_error) => {
                let mut locals = self
                    .model
                    .parameters
                    .iter()
                    .filter_map(|parameter| {
                        self.scenario[parameter.0]
                            .clone()
                            .map(|value| (*parameter, value))
                    })
                    .collect::<HashMap<_, _>>();
                let Ok(Constant::Set(_, values)) = self.constant(elements_id, &mut locals) else {
                    return Err(domain_error);
                };
                values
                    .iter()
                    .map(|value| {
                        Ok(Term {
                            text: constant_term(value, self.model)?,
                            ty: (*element_type).clone(),
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?
            }
        };
        let mut seen = BTreeSet::new();
        candidates.retain(|candidate| seen.insert(candidate.text.clone()));
        Ok((elements, bound, element_type, candidates))
    }

    pub(super) fn finite_terms(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
    ) -> Result<Option<Vec<Term>>, String> {
        let key = (ty.clone(), refinement.clone());
        if let Some(result) = self.finite_cache.borrow().get(&key) {
            return result.clone();
        }
        let result = self.finite_terms_uncached(ty, refinement);
        self.finite_cache.borrow_mut().insert(key, result.clone());
        result
    }

    fn finite_terms_uncached(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
    ) -> Result<Option<Vec<Term>>, String> {
        let terms = match ty {
            ValueType::Bool => vec![
                Term {
                    text: "false".into(),
                    ty: ty.clone(),
                },
                Term {
                    text: "true".into(),
                    ty: ty.clone(),
                },
            ],
            ValueType::Enum(owner) => {
                let Some(DefinitionKind::Enum(variants)) = self
                    .model
                    .definitions
                    .iter()
                    .find(|definition| definition.symbol == *owner)
                    .map(|definition| &definition.kind)
                else {
                    return Ok(None);
                };
                variants
                    .iter()
                    .map(|variant| Term {
                        text: enum_value(*owner, variant),
                        ty: ty.clone(),
                    })
                    .collect()
            }
            ValueType::Int => {
                let core::Refinement::Range { low, high, .. } = refinement else {
                    return Ok(None);
                };
                let mut locals = self
                    .model
                    .parameters
                    .iter()
                    .filter_map(|parameter| {
                        self.scenario[parameter.0]
                            .clone()
                            .map(|value| (*parameter, value))
                    })
                    .collect::<HashMap<_, _>>();
                let Constant::Int(low) = self.constant(*low, &mut locals)? else {
                    return Ok(None);
                };
                let Constant::Int(high) = self.constant(*high, &mut locals)? else {
                    return Ok(None);
                };
                let (Ok(low), Ok(high)) = (low.parse::<i64>(), high.parse::<i64>()) else {
                    return Ok(None);
                };
                if high.saturating_sub(low) > 10_000 {
                    return Ok(None);
                }
                if low > high {
                    Vec::new()
                } else {
                    (low..=high)
                        .map(|value| Term {
                            text: integer(value),
                            ty: ty.clone(),
                        })
                        .collect()
                }
            }
            ValueType::Tuple(elements) => {
                let refinements = match refinement {
                    core::Refinement::Tuple(values) if values.len() == elements.len() => {
                        values.clone()
                    }
                    _ => vec![core::Refinement::None; elements.len()],
                };
                let mut choices = Vec::new();
                for (element, refinement) in elements.iter().zip(&refinements) {
                    let Some(values) = self.finite_terms(element, refinement)? else {
                        return Ok(None);
                    };
                    choices.push(values);
                }
                let Some(products) = product(&choices, 10_001) else {
                    return Ok(None);
                };
                products
                    .into_iter()
                    .map(|values| Term {
                        text: format!(
                            "({} {})",
                            tuple_constructor(ty),
                            values
                                .iter()
                                .map(|value| value.text.as_str())
                                .collect::<Vec<_>>()
                                .join(" ")
                        ),
                        ty: ty.clone(),
                    })
                    .collect()
            }
            ValueType::Record(owner) => {
                let record = &self.model.records[owner];
                if record
                    .constructors
                    .values()
                    .flatten()
                    .any(|(_, field)| self.model.reaches_record(field, *owner))
                {
                    return Ok(None);
                }
                let mut result = Vec::new();
                for (constructor, fields) in &record.constructors {
                    let refinements = match refinement {
                        core::Refinement::Constructors(constructors) => &constructors[constructor],
                        _ => &record.constructor_refinements[constructor],
                    };
                    let mut choices = Vec::new();
                    for ((_, field_ty), refinement) in fields.iter().zip(refinements) {
                        let Some(values) = self.finite_terms(field_ty, refinement)? else {
                            return Ok(None);
                        };
                        choices.push(values);
                    }
                    let Some(products) = product(&choices, 10_001 - result.len()) else {
                        return Ok(None);
                    };
                    for values in products {
                        let constructor = record_constructor(*owner, constructor);
                        result.push(Term {
                            text: if values.is_empty() {
                                constructor
                            } else {
                                format!(
                                    "({constructor} {})",
                                    values
                                        .iter()
                                        .map(|value| value.text.as_str())
                                        .collect::<Vec<_>>()
                                        .join(" ")
                                )
                            },
                            ty: ty.clone(),
                        });
                    }
                }
                result
            }
            ValueType::Set(element) => {
                let element_refinement = match refinement {
                    core::Refinement::Set(value) => value.as_ref(),
                    _ => &core::Refinement::None,
                };
                let Some(elements) = self.finite_terms(element, element_refinement)? else {
                    return Ok(None);
                };
                if elements.len() >= usize::BITS as usize || (1usize << elements.len()) > 10_001 {
                    return Ok(None);
                }
                let mut sets = Vec::new();
                let mut masks = (0..(1usize << elements.len())).collect::<Vec<_>>();
                masks.sort_by_key(|mask| (mask.count_ones(), *mask));
                for mask in masks {
                    let items = elements
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| mask & (1usize << index) != 0)
                        .map(|(_, value)| DomainItem {
                            value: value.clone(),
                            condition: "true".into(),
                        })
                        .collect::<Vec<_>>();
                    sets.push(Term {
                        text: set_term(ty, &items)?,
                        ty: ty.clone(),
                    });
                }
                sets
            }
            _ => return Ok(None),
        };
        Ok(Some(terms))
    }
}
