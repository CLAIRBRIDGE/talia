use super::constant_order::{
    BOOL_RANK, ENUM_RANK, INT_RANK, LIST_RANK, MAP_RANK, RECORD_RANK, SET_RANK, TUPLE_RANK,
    enum_name, field_names,
};
use super::*;
use crate::explore::{OrderName as Name, PickRanks, pick_ranks};

const NO_ORDER: &str = "not supported on --engine symbolic yet: pick from a state-dependent set whose elements hold a set or a map";

struct NoOrder;

fn kind_rank(ty: &ValueType) -> Option<u8> {
    Some(match ty {
        ValueType::Int => INT_RANK,
        ValueType::Bool => BOOL_RANK,
        ValueType::Enum(_) => ENUM_RANK,
        ValueType::Record(_) => RECORD_RANK,
        ValueType::Tuple(_) => TUPLE_RANK,
        ValueType::Set(_) => SET_RANK,
        ValueType::List(_) => LIST_RANK,
        ValueType::Map(..) => MAP_RANK,
        _ => return None,
    })
}

fn truth(value: bool) -> String {
    if value { "true" } else { "false" }.into()
}

impl<'a> Encoder<'a> {
    pub(super) fn pick_ranks(&self) -> &PickRanks {
        self.pick_ranks
            .get_or_init(|| pick_ranks(self.checked, self.model))
    }

    pub(super) fn pick_term(
        &mut self,
        id: ExprId,
        operand: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let origin = &self.model.expression(id).origin;
        if let Ok(Constant::Set(_, mut values)) = self.constant(operand, &mut HashMap::new()) {
            if values.is_empty() {
                self.errors.push(ErrorSite {
                    condition: active.into(),
                    span: origin.clone(),
                    message: "pick has no element to choose (empty set)".into(),
                });
                return Ok(Term {
                    text: self.cached_default(&ty)?,
                    ty,
                });
            }
            constant_order::sort(&mut values, |value| value, self.model, self.pick_ranks());
            return Ok(Term {
                text: constant_term(&values[0], self.model)?,
                ty,
            });
        }
        let ValueType::Set(element) = &self.model.expression(operand).ty else {
            unreachable!("typed pick operand")
        };
        let sorted = self.sorted_filter(operand, element, depth, environment, active)?;
        let in_order = sorted.is_some();
        let items = match sorted {
            Some(items) => items,
            None => self
                .domain(operand, depth, environment, active)
                .map_err(|_| {
                    located(
                        origin,
                        "not supported on --engine symbolic yet: pick from a set without an enumerable finite domain",
                    )
                })?,
        };
        let mut selected = self.cached_default(element)?;
        let mut seen = "false".to_string();
        let mut bindings = Vec::new();
        for (position, item) in items.iter().enumerate() {
            let selected_name =
                format!("pick_value_{}_{}_{}", self.binder_key(id), depth, position);
            let seen_name = format!("pick_seen_{}_{}_{}", self.binder_key(id), depth, position);
            let present_name = format!(
                "pick_present_{}_{}_{}",
                self.binder_key(id),
                depth,
                position
            );
            let item_name = format!("pick_item_{}_{}_{}", self.binder_key(id), depth, position);
            let earlier = if in_order || items.len() < 2 {
                "false".into()
            } else {
                self.pick_less(element, &item_name, &selected_name, &mut Vec::new())
                    .map_err(|NoOrder| located(origin, NO_ORDER))?
            };
            bindings.push((selected_name.clone(), selected));
            bindings.push((seen_name.clone(), seen));
            bindings.push((present_name.clone(), item.condition.clone()));
            bindings.push((item_name.clone(), item.value.text.clone()));
            selected = format!(
                "(ite {present_name} (ite {seen_name} (ite {earlier} {item_name} {selected_name}) {item_name}) {selected_name})"
            );
            seen = format!("(or {seen_name} {present_name})");
        }
        self.errors.push(ErrorSite {
            condition: and(&[
                active.into(),
                let_chain(&bindings, &format!("(not {seen})")),
            ]),
            span: origin.clone(),
            message: "pick has no element to choose (empty set)".into(),
        });
        Ok(Term {
            text: let_chain(&bindings, &selected),
            ty,
        })
    }

    fn sorted_filter(
        &mut self,
        operand: ExprId,
        element: &ValueType,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Option<Vec<DomainItem>>, String> {
        let ExprKind::SetFilter { binders, predicate } = &self.model.expression(operand).kind
        else {
            return Ok(None);
        };
        let [(binder, domain)] = binders.as_slice() else {
            return Ok(None);
        };
        let Ok(Constant::Set(_, mut values)) = self.constant(*domain, &mut HashMap::new()) else {
            return Ok(None);
        };
        constant_order::sort(&mut values, |value| value, self.model, self.pick_ranks());
        let saved = environment[binder.0].clone();
        let mut items = Vec::with_capacity(values.len());
        let mut result = Ok(());
        for value in &values {
            let value = Term {
                text: constant_term(value, self.model)?,
                ty: element.clone(),
            };
            environment[binder.0] = Some(value.clone());
            match self.expr(*predicate, depth, environment, active) {
                Ok(condition) => items.push(DomainItem {
                    value,
                    condition: condition.text,
                }),
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        environment[binder.0] = saved;
        result.map(|()| Some(items))
    }

    fn pick_less(
        &self,
        ty: &ValueType,
        left: &str,
        right: &str,
        owners: &mut Vec<SymbolId>,
    ) -> Result<String, NoOrder> {
        match ty {
            ValueType::Int => Ok(format!("(< {left} {right})")),
            ValueType::Bool => Ok(format!("(and (not {left}) {right})")),
            ValueType::Enum(owner) => self.enum_less(*owner, left, right),
            ValueType::Tuple(types) => {
                let mut equal_prefix = "true".to_string();
                let mut clauses = Vec::with_capacity(types.len());
                for (position, field) in types.iter().enumerate() {
                    let selector = tuple_selector(ty, position);
                    let left = format!("({selector} {left})");
                    let right = format!("({selector} {right})");
                    let less = self.pick_less(field, &left, &right, owners)?;
                    clauses.push(and(&[equal_prefix.clone(), less]));
                    equal_prefix = and(&[equal_prefix, self.pick_equal(field, &left, &right)?]);
                }
                Ok(or(&clauses))
            }
            ValueType::List(element) => {
                let left_length = format!("({} {left})", list_length_selector(element));
                let right_length = format!("({} {right})", list_length_selector(element));
                let values = list_values_selector(element);
                let mut equal_prefix = format!("(= {left_length} {right_length})");
                let mut clauses = vec![format!("(< {left_length} {right_length})")];
                for index in 0..self.list_bound {
                    let left = format!("(select ({values} {left}) {index})");
                    let right = format!("(select ({values} {right}) {index})");
                    let less = self.pick_less(element, &left, &right, owners)?;
                    clauses.push(and(&[
                        equal_prefix.clone(),
                        format!("(< {index} {left_length})"),
                        less,
                    ]));
                    equal_prefix = and(&[equal_prefix, self.pick_equal(element, &left, &right)?]);
                }
                Ok(or(&clauses))
            }
            ValueType::Record(owner) => {
                if owners.contains(owner) {
                    return Err(NoOrder);
                }
                owners.push(*owner);
                let result = self.record_less(*owner, left, right, owners);
                owners.pop();
                result
            }
            _ => Err(NoOrder),
        }
    }

    fn pick_equal(&self, ty: &ValueType, left: &str, right: &str) -> Result<String, NoOrder> {
        ordered_equal(ty, left, right, self.model, self.list_bound).map_err(|_| NoOrder)
    }

    fn enum_less(&self, owner: SymbolId, left: &str, right: &str) -> Result<String, NoOrder> {
        let Some(DefinitionKind::Enum(variants)) = self.definitions[owner.0] else {
            return Err(NoOrder);
        };
        let ranks = self.pick_ranks();
        let mut variants = variants
            .iter()
            .map(|variant| (enum_name(self.model, owner, variant, ranks), variant))
            .collect::<Vec<_>>();
        variants.sort_by(|left, right| left.0.cmp(&right.0));
        let clauses = variants
            .iter()
            .enumerate()
            .map(|(index, (_, variant))| {
                let later = variants[index + 1..]
                    .iter()
                    .map(|(_, later)| format!("(= {right} {})", enum_value(owner, later)))
                    .collect::<Vec<_>>();
                and(&[
                    format!("(= {left} {})", enum_value(owner, variant)),
                    or(&later),
                ])
            })
            .collect::<Vec<_>>();
        Ok(or(&clauses))
    }

    fn record_less(
        &self,
        owner: SymbolId,
        left: &str,
        right: &str,
        owners: &mut Vec<SymbolId>,
    ) -> Result<String, NoOrder> {
        let record = &self.model.records[&owner];
        let constructors = record.constructors.keys().collect::<Vec<_>>();
        let mut clauses = Vec::new();
        for first in &constructors {
            for second in &constructors {
                let less = self.constructors_less(owner, first, second, left, right, owners)?;
                clauses.push(and(&[
                    format!("((_ is {}) {left})", record_constructor(owner, first)),
                    format!("((_ is {}) {right})", record_constructor(owner, second)),
                    less,
                ]));
            }
        }
        Ok(or(&clauses))
    }

    fn constructors_less(
        &self,
        owner: SymbolId,
        first: &str,
        second: &str,
        left: &str,
        right: &str,
        owners: &mut Vec<SymbolId>,
    ) -> Result<String, NoOrder> {
        let ranks = self.pick_ranks();
        let record = &self.model.records[&owner];
        let first_names = field_names(self.model, owner, first, ranks);
        let second_names = field_names(self.model, owner, second, ranks);
        if first_names.len() != second_names.len() {
            return Ok(truth(first_names.len() < second_names.len()));
        }
        let field_type = |constructor: &str, name: &str| {
            record
                .constructor_fields(constructor)
                .into_iter()
                .flatten()
                .find(|(field, _)| field == name)
                .map(|(_, ty)| ty.clone())
        };
        let mut equal_prefix = "true".to_string();
        let mut clauses = Vec::new();
        for (first_name, second_name) in first_names.iter().zip(&second_names) {
            let name_left = Name::new(first_name, &ranks.fields);
            let name_right = Name::new(second_name, &ranks.fields);
            if name_left != name_right {
                clauses.push(and(&[equal_prefix, truth(name_left < name_right)]));
                return Ok(or(&clauses));
            }
            if record.is_message() && first_name == "tag" {
                if first == second {
                    continue;
                }
                let less = Name::new(first, &ranks.strings) < Name::new(second, &ranks.strings);
                clauses.push(and(&[equal_prefix, truth(less)]));
                return Ok(or(&clauses));
            }
            let (Some(first_type), Some(second_type)) = (
                field_type(first, first_name),
                field_type(second, second_name),
            ) else {
                return Err(NoOrder);
            };
            if first_type != second_type {
                let (Some(first_rank), Some(second_rank)) =
                    (kind_rank(&first_type), kind_rank(&second_type))
                else {
                    return Err(NoOrder);
                };
                if first_rank == second_rank {
                    return Err(NoOrder);
                }
                clauses.push(and(&[equal_prefix, truth(first_rank < second_rank)]));
                return Ok(or(&clauses));
            }
            let left = format!("({} {left})", record_selector(owner, first, first_name));
            let right = format!("({} {right})", record_selector(owner, second, second_name));
            let less = self.pick_less(&first_type, &left, &right, owners)?;
            clauses.push(and(&[equal_prefix.clone(), less]));
            equal_prefix = and(&[equal_prefix, self.pick_equal(&first_type, &left, &right)?]);
        }
        Ok(or(&clauses))
    }
}
