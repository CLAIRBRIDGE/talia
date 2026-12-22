use super::super::inductive_types::{
    Generator, ValueSet, holds_string, refusal, state_generator, string_closure_states,
};
use super::*;

struct Choice {
    binders: Vec<(SymbolId, TlaId)>,
    value: TlaId,
}

impl Lowering<'_> {
    pub(super) fn define_inductive_types(&mut self) -> ast::Result<()> {
        if let Some(refused) = refusal(self.source) {
            return Err(refused);
        }
        let mut clauses = Vec::new();
        for state in self.source.states.clone() {
            self.origin = self.source.symbol(state).origin.clone();
            let generator = state_generator(self.source, state).expect("checked by refusal");
            let target = self.name(state);
            clauses.push(self.generated_assignment(target, &generator));
        }
        for variable in self.module.variables.clone() {
            if self.source.states.contains(&variable) {
                continue;
            }
            let target = self.name(variable);
            let value = if Some(variable) == self.stop_flag {
                let booleans = self.node(tla::Kind::Builtin(tla::Builtin::Boolean));
                self.contains(target, booleans)
            } else {
                let falsehood = self.falsehood();
                self.equal(target, falsehood)
            };
            clauses.push(value);
        }
        let value = self.node(tla::Kind::And(clauses));
        let symbol = self.special(crate::artifact::INDUCTIVE_TYPES, Some(ValueType::Bool));
        self.define(symbol, vec![], value, false, false);
        Ok(())
    }

    fn generated_assignment(&mut self, target: TlaId, generator: &Generator) -> TlaId {
        if let Generator::FixedMap { domain, values } = generator {
            let domain = self.expression(*domain);
            let range = self.generated_set(values);
            let functions = self.node(tla::Kind::FunctionSet { domain, range });
            return self.contains(target, functions);
        }
        let choices = self.generated_choices(generator);
        let clauses = choices
            .into_iter()
            .map(|choice| {
                let mut binders = choice.binders;
                let mut body = match binders.last() {
                    Some((binder, domain))
                        if matches!(
                            self.module.expressions[choice.value.0].kind,
                            tla::Kind::Name(name) if name == *binder
                        ) =>
                    {
                        let domain = *domain;
                        binders.pop();
                        self.contains(target, domain)
                    }
                    _ => self.equal(target, choice.value),
                };
                for (binder, domain) in binders.into_iter().rev() {
                    body = self.any(binder, domain, body);
                }
                body
            })
            .collect::<Vec<_>>();
        if clauses.len() == 1 {
            clauses.into_iter().next().unwrap()
        } else {
            self.node(tla::Kind::Or(clauses))
        }
    }

    fn generated_choices(&mut self, generator: &Generator) -> Vec<Choice> {
        match generator {
            Generator::Element(set, ty) => {
                let domain = self.generated_set(set);
                let binder = self.fresh(ty.clone());
                let value = self.name(binder);
                vec![Choice {
                    binders: vec![(binder, domain)],
                    value,
                }]
            }
            Generator::Map { keys, values, ty } => {
                let ValueType::Map(key, _) = ty else {
                    unreachable!("a map generator has a map type")
                };
                let keys = self.generated_set(keys);
                let subsets = self.node(tla::Kind::Unary(tla::Unary::PowerSet, keys));
                let domain = self.fresh(ValueType::Set(key.clone()));
                let range = self.generated_set(values);
                let domain_name = self.name(domain);
                let functions = self.node(tla::Kind::FunctionSet {
                    domain: domain_name,
                    range,
                });
                let map = self.fresh(ty.clone());
                let value = self.name(map);
                vec![Choice {
                    binders: vec![(domain, subsets), (map, functions)],
                    value,
                }]
            }
            Generator::FixedMap { .. } => unreachable!("a fixed domain is a state's own"),
            Generator::Tuple(elements, ty) => self
                .generated_product(elements.iter().collect())
                .into_iter()
                .map(|(binders, values)| Choice {
                    binders,
                    value: self.typed_tuple(values, ty),
                })
                .collect(),
            Generator::Record { fields } => {
                let names = fields
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect::<Vec<_>>();
                self.generated_product(fields.iter().map(|(_, field)| field).collect())
                    .into_iter()
                    .map(|(binders, values)| Choice {
                        binders,
                        value: self.node(tla::Kind::Record(
                            names.iter().cloned().zip(values).collect(),
                        )),
                    })
                    .collect()
            }
            Generator::Variants {
                owner,
                constructors,
            } => {
                let mut choices = Vec::new();
                for (constructor, fields) in constructors {
                    let names = fields
                        .iter()
                        .map(|(name, _)| name.clone())
                        .collect::<Vec<_>>();
                    for (binders, values) in
                        self.generated_product(fields.iter().map(|(_, field)| field).collect())
                    {
                        let fields = names.iter().cloned().zip(values).collect();
                        let value = self.typed_variant(*owner, constructor, fields);
                        choices.push(Choice { binders, value });
                    }
                }
                choices
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn generated_product(
        &mut self,
        parts: Vec<&Generator>,
    ) -> Vec<(Vec<(SymbolId, TlaId)>, Vec<TlaId>)> {
        let mut combinations = vec![(Vec::new(), Vec::new())];
        for part in parts {
            let choices = self.generated_choices(part);
            let mut next = Vec::new();
            for (binders, values) in &combinations {
                for choice in &choices {
                    let mut binders: Vec<(SymbolId, TlaId)> = binders.clone();
                    binders.extend(choice.binders.iter().copied());
                    let mut values: Vec<TlaId> = values.clone();
                    values.push(choice.value);
                    next.push((binders, values));
                }
            }
            combinations = next;
        }
        combinations
    }

    fn generated_set(&mut self, set: &ValueSet) -> TlaId {
        match set {
            ValueSet::Int => self.node(tla::Kind::Builtin(tla::Builtin::Int)),
            ValueSet::Bool => self.node(tla::Kind::Builtin(tla::Builtin::Boolean)),
            ValueSet::Range { low, high } => {
                let low = self.expression(*low);
                let high = self.expression(*high);
                self.node(tla::Kind::Binary(tla::Binary::Range, low, high))
            }
            ValueSet::Enum(owner) => self.name(*owner),
            ValueSet::Strings(literals) => self.string_literals(literals),
            ValueSet::Subsets(element) => {
                let element = self.generated_set(element);
                self.node(tla::Kind::Unary(tla::Unary::PowerSet, element))
            }
            ValueSet::Tuples(elements, ty) => {
                let binders = elements
                    .iter()
                    .map(|(set, element)| {
                        let domain = self.generated_set(set);
                        (self.fresh(element.clone()), domain)
                    })
                    .collect::<Vec<_>>();
                let names = binders
                    .iter()
                    .map(|(binder, _)| self.name(*binder))
                    .collect();
                let value = self.typed_tuple(names, ty);
                self.node(tla::Kind::SetMapCartesian { binders, value })
            }
            ValueSet::Records { fields } => {
                let fields = fields
                    .iter()
                    .map(|(name, set)| (name.clone(), self.generated_set(set)))
                    .collect();
                self.node(tla::Kind::RecordSet(fields))
            }
            ValueSet::Variants {
                owner,
                constructors,
            } => {
                let mut sets = Vec::new();
                for (constructor, fields) in constructors {
                    if fields.is_empty() {
                        let value = self.typed_variant(*owner, constructor, vec![]);
                        sets.push(self.node(tla::Kind::Set(vec![value])));
                        continue;
                    }
                    let binders = fields
                        .iter()
                        .map(|(_, set, ty)| {
                            let domain = self.generated_set(set);
                            (self.fresh(ty.clone()), domain)
                        })
                        .collect::<Vec<_>>();
                    let values = fields
                        .iter()
                        .zip(&binders)
                        .map(|((name, _, _), (binder, _))| (name.clone(), self.name(*binder)))
                        .collect();
                    let value = self.typed_variant(*owner, constructor, values);
                    sets.push(self.node(tla::Kind::SetMapCartesian { binders, value }));
                }
                sets.into_iter()
                    .reduce(|left, right| self.union(left, right))
                    .expect("a message has a constructor")
            }
        }
    }

    fn string_literals(&mut self, literals: &[String]) -> TlaId {
        let values = literals
            .iter()
            .map(|literal| self.node(tla::Kind::Literal(tla::Literal::String(literal.clone()))))
            .collect();
        self.node(tla::Kind::Set(values))
    }

    pub(super) fn string_closure_checks(&mut self) -> Vec<TlaId> {
        let literals = self
            .source
            .string_literals
            .iter()
            .cloned()
            .collect::<Vec<_>>();
        let mut checks = Vec::new();
        for state in string_closure_states(self.source) {
            self.origin = self.source.symbol(state).origin.clone();
            let ty = self.source.symbol(state).ty.clone().expect("state type");
            let value = self.name(state);
            checks.push(self.string_closure(&ty, value, &literals));
        }
        checks
    }

    fn string_closure(&mut self, ty: &ValueType, value: TlaId, literals: &[String]) -> TlaId {
        if !holds_string(self.source, ty) {
            return self.truth();
        }
        match ty {
            ValueType::String => {
                let set = self.string_literals(literals);
                self.contains(value, set)
            }
            ValueType::Set(element) => {
                let binder = self.fresh(element.as_ref().clone());
                let item = self.name(binder);
                let predicate = self.string_closure(element, item, literals);
                self.all(binder, value, predicate)
            }
            ValueType::List(element) => {
                let binder = self.fresh(ValueType::Int);
                let domain = self.domain(value);
                let index = self.name(binder);
                let item = self.node(tla::Kind::Index(value, index));
                let predicate = self.string_closure(element, item, literals);
                self.all(binder, domain, predicate)
            }
            ValueType::Map(key, element) => {
                let binder = self.fresh(key.as_ref().clone());
                let domain = self.domain(value);
                let name = self.name(binder);
                let entry = self.node(tla::Kind::Index(value, name));
                let keys = self.string_closure(key, name, literals);
                let values = self.string_closure(element, entry, literals);
                let predicate = self.node(tla::Kind::And(vec![keys, values]));
                self.all(binder, domain, predicate)
            }
            ValueType::Tuple(types) => {
                let clauses = types
                    .iter()
                    .enumerate()
                    .map(|(position, ty)| {
                        let index = self.node(tla::Kind::Literal(tla::Literal::Int(
                            (position + 1).to_string(),
                        )));
                        let item = self.node(tla::Kind::Index(value, index));
                        self.string_closure(ty, item, literals)
                    })
                    .collect();
                self.node(tla::Kind::And(clauses))
            }
            ValueType::Record(owner) => {
                let record = self.source.records[owner].clone();
                if !record.is_message() {
                    let clauses = record
                        .fields
                        .iter()
                        .map(|(field, ty)| {
                            let part = self.node(tla::Kind::Field(value, field.clone()));
                            self.string_closure(ty, part, literals)
                        })
                        .collect();
                    return self.node(tla::Kind::And(clauses));
                }
                let mut cases = Vec::new();
                for (constructor, fields) in &record.constructors {
                    let (condition, payload) = self.apalache_variant_payload(value, constructor);
                    let clauses = fields
                        .iter()
                        .map(|(field, ty)| {
                            let part = self.node(tla::Kind::Field(payload, field.clone()));
                            self.string_closure(ty, part, literals)
                        })
                        .collect();
                    let predicate = self.node(tla::Kind::And(clauses));
                    cases.push((Some(condition), predicate));
                }
                let fallback = self.truth();
                cases.push((None, fallback));
                self.node(tla::Kind::Case(cases))
            }
            _ => self.truth(),
        }
    }
}
