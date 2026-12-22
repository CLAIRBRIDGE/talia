use super::*;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn type_predicate(&mut self, ty: ValueType, value: TlaId) -> TlaId {
        use generated::DataType as G;
        if let ValueType::Record(owner) = ty.clone() {
            let record = self.source.records[&owner].clone();
            if record.is_message() {
                if self.apalache {
                    return self.node(tla::Kind::Literal(tla::Literal::Bool(true)));
                }
                let mut variants = Vec::new();
                for (constructor, fields) in record.constructors {
                    let domain = self.node(tla::Kind::Unary(tla::Unary::Domain, value));
                    let names = std::iter::once("tag".to_string())
                        .chain(fields.iter().map(|(name, _)| name.clone()))
                        .map(|name| self.node(tla::Kind::Literal(tla::Literal::String(name))))
                        .collect();
                    let expected = self.node(tla::Kind::Set(names));
                    let mut clauses = vec![self.equal(domain, expected)];
                    let tag = self.node(tla::Kind::Field(value, "tag".into()));
                    let expected_tag =
                        self.node(tla::Kind::Literal(tla::Literal::String(constructor)));
                    clauses.push(self.equal(tag, expected_tag));
                    for (name, field_type) in fields {
                        let field = self.node(tla::Kind::Field(value, name));
                        clauses.push(self.type_predicate(field_type, field));
                    }
                    variants.push(self.node(tla::Kind::And(clauses)));
                }
                return self.node(tla::Kind::Or(variants));
            }
            let domain = self.node(tla::Kind::Unary(tla::Unary::Domain, value));
            let names = record
                .fields
                .iter()
                .map(|(name, _)| self.node(tla::Kind::Literal(tla::Literal::String(name.clone()))))
                .collect();
            let expected = self.node(tla::Kind::Set(names));
            let mut clauses = vec![self.equal(domain, expected)];
            for (name, field_type) in record.fields {
                let field = self.node(tla::Kind::Field(value, name));
                clauses.push(self.type_predicate(field_type, field));
            }
            return self.node(tla::Kind::And(clauses));
        }
        if let ValueType::Tuple(elements) = ty.clone() {
            let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
            let length = self.node(tla::Kind::Literal(tla::Literal::Int(
                elements.len().to_string(),
            )));
            let expected_domain = self.node(tla::Kind::Binary(tla::Binary::Range, one, length));
            let actual_domain = self.node(tla::Kind::Unary(tla::Unary::Domain, value));
            let mut clauses = vec![self.equal(actual_domain, expected_domain)];
            for (position, element) in elements.iter().cloned().enumerate() {
                let index = self.node(tla::Kind::Literal(tla::Literal::Int(
                    (position + 1).to_string(),
                )));
                let item = self.node(tla::Kind::Index(value, index));
                clauses.push(self.type_predicate(element, item));
            }
            return self.node(tla::Kind::And(clauses));
        }
        if let ValueType::List(element) = ty.clone() {
            let binder = self.fresh(ValueType::Int);
            let actual_domain = self.node(tla::Kind::Unary(tla::Unary::Domain, value));
            let domain = if self.apalache {
                actual_domain
            } else {
                let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                let length = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                let length = self.node(tla::Kind::Call(length, vec![value]));
                self.node(tla::Kind::Binary(tla::Binary::Range, one, length))
            };
            let index = self.name(binder);
            let item = self.node(tla::Kind::Index(value, index));
            let predicate = self.type_predicate(element.as_ref().clone(), item);
            let elements = self.node(tla::Kind::Quant {
                universal: true,
                binder,
                domain,
                value: predicate,
            });
            if self.apalache {
                return elements;
            }
            let shape = self.equal(actual_domain, domain);
            return self.node(tla::Kind::And(vec![shape, elements]));
        }
        let pattern = match ty {
            ValueType::Variable(_) => unreachable!("state interfaces have complete types"),
            ValueType::Int => G::Int,
            ValueType::Bool => G::Bool,
            ValueType::String => G::String,
            ValueType::Enum(symbol) => G::Enumeration { symbol },
            ValueType::Set(element) => {
                let binder = self.fresh(element.as_ref().clone());
                let id = TypeId(self.types.len());
                self.types.push(element.as_ref().clone());
                G::Set {
                    binder,
                    element: id,
                }
            }
            ValueType::Map(key, element) => {
                let binder = self.fresh(key.as_ref().clone());
                let kid = TypeId(self.types.len());
                self.types.push(key.as_ref().clone());
                let vid = TypeId(self.types.len());
                self.types.push(element.as_ref().clone());
                G::Map {
                    binder,
                    key: kid,
                    value: vid,
                }
            }
            ValueType::Tuple(_) => unreachable!("tuple type handled structurally"),
            ValueType::Record(_) | ValueType::List(_) => {
                unreachable!("records and lists are not map keys")
            }
            ValueType::Function(..) => unreachable!("functions are not map keys"),
        };
        generated::constructor_type_ok(self, &pattern, value)
    }

    pub(super) fn default_value(&mut self, ty: &ValueType) -> TlaId {
        self.default_on(ty, &mut Vec::new())
    }

    fn default_on(&mut self, ty: &ValueType, path: &mut Vec<SymbolId>) -> TlaId {
        match ty {
            ValueType::Variable(_) if self.apalache => self.unused_value(ty),
            ValueType::Variable(_) => unreachable!("lookup result types are complete"),
            ValueType::Int => self.zero(),
            ValueType::Bool => self.falsehood(),
            ValueType::String | ValueType::Enum(_) => {
                let empty = self.text(String::new());
                self.string(empty)
            }
            ValueType::Set(_) => self.empty_collection(ty),
            ValueType::Map(key, value) => self.empty_map_on(key, value, path),
            ValueType::Tuple(values) => {
                let values = values
                    .iter()
                    .map(|value| self.default_on(value, path))
                    .collect();
                self.typed_tuple(values, ty)
            }
            ValueType::Record(owner) => {
                let Some(constructor) = self.source.value_constructor(*owner, path).cloned() else {
                    return self.unused_value(ty);
                };
                let record = &self.source.records[owner];
                let fields = record.constructors[&constructor].clone();
                let message = record.is_message();
                path.push(*owner);
                let mut values = fields
                    .into_iter()
                    .map(|(field, ty)| (field, self.default_on(&ty, path)))
                    .collect::<Vec<_>>();
                path.pop();
                if !message {
                    return self.node(tla::Kind::Record(values));
                }
                if self.apalache {
                    return self.typed_variant(*owner, &constructor, values);
                }
                let tag = self.node(tla::Kind::Literal(tla::Literal::String(constructor)));
                values.insert(0, ("tag".into(), tag));
                self.node(tla::Kind::Record(values))
            }
            ValueType::List(_) => self.empty_collection(ty),
            ValueType::Function(..) => unreachable!("function values have no data default"),
        }
    }

    fn unused_value(&mut self, ty: &ValueType) -> TlaId {
        let binder = self.fresh(ty.clone());
        let domain = self.node(tla::Kind::Set(vec![]));
        let predicate = self.truth();
        self.node(tla::Kind::Choose {
            binder,
            domain,
            predicate,
        })
    }

    pub(super) fn empty_collection(&mut self, ty: &ValueType) -> TlaId {
        let raw = |this: &mut Self, ty: &ValueType| match ty {
            ValueType::Set(_) => this.node(tla::Kind::Set(vec![])),
            ValueType::List(_) => this.node(tla::Kind::Tuple(vec![])),
            _ => unreachable!("empty collection type"),
        };
        if !self.apalache {
            return raw(self, ty);
        }
        fn concrete(ty: &ValueType) -> ValueType {
            ty.fold(|node, children: &[ValueType]| match node {
                ValueType::Variable(_) => ValueType::Bool,
                ValueType::Set(_) => ValueType::Set(Arc::new(children[0].clone())),
                ValueType::List(_) => ValueType::List(Arc::new(children[0].clone())),
                ValueType::Map(..) => {
                    ValueType::Map(Arc::new(children[0].clone()), Arc::new(children[1].clone()))
                }
                ValueType::Tuple(_) => ValueType::tuple(children.to_vec()),
                _ => node.clone(),
            })
        }
        let ty = match ty {
            ValueType::List(_) => ty.clone(),
            _ => concrete(ty),
        };
        if let Some(symbol) = self
            .empty_collections
            .iter()
            .find_map(|(existing, symbol)| (existing == &ty).then_some(*symbol))
        {
            return self.name(symbol);
        }
        let kind = match &ty {
            ValueType::Set(_) => "Set",
            ValueType::List(_) => "Seq",
            _ => unreachable!("empty collection type"),
        };
        let name = format!("TaliaEmpty{kind}_{}", self.empty_collections.len());
        let symbol = self.special(&name, Some(ty.clone()));
        let value = raw(self, &ty);
        self.define(symbol, vec![], value, false, false);
        self.empty_collections.push((ty, symbol));
        self.name(symbol)
    }

    pub(super) fn empty_map(&mut self, key: &ValueType, value: &ValueType) -> TlaId {
        self.empty_map_on(key, value, &mut Vec::new())
    }

    fn empty_map_on(
        &mut self,
        key: &ValueType,
        value: &ValueType,
        path: &mut Vec<SymbolId>,
    ) -> TlaId {
        let binder = self.fresh(key.clone());
        if !self.apalache
            && (!key.complete() || !value.complete() || !self.source.has_value(key, path))
        {
            let domain = self.node(tla::Kind::Set(vec![]));
            let value = self.zero();
            return self.node(tla::Kind::Map {
                binders: vec![(binder, domain)],
                value,
            });
        }
        let key = self.default_on(key, path);
        let left = self.node(tla::Kind::Set(vec![key]));
        let right = self.node(tla::Kind::Set(vec![key]));
        let domain = self.difference(left, right);
        let value = self.default_on(value, path);
        self.node(tla::Kind::Map {
            binders: vec![(binder, domain)],
            value,
        })
    }
}
