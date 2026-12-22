use super::*;

impl Lowering<'_> {
    pub(super) fn temporal_constant(&self, value: TlaId) -> Option<bool> {
        use tla::{Kind as K, Literal as L, Unary as U};
        match &self.module.expressions[value.0].kind {
            K::Literal(L::Bool(value)) => Some(*value),
            K::Unary(U::Not, inner) => self.temporal_constant(*inner).map(|value| !value),
            K::Unary(U::Always | U::Eventually, inner) => self.temporal_constant(*inner),
            _ => None,
        }
    }

    pub(super) fn keep_positive_false_eventually(&mut self, root: TlaId) -> TlaId {
        self.fold_off_positive_paths(root, true, &mut Default::default())
    }

    fn fold_off_positive_paths(
        &mut self,
        id: TlaId,
        positive: bool,
        done: &mut std::collections::BTreeMap<(usize, bool), TlaId>,
    ) -> TlaId {
        use tla::{Binary as B, Kind as K, Unary as U};
        if let Some(result) = done.get(&(id.0, positive)) {
            return *result;
        }
        let mut kind = self.module.expressions[id.0].kind.clone();
        let result = match kind {
            K::Unary(U::Eventually, inner)
                if !positive && self.kept_false_eventually.contains(&id.0) =>
            {
                inner
            }
            K::Name(symbol) if !positive => {
                let value = self.module.definitions.iter().find_map(|definition| {
                    (definition.name == symbol && definition.parameters.is_empty())
                        .then_some(definition.value)
                });
                match value {
                    Some(value) => {
                        let folded = self.fold_off_positive_paths(value, false, done);
                        if folded == value { id } else { folded }
                    }
                    None => id,
                }
            }
            _ => {
                let (all, right_only) = match &kind {
                    K::Unary(U::Always | U::Eventually, _) | K::And(_) | K::Or(_) => (true, false),
                    K::Binary(B::Implies, _, _) => (false, true),
                    _ => (false, false),
                };
                let keeps = |position: usize| all || (right_only && position == 1);
                let mut inner = Vec::new();
                super::sharing::children(&mut kind, |child| inner.push(*child));
                let folded: Vec<TlaId> = inner
                    .iter()
                    .enumerate()
                    .map(|(position, child)| {
                        let path = positive && keeps(position);
                        self.fold_off_positive_paths(*child, path, done)
                    })
                    .collect();
                if folded == inner {
                    id
                } else {
                    let mut next = folded.into_iter();
                    super::sharing::children(&mut kind, |child| *child = next.next().unwrap());
                    self.node(kind)
                }
            }
        };
        done.insert((id.0, positive), result);
        result
    }

    pub(super) fn special_temporal(&mut self, kind: source::ExprKind) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Prime(symbol) => self.prime(symbol),
            E::Unary(outer @ (source::Unary::Always | source::Unary::Eventually), value) => {
                let persistent = outer == source::Unary::Eventually;
                let E::Unary(inner, step) = self.source.expression(value).kind.clone() else {
                    return None;
                };
                let expected = if persistent {
                    source::Unary::Always
                } else {
                    source::Unary::Eventually
                };
                if inner != expected
                    || self.source.expression(step).effect.base != source::Level::Action
                {
                    return None;
                }
                let frame = self.frame?;
                let action = self.expression(step);
                let frame = self.name(frame);
                self.node(tla::Kind::TemporalStep {
                    persistent,
                    action,
                    frame,
                })
            }
            E::After(value) => {
                let value = self.expression(value);
                self.node(tla::Kind::After(value))
            }
            E::Unary(source::Unary::Not, value) => {
                if self.simplify_temporal_negation
                    && self.source.expression(value).effect.base == source::Level::Temporal
                {
                    match self.source.expression(value).kind.clone() {
                        E::Unary(source::Unary::Not, inner)
                            if matches!(
                                &self.source.expression(inner).kind,
                                E::Unary(source::Unary::Always | source::Unary::Eventually, _)
                            ) =>
                        {
                            return Some(self.expression(inner));
                        }
                        E::Unary(
                            op @ (source::Unary::Always | source::Unary::Eventually),
                            body,
                        ) => {
                            if let E::Unary(source::Unary::Not, inner) =
                                self.source.expression(body).kind.clone()
                            {
                                let lowered = self.expression(inner);
                                return Some(if op == source::Unary::Always {
                                    self.eventually(inner, lowered)
                                } else {
                                    self.always(lowered)
                                });
                            }
                        }
                        _ => {}
                    }
                }

                let E::Builtin(builtin, arguments) = self.source.expression(value).kind.clone()
                else {
                    return None;
                };
                match builtin {
                    B::SetContains => {
                        let set = self.expression(arguments[0]);
                        let item = self.expression(arguments[1]);
                        self.node(tla::Kind::Binary(tla::Binary::NotIn, item, set))
                    }
                    B::MapContains => {
                        let map = self.expression(arguments[0]);
                        let key = self.expression(arguments[1]);
                        let domain = self.domain(map);
                        self.node(tla::Kind::Binary(tla::Binary::NotIn, key, domain))
                    }
                    B::ListContains => {
                        let sequence = self.expression(arguments[0]);
                        let wanted = self.expression(arguments[1]);
                        let binder = self.fresh(ValueType::Int);
                        let domain = if self.apalache {
                            self.domain(sequence)
                        } else {
                            let one = self.node(tla::Kind::Literal(tla::Literal::Int("1".into())));
                            let length = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                            let length = self.node(tla::Kind::Call(length, vec![sequence]));
                            self.node(tla::Kind::Binary(tla::Binary::Range, one, length))
                        };
                        let index = self.name(binder);
                        let item = self.node(tla::Kind::Index(sequence, index));
                        let values = self.node(tla::Kind::SetMap {
                            binders: vec![(binder, domain)],
                            value: item,
                            predicate: None,
                        });
                        self.node(tla::Kind::Binary(tla::Binary::NotIn, wanted, values))
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some(result)
    }
}
