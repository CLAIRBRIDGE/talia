use super::*;

pub(super) struct Analysis<'m> {
    pub(super) model: &'m core::Model,
    pub(super) definitions: Vec<Option<&'m DefinitionKind>>,
    pub(super) states: Vec<Option<usize>>,
}

impl Analysis<'_> {
    fn expression(&self, root: ExprId, reads: &mut Reads, bound: &[SymbolId]) -> Option<()> {
        self.expression_inner(root, reads, bound, false).map(|_| ())
    }

    fn expression_inner(
        &self,
        root: ExprId,
        reads: &mut Reads,
        bound: &[SymbolId],
        guards: bool,
    ) -> Option<bool> {
        let mut costly = false;
        let mut pending = vec![(root, 0, bound.to_vec())];
        let mut seen = HashSet::default();
        while let Some((id, depth, bound)) = pending.pop() {
            if depth > 128 {
                return None;
            }
            if !seen.insert((id, bound.clone())) {
                continue;
            }
            let mut add = |id| pending.push((id, depth + 1, bound.clone()));
            if self.model.inlined_requires.contains_key(&id) {
                return None;
            }
            let expression = self.model.expression(id);
            costly |= guards
                && matches!(
                    expression.kind,
                    ExprKind::Quant { .. }
                        | ExprKind::Map { .. }
                        | ExprKind::SetFilter { .. }
                        | ExprKind::SetMap { .. }
                        | ExprKind::MapLiteral(_)
                        | ExprKind::MapUpdate { .. }
                        | ExprKind::Builtin(
                            Builtin::MapSumOn
                                | Builtin::SetUnion
                                | Builtin::SetIntersect
                                | Builtin::SetDifference
                                | Builtin::SetIsSubset
                                | Builtin::SetSubsets
                                | Builtin::SetToList
                                | Builtin::SetMax
                                | Builtin::SetMin
                                | Builtin::MapInsert
                                | Builtin::MapKeys
                                | Builtin::MapInverse
                                | Builtin::MapToList
                                | Builtin::BagSum,
                            _
                        )
                );
            if let ExprKind::Binary(Binary::Equal | Binary::NotEqual, left, _) = expression.kind {
                costly |= guards
                    && matches!(
                        self.model.expression(left).ty,
                        ValueType::Set(_) | ValueType::Map(..)
                    );
            }
            match &expression.kind {
                ExprKind::Literal(_) => {}
                ExprKind::Name(symbol) => {
                    if let Some(slot) = self.states[symbol.0] {
                        reads.states.insert(slot);
                    } else if !bound.contains(symbol) {
                        reads.bindings.insert(symbol.0);
                        match self.definitions[symbol.0] {
                            Some(DefinitionKind::Value(body))
                                if self.model.symbol(*symbol).kind == SymbolKind::Derived =>
                            {
                                add(*body)
                            }
                            Some(DefinitionKind::Enum(_)) | None => {}
                            _ => return None,
                        }
                    }
                }
                ExprKind::Unary(Unary::Not | Unary::Neg, value)
                | ExprKind::Position(value, _)
                | ExprKind::Field(value, _) => add(*value),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    add(*left);
                    add(*right);
                }
                ExprKind::Builtin(
                    Builtin::ListFilter
                    | Builtin::ListMap
                    | Builtin::FoldSet
                    | Builtin::FoldFunctionOn
                    | Builtin::FoldFunction
                    | Builtin::SumBy
                    | Builtin::FoldList,
                    _,
                ) => return None,
                ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                    for value in values {
                        add(*value);
                    }
                }
                ExprKind::Record(_) | ExprKind::Message { .. } | ExprKind::RecordUpdate { .. } => {
                    return None;
                }
                ExprKind::MapLiteral(entries) => {
                    for (key, value) in entries {
                        add(*key);
                        add(*value);
                    }
                }
                ExprKind::MapUpdate {
                    source, entries, ..
                } => {
                    add(*source);
                    for (key, value) in entries {
                        add(*key);
                        add(*value);
                    }
                }
                ExprKind::Quant {
                    binder,
                    domain,
                    value,
                    ..
                } if guards => {
                    add(*domain);
                    let mut inner = bound.clone();
                    inner.push(*binder);
                    pending.push((*value, depth + 1, inner));
                }
                ExprKind::Map { binders, value }
                | ExprKind::SetFilter {
                    binders,
                    predicate: value,
                } if guards => {
                    let mut inner = bound.clone();
                    for (binder, domain) in binders {
                        pending.push((*domain, depth + 1, inner.clone()));
                        inner.push(*binder);
                    }
                    pending.push((*value, depth + 1, inner));
                }
                ExprKind::SetMap {
                    binders,
                    value,
                    predicate,
                } if guards => {
                    let mut inner = bound.clone();
                    for (binder, domain) in binders {
                        pending.push((*domain, depth + 1, inner.clone()));
                        inner.push(*binder);
                    }
                    pending.push((*value, depth + 1, inner.clone()));
                    if let Some(predicate) = predicate {
                        pending.push((*predicate, depth + 1, inner));
                    }
                }
                ExprKind::Case { value, arms } => {
                    add(*value);
                    for (pattern, value) in arms {
                        if !matches!(
                            pattern,
                            Pattern::Bool(_) | Pattern::Enum { .. } | Pattern::Otherwise
                        ) {
                            return None;
                        }
                        add(*value);
                    }
                }
                _ => return None,
            }
        }
        Some(costly)
    }

    pub(super) fn guard(&self, condition: ExprId) -> Option<Reads> {
        let mut reads = Reads::default();
        self.expression_inner(condition, &mut reads, &[], true)?
            .then_some(reads)
    }

    pub(super) fn write(&self, write: &Write) -> Option<Reads> {
        let mut reads = Reads::default();
        match write {
            Write::Keep(_) => return None,
            Write::Set { value, .. } => self.expression(*value, &mut reads, &[])?,
            Write::Uniform {
                binder,
                domain,
                value,
                ..
            } => {
                self.expression(*domain, &mut reads, &[])?;
                self.expression(*value, &mut reads, &[*binder])?;
            }
            Write::Entries { state, entries, .. } => {
                reads.states.insert(self.states[state.0]?);
                for entry in entries {
                    if let Some(guard) = entry.guard {
                        self.expression(guard, &mut reads, &[])?;
                    }
                    for key in &entry.keys {
                        self.expression(*key, &mut reads, &[])?;
                    }
                    self.expression(entry.value, &mut reads, &[])?;
                }
            }
        }
        Some(reads)
    }
}
