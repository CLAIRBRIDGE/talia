use super::*;
use crate::explore::Value;
pub(super) struct Context<'a, 'v> {
    pub model: &'a Model,
    pub checked: &'a Checked,
    pub explorer: &'a Explorer<'v>,
    pub capacity: Option<usize>,
    pub scenario: &'a str,
}
impl Context<'_, '_> {
    fn int(&self, expr: ExprId) -> Option<i64> {
        match self.explorer.bound_constant(self.scenario, expr).ok()? {
            Value::Int(n) => Some(n),
            _ => None,
        }
    }
    fn range(&self, low: ExprId, high: ExprId) -> Option<Nat> {
        Some(
            arithmetic::endpoint(self, low, 0)?
                .inclusive_size(arithmetic::endpoint(self, high, 0)?),
        )
    }
    pub fn domain(&self, expr: ExprId, depth: usize) -> Option<Nat> {
        if depth > 256 {
            return None;
        }
        match &self.model.expression(expr).kind {
            ExprKind::Name(symbol) => {
                if let Some(DefinitionKind::Value(value)) = self
                    .model
                    .definitions
                    .iter()
                    .find(|d| d.symbol == *symbol)
                    .map(|d| &d.kind)
                {
                    return self.domain(*value, depth + 1);
                }
            }
            ExprKind::Binary(Binary::Range, low, high) => return self.range(*low, *high),
            ExprKind::Builtin(Builtin::Range, args) => return self.range(args[0], args[1]),
            ExprKind::Builtin(Builtin::SetSubsets, args) => {
                return Some(Nat::from(2).pow(&self.domain(args[0], depth + 1)?));
            }
            ExprKind::Builtin(Builtin::ListBounded, args) => {
                return Some(
                    self.domain(args[0], depth + 1)?
                        .lists(u64::try_from(self.int(args[1])?).ok()?),
                );
            }
            _ => {}
        }
        match self.explorer.bound_constant(self.scenario, expr).ok()? {
            Value::Set(values) => Some(Nat::from(values.len() as u128)),
            _ => None,
        }
    }
    pub fn size(
        &self,
        ty: &ValueType,
        refinement: &Refinement,
        visiting: &mut BTreeSet<SymbolId>,
    ) -> Option<Nat> {
        self.size_memo(
            ty,
            refinement,
            visiting,
            &mut std::collections::BTreeMap::new(),
        )
    }

    pub fn size_memo(
        &self,
        ty: &ValueType,
        refinement: &Refinement,
        visiting: &mut BTreeSet<SymbolId>,
        memo: &mut std::collections::BTreeMap<
            (ValueType, Refinement, BTreeSet<SymbolId>),
            Option<Nat>,
        >,
    ) -> Option<Nat> {
        let key = (ty.clone(), refinement.clone(), visiting.clone());
        if let Some(value) = memo.get(&key) {
            return value.clone();
        }
        let result = (|| match ty {
            ValueType::Bool => Some(Nat::from(2)),
            ValueType::Int => match refinement {
                Refinement::Range { low, high, .. } => self.range(*low, *high),
                _ => None,
            },
            ValueType::Enum(owner) => Some(Nat::from(
                self.checked
                    .enums
                    .get(&self.model.symbol(*owner).source_name)?
                    .len() as u128,
            )),
            ValueType::Set(value) => {
                let sub = match refinement {
                    Refinement::Set(sub) => sub.as_ref(),
                    _ => &Refinement::None,
                };
                Some(Nat::from(2).pow(&self.size_memo(value, sub, visiting, memo)?))
            }
            ValueType::List(value) => {
                if self.capacity == Some(0) {
                    return Some(Nat::from(1));
                }
                let sub = match refinement {
                    Refinement::List(sub) => sub.as_ref(),
                    _ => &Refinement::None,
                };
                Some(
                    self.size_memo(value, sub, visiting, memo)?
                        .lists(self.capacity? as u64),
                )
            }
            ValueType::Map(key, value) => {
                let (k, v) = match refinement {
                    Refinement::Map(k, v) => (k.as_ref(), v.as_ref()),
                    _ => (&Refinement::None, &Refinement::None),
                };
                let keys = self.size_memo(key, k, visiting, memo)?;
                if keys.is_zero() {
                    Some(Nat::from(1))
                } else {
                    Some(self.size_memo(value, v, visiting, memo)?.pow(&keys))
                }
            }
            ValueType::Tuple(values) => {
                let mut product = Nat::from(1);
                for (i, value) in values.iter().enumerate() {
                    let sub = match refinement {
                        Refinement::Tuple(sub) => sub.get(i).unwrap_or(&Refinement::None),
                        _ => &Refinement::None,
                    };
                    product = product.mul(&self.size_memo(value, sub, visiting, memo)?);
                }
                Some(product)
            }
            ValueType::Record(owner) => {
                if !visiting.insert(*owner) {
                    return None;
                }
                let record = &self.model.records[owner];
                let mut sum = Nat::from(0);
                let result = (|| {
                    for (name, fields) in &record.constructors {
                        let refs = match refinement {
                            Refinement::Constructors(constructors) => constructors.get(name),
                            _ => record.constructor_refinements.get(name),
                        };
                        let mut product = Nat::from(1);
                        for (i, (_, ty)) in fields.iter().enumerate() {
                            let refinement =
                                refs.and_then(|r| r.get(i)).unwrap_or(&Refinement::None);
                            product = product.mul(&self.size_memo(ty, refinement, visiting, memo)?);
                        }
                        sum = sum.add(&product);
                    }
                    Some(sum)
                })();
                visiting.remove(owner);
                result
            }
            _ => None,
        })();
        memo.insert(key, result.clone());
        result
    }
}
