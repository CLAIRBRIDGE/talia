use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Var(usize),
    Int,
    Bool,
    Str,
    Enum(usize),
    Set(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Seq(Box<Ty>),
    Tuple(Vec<Ty>),
    Record(BTreeMap<String, Ty>),
    Opt(Box<Ty>),
    Sum(usize),
}

pub const SHAPE: &str = "\u{1}shape";

#[derive(Clone, Default)]
pub struct Unifier {
    bound: Vec<Option<Ty>>,
    enum_alias: BTreeMap<usize, usize>,
}

impl Unifier {
    pub fn fresh(&mut self) -> Ty {
        self.bound.push(None);
        Ty::Var(self.bound.len() - 1)
    }

    pub fn enum_root(&self, mut index: usize) -> usize {
        while let Some(next) = self.enum_alias.get(&index) {
            index = *next;
        }
        index
    }

    pub fn resolve(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Var(var) => match &self.bound[*var] {
                Some(inner) => self.resolve(inner),
                None => ty.clone(),
            },
            Ty::Set(inner) => Ty::Set(Box::new(self.resolve(inner))),
            Ty::Seq(inner) => Ty::Seq(Box::new(self.resolve(inner))),
            Ty::Opt(inner) => Ty::Opt(Box::new(self.resolve(inner))),
            Ty::Map(key, value) => {
                Ty::Map(Box::new(self.resolve(key)), Box::new(self.resolve(value)))
            }
            Ty::Tuple(items) => Ty::Tuple(items.iter().map(|item| self.resolve(item)).collect()),
            Ty::Enum(index) => Ty::Enum(self.enum_root(*index)),
            Ty::Record(fields) => Ty::Record(
                fields
                    .iter()
                    .map(|(name, ty)| (name.clone(), self.resolve(ty)))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    pub fn head(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Var(var) => match &self.bound[*var] {
                Some(inner) => self.head(inner),
                None => ty.clone(),
            },
            Ty::Enum(index) => Ty::Enum(self.enum_root(*index)),
            other => other.clone(),
        }
    }

    fn occurs(&self, var: usize, ty: &Ty) -> bool {
        match self.head(ty) {
            Ty::Var(other) => other == var,
            Ty::Set(inner) | Ty::Seq(inner) | Ty::Opt(inner) => self.occurs(var, &inner),
            Ty::Map(key, value) => self.occurs(var, &key) || self.occurs(var, &value),
            Ty::Tuple(items) => items.iter().any(|item| self.occurs(var, item)),
            Ty::Record(fields) => fields.values().any(|item| self.occurs(var, item)),
            _ => false,
        }
    }

    fn last_var(&self, ty: &Ty) -> Option<usize> {
        let &Ty::Var(mut var) = ty else {
            return None;
        };
        while let Some(Ty::Var(next)) = &self.bound[var] {
            var = *next;
        }
        Some(var)
    }

    pub fn unify(&mut self, left: &Ty, right: &Ty) -> Result<(), String> {
        let (left_var, right_var) = (self.last_var(left), self.last_var(right));
        let (left, right) = (self.head(left), self.head(right));
        match (&left, &right) {
            (Ty::Var(a), Ty::Var(b)) if a == b => Ok(()),
            (Ty::Var(var), other) | (other, Ty::Var(var)) => {
                if self.occurs(*var, other) {
                    return Err("a value that contains itself".into());
                }
                let other_var = if matches!(left, Ty::Var(known) if known == *var) {
                    right_var
                } else {
                    left_var
                };
                self.bound[*var] = Some(match other_var {
                    Some(other_var) if other_var != *var => Ty::Var(other_var),
                    _ => other.clone(),
                });
                Ok(())
            }
            (Ty::Int, Ty::Int) | (Ty::Bool, Ty::Bool) | (Ty::Str, Ty::Str) => Ok(()),
            (Ty::Enum(a), Ty::Enum(b)) => {
                if a != b {
                    self.enum_alias.insert(*a.max(b), *a.min(b));
                }
                Ok(())
            }
            (Ty::Set(a), Ty::Set(b)) | (Ty::Seq(a), Ty::Seq(b)) | (Ty::Opt(a), Ty::Opt(b)) => {
                self.unify(a, b)
            }
            (Ty::Sum(a), Ty::Sum(b)) if a == b => Ok(()),
            (Ty::Sum(_), _) | (_, Ty::Sum(_)) => Err(format!(
                "a value of a declared sum type met as {}: the import writes a constructor only where the value meets a value of one constructor's kind in =, #, \\in, \\notin or a write, and the checked read only where an integer operator reads it",
                self.describe(if matches!(left, Ty::Sum(_)) {
                    &right
                } else {
                    &left
                })
            )),
            (Ty::Seq(element), Ty::Map(key, value)) | (Ty::Map(key, value), Ty::Seq(element))
                if (matches!(left, Ty::Map(..)) && left_var.is_some())
                    || (matches!(right, Ty::Map(..)) && right_var.is_some()) =>
            {
                self.unify(key, &Ty::Int)?;
                self.unify(element, value)?;
                let (map_var, seq_var) = if matches!(left, Ty::Map(..)) {
                    (left_var, right_var)
                } else {
                    (right_var, left_var)
                };
                let map_var = map_var.expect("the function is behind a variable");
                self.bound[map_var] = Some(match seq_var {
                    Some(seq_var) if seq_var != map_var => Ty::Var(seq_var),
                    _ => Ty::Seq(element.clone()),
                });
                Ok(())
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.unify(k1, k2)?;
                self.unify(v1, v2)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b) {
                    self.unify(x, y)?;
                }
                Ok(())
            }
            (Ty::Record(a), Ty::Record(b)) if a.keys().eq(b.keys()) => {
                for (x, y) in a.values().zip(b.values()) {
                    self.unify(x, y)?;
                }
                if let (Some(l), Some(r)) = (left_var, right_var)
                    && l != r
                {
                    self.bound[l] = Some(Ty::Var(r));
                }
                Ok(())
            }
            (Ty::Record(a), Ty::Record(b)) if left_var.is_some() && right_var.is_some() => {
                let mut merged = a.clone();
                for (field, ty) in b {
                    match merged.get(field).cloned() {
                        Some(known) => self.unify(&known, ty)?,
                        None => {
                            merged.insert(field.clone(), ty.clone());
                        }
                    }
                }
                merged.insert(SHAPE.to_string(), Ty::Str);
                let (Some(l), Some(r)) = (left_var, right_var) else {
                    unreachable!("both are variables")
                };
                self.bound[r] = Some(Ty::Record(merged));
                if l != r {
                    self.bound[l] = Some(Ty::Var(r));
                }
                Ok(())
            }
            (Ty::Opt(_), _) | (_, Ty::Opt(_)) => Err(format!(
                "a read of a value of a declared Option type as {}: the import writes the checked unwrap only where an operator reads the value as an integer, a set, a function or a record",
                self.describe(if matches!(left, Ty::Opt(_)) {
                    &right
                } else {
                    &left
                })
            )),
            _ => Err(format!(
                "one value has two kinds: {} and {}",
                self.describe(&left),
                self.describe(&right)
            )),
        }
    }

    pub fn describe(&self, ty: &Ty) -> String {
        match self.head(ty) {
            Ty::Var(_) => "unknown".into(),
            Ty::Int => "an integer".into(),
            Ty::Bool => "a Boolean".into(),
            Ty::Str => "a string".into(),
            Ty::Enum(_) => "a model value".into(),
            Ty::Set(_) => "a set".into(),
            Ty::Map(..) => "a function".into(),
            Ty::Seq(_) => "a sequence".into(),
            Ty::Opt(_) => "a value of a declared Option type".into(),
            Ty::Sum(_) => "a value of a declared sum type".into(),
            Ty::Tuple(items) => format!("a tuple of {}", items.len()),
            Ty::Record(fields) => {
                format!(
                    "a record with the fields {}",
                    fields
                        .keys()
                        .filter(|field| *field != SHAPE)
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
    }

    pub fn complete(&self, ty: &Ty) -> bool {
        match self.head(ty) {
            Ty::Var(_) => false,
            Ty::Set(inner) | Ty::Seq(inner) | Ty::Opt(inner) => self.complete(&inner),
            Ty::Map(key, value) => self.complete(&key) && self.complete(&value),
            Ty::Tuple(items) => items.iter().all(|item| self.complete(item)),
            Ty::Record(fields) => fields.values().all(|item| self.complete(item)),
            _ => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_and_a_sequence_do_not_unify() {
        let mut unifier = Unifier::default();
        let element = unifier.fresh();
        let map = Ty::Map(Box::new(Ty::Int), Box::new(Ty::Str));
        assert!(unifier.unify(&map, &Ty::Seq(Box::new(element))).is_err());
    }

    #[test]
    fn variables_take_the_first_binding() {
        let mut unifier = Unifier::default();
        let (a, b) = (unifier.fresh(), unifier.fresh());
        unifier.unify(&a, &Ty::Set(Box::new(b.clone()))).unwrap();
        unifier.unify(&b, &Ty::Int).unwrap();
        assert_eq!(unifier.resolve(&a), Ty::Set(Box::new(Ty::Int)));
        assert!(unifier.unify(&b, &Ty::Str).is_err());
    }
}
