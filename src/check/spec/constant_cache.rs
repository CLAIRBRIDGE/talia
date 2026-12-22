use super::*;
use std::cell::RefCell;

type Cached = (ConstantValue, BTreeSet<String>);

pub(in crate::check) struct ConstantEvaluator<'a> {
    declarations: BTreeMap<&'a str, &'a Decl>,
    authored_calls: &'a BTreeSet<Span>,
    values: RefCell<BTreeMap<(String, ConstantEnv), Cached>>,
    reads: RefCell<Vec<BTreeSet<String>>>,
}

impl<'a> ConstantEvaluator<'a> {
    pub(in crate::check) fn new(model: &'a Checked) -> Self {
        let mut declarations = BTreeMap::new();
        for declaration in &model.declarations {
            declarations
                .entry(declaration.name.as_str())
                .or_insert(declaration);
        }
        Self {
            declarations,
            authored_calls: &model.authored_calls,
            values: RefCell::default(),
            reads: RefCell::default(),
        }
    }

    pub(super) fn authored_call(&self, call: &Expr) -> bool {
        self.authored_calls.contains(&call.span)
    }

    pub(super) fn declaration(&self, name: &str) -> Option<&'a Decl> {
        self.declarations.get(name).copied()
    }

    pub(super) fn touch(&self, name: &str) {
        if let Some(reads) = self.reads.borrow_mut().last_mut() {
            reads.insert(name.to_string());
        }
    }

    pub(super) fn constant(
        &self,
        name: &str,
        expression: &Expr,
        environment: &ConstantEnv,
        active: &mut BTreeSet<String>,
    ) -> std::result::Result<ConstantValue, ConstantError> {
        self.touch(name);
        if active.contains(name) {
            return Err(ConstantError::Unknown);
        }
        let key = (name.to_string(), environment.clone());
        let cached = self
            .values
            .borrow()
            .get(&key)
            .filter(|(_, reads)| reads.is_disjoint(active))
            .cloned();
        if let Some((value, reads)) = cached {
            if let Some(parent) = self.reads.borrow_mut().last_mut() {
                parent.extend(reads);
            }
            return Ok(value);
        }
        self.reads
            .borrow_mut()
            .push(BTreeSet::from([name.to_string()]));
        active.insert(name.to_string());
        let result = constant_value(expression, self, environment, active);
        active.remove(name);
        let reads = self.reads.borrow_mut().pop().unwrap();
        if let Some(parent) = self.reads.borrow_mut().last_mut() {
            parent.extend(reads.clone());
        }
        if let Ok(value) = &result {
            self.values.borrow_mut().insert(key, (value.clone(), reads));
        }
        result
    }
}
