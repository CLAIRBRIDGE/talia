use super::*;

#[derive(Clone, Default)]
pub(super) struct SimpleKeys {
    nodes: HashMap<ExprId, Option<usize>>,
    shapes: HashMap<String, usize>,
}

impl<'a> Encoder<'a> {
    pub(super) fn simple_expression_key(&self, id: ExprId) -> Option<usize> {
        if let Some(key) = self.simple_keys.borrow().nodes.get(&id) {
            return *key;
        }
        let shape = crate::stack::maybe_grow(|| match &self.model.expression(id).kind {
            ExprKind::Literal(Literal::Int(value)) => Some(format!("int:{value}")),
            ExprKind::Literal(Literal::Bool(value)) => Some(format!("bool:{value}")),
            ExprKind::Literal(Literal::String(value)) => Some(format!("string:{value:?}")),
            ExprKind::Literal(Literal::Enum { owner, variant }) => {
                Some(format!("enum:{}:{variant:?}", owner.0))
            }
            ExprKind::Name(symbol) => Some(format!("name:{}", symbol.0)),
            ExprKind::Prime(symbol) => Some(format!("prime:{}", symbol.0)),
            ExprKind::After(value) => {
                Some(format!("after:({})", self.simple_expression_key(*value)?))
            }
            ExprKind::Unary(operator, value) => Some(format!(
                "unary:{operator:?}:({})",
                self.simple_expression_key(*value)?
            )),
            ExprKind::Binary(operator, left, right) => Some(format!(
                "binary:{operator:?}:({}):({})",
                self.simple_expression_key(*left)?,
                self.simple_expression_key(*right)?
            )),
            _ => None,
        });
        let mut keys = self.simple_keys.borrow_mut();
        let key = shape.map(|shape| {
            let next = keys.shapes.len();
            *keys.shapes.entry(shape).or_insert(next)
        });
        keys.nodes.insert(id, key);
        key
    }

    pub(super) fn boolean_chain(
        &mut self,
        root: ExprId,
        operator: Binary,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let mut pending = vec![root];
        let mut operands = Vec::new();
        let mut expanded = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !expanded.insert(id) {
                continue;
            }
            match self.model.expression(id).kind {
                ExprKind::Binary(candidate, left, right) if candidate == operator => {
                    pending.push(right);
                    pending.push(left);
                }
                _ => operands.push(id),
            }
        }

        let mut seen = HashMap::new();
        let mut terms = Vec::new();
        let mut next_active = active.to_string();
        let operand_count = operands.len();
        for (index, operand) in operands.into_iter().enumerate() {
            if let Some(key) = self.simple_expression_key(operand)
                && seen.insert(key, ()).is_some()
            {
                continue;
            }
            let term = self.expr(operand, depth, environment, &next_active)?;
            if index + 1 < operand_count {
                let condition = if operator == Binary::And {
                    and(&[next_active, term.text.clone()])
                } else {
                    and(&[next_active, format!("(not {})", term.text)])
                };
                if self.symbolic_binder_depth == 0 {
                    let prefix = format!("boolean_prefix_{}", self.next_fresh);
                    self.next_fresh += 1;
                    self.pending.push((prefix.clone(), "Bool".into()));
                    self.pending_assertions
                        .push(format!("(= {prefix} {condition})"));
                    next_active = prefix;
                } else {
                    next_active = condition;
                }
            }
            terms.push(term.text);
        }
        Ok(Term {
            text: if operator == Binary::And {
                and(&terms)
            } else {
                or(&terms)
            },
            ty: ValueType::Bool,
        })
    }
}
