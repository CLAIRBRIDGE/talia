use super::*;

impl KeyProofs {
    pub(super) fn collect_after_expressions(&mut self, model: &source::Model) {
        use source::{DefinitionKind as D, ExprKind as E};
        let definitions: BTreeMap<_, _> = model
            .definitions
            .iter()
            .filter_map(|d| match &d.kind {
                D::Value(value) | D::Reach(value) | D::Function { body: value, .. } => {
                    Some((d.symbol, *value))
                }
                _ => None,
            })
            .collect();
        let mut pending: Vec<_> = model
            .expressions
            .iter()
            .filter_map(|e| {
                if let E::After(value) = e.kind {
                    Some(value)
                } else {
                    None
                }
            })
            .collect();
        while let Some(id) = pending.pop() {
            if !self.after_expressions.insert(id) {
                continue;
            }
            let mut symbol = |s: &SymbolId| {
                if let Some(value) = definitions.get(s) {
                    pending.push(*value);
                }
                if let Some(requires) = model.function_contracts.get(s).and_then(|c| c.requires) {
                    pending.push(requires);
                }
            };
            match &model.expression(id).kind {
                E::Name(s) | E::Operator(s) => symbol(s),
                E::Call(s, args) => {
                    symbol(s);
                    pending.extend(args);
                }
                E::Lambda { body, .. }
                | E::After(body)
                | E::Unary(_, body)
                | E::Field(body, _)
                | E::Position(body, _) => pending.push(*body),
                E::Binary(_, a, b) | E::Index(a, b) => pending.extend([*a, *b]),
                E::Apply(f, args) => {
                    pending.push(*f);
                    pending.extend(args);
                }
                E::Builtin(_, args) | E::Tuple(args) => pending.extend(args),
                E::Record(fields) | E::Message { fields, .. } => {
                    pending.extend(fields.iter().map(|(_, v)| *v));
                }
                E::RecordUpdate { source, fields } => {
                    pending.push(*source);
                    pending.extend(fields.iter().map(|(_, v)| *v));
                }
                E::MapLiteral(entries) => {
                    pending.extend(entries.iter().flat_map(|(k, v)| [*k, *v]));
                }
                E::MapUpdate {
                    source, entries, ..
                } => {
                    pending.push(*source);
                    pending.extend(entries.iter().flat_map(|(k, v)| [*k, *v]));
                }
                E::Map { binders, value } => {
                    pending.extend(binders.iter().map(|(_, d)| *d));
                    pending.push(*value);
                }
                E::SetFilter { binders, predicate } => {
                    pending.extend(binders.iter().map(|(_, d)| *d));
                    pending.push(*predicate);
                }
                E::SetMap {
                    binders,
                    value,
                    predicate,
                } => {
                    pending.extend(binders.iter().map(|(_, d)| *d));
                    pending.push(*value);
                    pending.extend(predicate);
                }
                E::Quant { domain, value, .. } => pending.extend([*domain, *value]),
                E::Case { value, arms } => {
                    pending.push(*value);
                    pending.extend(arms.iter().map(|(_, v)| *v));
                }
                E::Literal(_) | E::Prime(_) | E::Unreachable(_) => {}
            }
        }
    }
}
