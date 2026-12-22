use super::*;

impl Lowering<'_> {
    pub(super) fn runtime_reads(&self, id: TlaId, prime: bool) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            if !seen.insert(id.0) {
                continue;
            }
            let mut kind = self.module.expressions[id.0].kind.clone();
            match kind {
                tla::Kind::Prime(_) | tla::Kind::After(_) if prime => return true,
                tla::Kind::Enabled(_) if prime => continue,
                tla::Kind::Name(symbol) if !prime && self.source.states.contains(&symbol) => {
                    return true;
                }
                tla::Kind::Name(symbol) => pending.extend(
                    self.module
                        .definitions
                        .iter()
                        .filter(|definition| definition.name == symbol)
                        .map(|definition| definition.value),
                ),
                _ => {}
            }
            super::sharing::children(&mut kind, |child| pending.push(*child));
        }
        false
    }

    pub(super) fn runtime_symbols_in(
        &self,
        id: TlaId,
        symbols: &mut std::collections::BTreeSet<SymbolId>,
        expressions: &mut std::collections::BTreeSet<usize>,
    ) {
        if !expressions.insert(id.0) {
            return;
        }
        let mut visit = |id| self.runtime_symbols_in(id, symbols, expressions);
        match &self.module.expressions[id.0].kind {
            tla::Kind::Name(symbol) | tla::Kind::Prime(symbol) => {
                symbols.insert(*symbol);
            }
            tla::Kind::After(value)
            | tla::Kind::Unary(_, value)
            | tla::Kind::Enabled(value)
            | tla::Kind::Field(value, _) => visit(*value),
            tla::Kind::Binary(_, left, right)
            | tla::Kind::Index(left, right)
            | tla::Kind::FunctionSet {
                domain: left,
                range: right,
            }
            | tla::Kind::Stutter {
                action: left,
                frame: right,
            }
            | tla::Kind::TemporalStep {
                action: left,
                frame: right,
                ..
            }
            | tla::Kind::Fairness {
                action: left,
                frame: right,
                ..
            } => {
                visit(*left);
                visit(*right);
            }
            tla::Kind::And(values)
            | tla::Kind::Or(values)
            | tla::Kind::Tuple(values)
            | tla::Kind::Set(values) => {
                for value in values {
                    visit(*value);
                }
            }
            tla::Kind::Record(fields) | tla::Kind::RecordSet(fields) => {
                for (_, value) in fields {
                    visit(*value);
                }
            }
            tla::Kind::FunctionLiteral(fields) => {
                for (key, value) in fields {
                    visit(*key);
                    visit(*value);
                }
            }
            tla::Kind::Except { source, fields } => {
                visit(*source);
                for (_, value) in fields {
                    visit(*value);
                }
            }
            tla::Kind::FunctionExcept { source, entries } => {
                visit(*source);
                for (keys, value) in entries {
                    for key in keys {
                        visit(*key);
                    }
                    visit(*value);
                }
            }
            tla::Kind::Call(function, arguments) => {
                visit(*function);
                for argument in arguments {
                    visit(*argument);
                }
            }
            tla::Kind::If { condition, yes, no } => {
                visit(*condition);
                visit(*yes);
                visit(*no);
            }
            tla::Kind::Map { binders, value } | tla::Kind::SetMapCartesian { binders, value } => {
                for (_, domain) in binders {
                    visit(*domain);
                }
                visit(*value);
            }
            tla::Kind::SetFilter {
                domain, predicate, ..
            } => {
                visit(*domain);
                visit(*predicate);
            }
            tla::Kind::SetMap {
                binders,
                value,
                predicate,
            } => {
                for (_, domain) in binders {
                    visit(*domain);
                }
                visit(*value);
                if let Some(predicate) = predicate {
                    visit(*predicate);
                }
            }
            tla::Kind::Quant { domain, value, .. } => {
                visit(*domain);
                visit(*value);
            }
            tla::Kind::Choose {
                domain, predicate, ..
            } => {
                visit(*domain);
                visit(*predicate);
            }
            tla::Kind::Case(arms) => {
                for (condition, value) in arms {
                    if let Some(condition) = condition {
                        visit(*condition);
                    }
                    visit(*value);
                }
            }
            tla::Kind::Let { bindings, value } => {
                for (_, binding) in bindings {
                    visit(*binding);
                }
                visit(*value);
            }
            tla::Kind::LetOperator { body, value, .. }
            | tla::Kind::LetFunction { body, value, .. } => {
                visit(*body);
                visit(*value);
                if let tla::Kind::LetFunction { domain, .. } = &self.module.expressions[id.0].kind {
                    visit(*domain);
                }
            }
            tla::Kind::Lambda { body, .. } => visit(*body),
            tla::Kind::Literal(_) | tla::Kind::Builtin(_) => {}
        }
    }

    pub(super) fn hoist_runtime_dependencies(
        &mut self,
        roots: &[TlaId],
        init: Option<SymbolId>,
        step: Option<SymbolId>,
    ) {
        let Some(anchor) =
            self.module.definitions.iter().position(|definition| {
                Some(definition.name) == init || Some(definition.name) == step
            })
        else {
            return;
        };
        let definitions = self
            .module
            .definitions
            .iter()
            .map(|definition| (definition.name, definition.value))
            .collect::<std::collections::BTreeMap<_, _>>();
        let mut required = std::collections::BTreeSet::new();
        let mut expressions = std::collections::BTreeSet::new();
        for root in roots {
            self.runtime_symbols_in(*root, &mut required, &mut expressions);
        }
        let mut pending = required.iter().copied().collect::<Vec<_>>();
        while let Some(symbol) = pending.pop() {
            let Some(value) = definitions.get(&symbol) else {
                continue;
            };
            let mut discovered = std::collections::BTreeSet::new();
            self.runtime_symbols_in(*value, &mut discovered, &mut expressions);
            for dependency in discovered {
                if required.insert(dependency) {
                    pending.push(dependency);
                }
            }
        }
        let definitions = std::mem::take(&mut self.module.definitions);
        let (mut hoisted, mut rest) = (Vec::new(), Vec::new());
        for (index, definition) in definitions.into_iter().enumerate() {
            if index > anchor
                && required.contains(&definition.name)
                && Some(definition.name) != init
                && Some(definition.name) != step
            {
                hoisted.push((index, definition));
            } else {
                rest.push((index, definition));
            }
        }
        let insertion = rest.partition_point(|(index, _)| *index < anchor);
        rest.splice(insertion..insertion, hoisted);
        self.module.definitions = rest.into_iter().map(|(_, definition)| definition).collect();
    }

    pub(super) fn runtime_condition(&mut self, id: TlaId) -> TlaId {
        let result = self.runtime_condition_node(id);
        if result != id
            && let Some((condition, body)) = self.runtime_guards.get(&id.0).copied()
        {
            let condition = self.runtime_condition(condition);
            let body = self.runtime_condition(body);
            self.runtime_guards.insert(result.0, (condition, body));
        }
        result
    }

    fn runtime_condition_node(&mut self, id: TlaId) -> TlaId {
        let node = self.module.expressions[id.0].clone();
        match node.kind {
            tla::Kind::Unary(tla::Unary::Domain, value) => {
                if let tla::Kind::Map { binders, .. } =
                    self.module.expressions[value.0].kind.clone()
                    && let [(_, domain)] = binders.as_slice()
                {
                    return self.runtime_condition(*domain);
                }
                let value = self.runtime_condition(value);
                self.node(tla::Kind::Unary(tla::Unary::Domain, value))
            }
            tla::Kind::Unary(operator, value) => {
                let value = self.runtime_condition(value);
                self.node(tla::Kind::Unary(operator, value))
            }
            tla::Kind::Binary(operator, left, right) => {
                let left = self.runtime_condition(left);
                let right = self.runtime_condition(right);
                self.node(tla::Kind::Binary(operator, left, right))
            }
            tla::Kind::And(values) => {
                let values = values
                    .into_iter()
                    .map(|value| self.runtime_condition(value))
                    .collect();
                self.node(tla::Kind::And(values))
            }
            tla::Kind::Or(values) => {
                let values = values
                    .into_iter()
                    .map(|value| self.runtime_condition(value))
                    .collect();
                self.node(tla::Kind::Or(values))
            }
            tla::Kind::If { condition, yes, no } => {
                let condition = self.runtime_condition(condition);
                let yes = self.runtime_condition(yes);
                let no = self.runtime_condition(no);
                self.node(tla::Kind::If { condition, yes, no })
            }
            _ => id,
        }
    }
}
