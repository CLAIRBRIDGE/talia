use super::*;

#[derive(Clone, Copy)]
struct Edge {
    target: usize,
    guard: Option<(CoreExprId, bool)>,
}

impl KeyProofs {
    pub(super) fn infer_nonempty_lists(&mut self, model: &source::Model) {
        use source::{ActionKind as A, DefinitionKind as D, ExprKind as E, Write as W};
        let offset = model.expressions.len();
        let mut edges = vec![Vec::new(); offset + model.actions.len()];
        let mut incoming = vec![false; edges.len()];
        let mut roots = Vec::new();
        for (index, expression) in model.expressions.iter().enumerate() {
            let mut add = |id: CoreExprId, guard| {
                edges[index].push(Edge {
                    target: id.0,
                    guard,
                });
                incoming[id.0] = true;
            };
            match &expression.kind {
                E::Literal(_) | E::Name(_) | E::Operator(_) | E::Prime(_) | E::Unreachable(_) => {}
                E::Lambda { body, .. } | E::After(body) => {
                    add(*body, None);
                    roots.push(body.0);
                }
                E::Unary(_, value) | E::Field(value, _) | E::Position(value, _) => {
                    add(*value, None)
                }
                E::Binary(_, left, right) | E::Index(left, right) => {
                    add(*left, None);
                    add(*right, None);
                }
                E::Call(_, args) | E::Builtin(_, args) | E::Tuple(args) => {
                    for arg in args {
                        add(*arg, None);
                    }
                }
                E::Apply(function, args) => {
                    add(*function, None);
                    for arg in args {
                        add(*arg, None);
                    }
                }
                E::Record(fields) | E::Message { fields, .. } => {
                    for (_, value) in fields {
                        add(*value, None);
                    }
                }
                E::RecordUpdate { source, fields } => {
                    add(*source, None);
                    for (_, value) in fields {
                        add(*value, None);
                    }
                }
                E::MapLiteral(entries) => {
                    for (key, value) in entries {
                        add(*key, None);
                        add(*value, None);
                    }
                }
                E::MapUpdate {
                    source, entries, ..
                } => {
                    add(*source, None);
                    for (key, value) in entries {
                        add(*key, None);
                        add(*value, None);
                    }
                }
                E::Map { binders, value }
                | E::SetFilter {
                    binders,
                    predicate: value,
                } => {
                    for (_, domain) in binders {
                        add(*domain, None);
                    }
                    add(*value, None);
                }
                E::SetMap {
                    binders,
                    value,
                    predicate,
                } => {
                    for (_, domain) in binders {
                        add(*domain, None);
                    }
                    add(*value, None);
                    if let Some(predicate) = predicate {
                        add(*predicate, None);
                    }
                }
                E::Quant { domain, value, .. } => {
                    add(*domain, None);
                    add(*value, None);
                }
                E::Case { value, arms } => {
                    add(*value, None);
                    for (pattern, arm) in arms {
                        let guard = match pattern {
                            source::Pattern::Bool(truth) => Some((*value, *truth)),
                            _ => None,
                        };
                        add(*arm, guard);
                    }
                }
            }
        }
        for (index, action) in model.actions.iter().enumerate() {
            let node = offset + index;
            let mut add = |target: usize, guard| {
                edges[node].push(Edge { target, guard });
                incoming[target] = true;
            };
            match &action.kind {
                A::Guard { condition, body } => {
                    add(condition.0, None);
                    add(offset + body.0, Some((*condition, true)));
                }
                A::Assert {
                    condition, body, ..
                } => {
                    add(condition.0, None);
                    add(offset + body.0, None);
                }
                A::Choice(bodies) => {
                    for body in bodies {
                        add(offset + body.0, None);
                    }
                }
                A::Bound { domain, body, .. } => {
                    add(domain.0, None);
                    add(offset + body.0, None);
                }
                A::Invoke(_, args) => {
                    for arg in args {
                        add(arg.0, None);
                    }
                }
                A::Updates(updates) => {
                    for write in &updates.writes {
                        match write {
                            W::Keep(_) => {}
                            W::Set { value, .. } => add(value.0, None),
                            W::Uniform { domain, value, .. } => {
                                add(domain.0, None);
                                add(value.0, None);
                            }
                            W::Entries { entries, .. } => {
                                for entry in entries {
                                    if let Some(guard) = entry.guard {
                                        add(guard.0, None);
                                    }
                                    for key in &entry.keys {
                                        add(key.0, None);
                                    }
                                    add(entry.value.0, None);
                                }
                            }
                        }
                    }
                }
            }
        }
        for definition in &model.definitions {
            match &definition.kind {
                D::Value(value)
                | D::Assume(value)
                | D::Reach(value)
                | D::Function { body: value, .. } => roots.push(value.0),
                D::Action { body, .. } | D::Init(body) => roots.push(offset + body.0),
                D::Spec {
                    fairness,
                    action_constraints,
                    ..
                } => {
                    roots.extend(action_constraints.iter().map(|id| id.0));
                    for clause in fairness {
                        roots.extend(clause.arguments.iter().map(|id| id.0));
                        roots.extend(clause.bounds.iter().map(|(_, id)| id.0));
                    }
                }
                D::Enum(_) => {}
            }
        }
        roots.extend(model.fixed_domains.iter().map(|(_, id)| id.0));
        fn refinement_roots(refinement: &source::Refinement, roots: &mut Vec<usize>) {
            use source::Refinement as R;
            match refinement {
                R::None => {}
                R::Range { low, high, .. } => roots.extend([low.0, high.0]),
                R::Set(value) | R::List(value) => refinement_roots(value, roots),
                R::Map(key, value) => {
                    refinement_roots(key, roots);
                    refinement_roots(value, roots);
                }
                R::Tuple(values) => {
                    for value in values {
                        refinement_roots(value, roots);
                    }
                }
                R::Constructors(constructors) => {
                    for value in constructors.values().flatten() {
                        refinement_roots(value, roots);
                    }
                }
            }
        }
        for refinement in model
            .refinements
            .values()
            .chain(model.result_refinements.values())
        {
            refinement_roots(refinement, &mut roots);
        }
        for record in model.records.values() {
            for refinement in record
                .field_refinements
                .iter()
                .chain(record.constructor_refinements.values().flatten())
            {
                refinement_roots(refinement, &mut roots);
            }
        }
        roots.extend(
            model
                .ranges
                .iter()
                .flat_map(|range| [range.low.0, range.high.0]),
        );
        roots.extend(
            model
                .inlined_requires
                .values()
                .flatten()
                .map(|r| r.condition.0),
        );
        roots.extend(model.function_contracts.values().flat_map(|c| {
            [c.requires, c.decreases]
                .into_iter()
                .flatten()
                .map(|id| id.0)
        }));
        roots.extend(
            incoming
                .iter()
                .enumerate()
                .filter_map(|(i, used)| (!used).then_some(i)),
        );
        let mut facts: Vec<Option<Vec<CoreExprId>>> = vec![None; edges.len()];
        let mut pending = Vec::new();
        for root in roots {
            if facts[root].is_none() {
                facts[root] = Some(Vec::new());
                pending.push(root);
            }
        }
        while let Some(node) = pending.pop() {
            let before = facts[node].as_ref().unwrap().clone();
            for edge in &edges[node] {
                let mut next = before.clone();
                if let Some((guard, truth)) = edge.guard {
                    self.nonempty_guard(model, guard, truth, &mut next, 64);
                }
                next.sort();
                next.dedup();
                let changed = if let Some(existing) = &mut facts[edge.target] {
                    let old = existing.len();
                    existing.retain(|a| next.iter().any(|b| self.same(model, *a, *b, 64)));
                    old != existing.len()
                } else {
                    facts[edge.target] = Some(next);
                    true
                };
                if changed {
                    pending.push(edge.target);
                }
            }
        }
        for (index, expression) in model.expressions.iter().enumerate() {
            let E::Builtin(
                source::Builtin::ListFirst | source::Builtin::ListRest | source::Builtin::ListIndex,
                args,
            ) = &expression.kind
            else {
                continue;
            };
            let id = CoreExprId(index);
            if !self.after_expressions.contains(&id)
                && facts[index].as_ref().is_some_and(|facts| {
                    facts
                        .iter()
                        .any(|sequence| self.same(model, *sequence, args[0], 64))
                })
            {
                self.nonempty_lists.insert(id);
            }
        }
    }

    fn nonempty_guard(
        &self,
        model: &source::Model,
        id: CoreExprId,
        truth: bool,
        facts: &mut Vec<CoreExprId>,
        fuel: usize,
    ) {
        use source::{Binary as B, Builtin as F, ExprKind as E, Unary as U};
        if fuel == 0 {
            return;
        }
        match &model.expression(id).kind {
            E::Unary(U::Not, value) => self.nonempty_guard(model, *value, !truth, facts, fuel - 1),
            E::Binary(B::And, a, b) if truth => {
                self.nonempty_guard(model, *a, truth, facts, fuel - 1);
                self.nonempty_guard(model, *b, truth, facts, fuel - 1);
            }
            E::Builtin(F::ListIsEmpty, args) if !truth => facts.push(args[0]),
            E::Binary(op @ (B::Equal | B::NotEqual), a, b) if truth == (*op == B::NotEqual) => {
                let empty = |id| {
                    matches!(&model.expression(id).kind,
                    E::Builtin(F::ListEmpty | F::ListOf, args) if args.is_empty())
                };
                if empty(*a) {
                    facts.push(*b);
                }
                if empty(*b) {
                    facts.push(*a);
                }
            }
            _ => {}
        }
    }
}
