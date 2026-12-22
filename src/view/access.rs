use super::*;

pub(super) struct AccessIndex {
    actions: BTreeMap<String, core::ActionId>,
    summaries: Vec<(BTreeSet<String>, BTreeSet<String>)>,
    expressions: usize,
    #[cfg(test)]
    visits: usize,
}

impl AccessIndex {
    pub(super) fn new(model: &core::Model, expander: &Expander<'_>) -> Self {
        let mut actions = BTreeMap::new();
        for definition in &model.definitions {
            if let core::DefinitionKind::Action { body, .. } = definition.kind {
                actions
                    .entry(model.symbol(definition.symbol).source_name.clone())
                    .or_insert(body);
            }
        }
        let expressions = model.expressions.len();
        let count = expressions + model.actions.len();
        #[cfg(test)]
        let mut visits = 0;
        let mut summaries = vec![(BTreeSet::new(), BTreeSet::new()); count];
        let mut parents = vec![Vec::new(); count];
        for (index, (reads, _)) in summaries[..expressions].iter_mut().enumerate() {
            #[cfg(test)]
            {
                visits += 1;
            }
            let mut children = Vec::new();
            expression_inputs(model, expander, core::ExprId(index), &mut children, reads);
            for child in children {
                parents[child.0].push(index);
            }
        }
        for (index, action) in model.actions.iter().enumerate() {
            #[cfg(test)]
            {
                visits += 1;
            }
            let parent = expressions + index;
            let mut child = |id: core::ExprId| parents[id.0].push(parent);
            let mut bodies = Vec::new();
            match &action.kind {
                core::ActionKind::Updates(updates) => {
                    for write in &updates.writes {
                        match write {
                            core::Write::Keep(_) => {}
                            core::Write::Set { state, value, .. } => {
                                summaries[parent]
                                    .1
                                    .insert(model.symbol(*state).source_name.clone());
                                child(*value);
                            }
                            core::Write::Uniform {
                                state,
                                domain,
                                value,
                                ..
                            } => {
                                summaries[parent]
                                    .1
                                    .insert(model.symbol(*state).source_name.clone());
                                child(*domain);
                                child(*value);
                            }
                            core::Write::Entries { state, entries, .. } => {
                                summaries[parent]
                                    .1
                                    .insert(model.symbol(*state).source_name.clone());
                                for entry in entries {
                                    for key in &entry.keys {
                                        child(*key);
                                    }
                                    child(entry.value);
                                }
                            }
                        }
                    }
                }
                core::ActionKind::Guard { condition, body }
                | core::ActionKind::Assert {
                    condition, body, ..
                } => {
                    child(*condition);
                    bodies.push(*body);
                }
                core::ActionKind::Choice(values) => bodies.extend(values),
                core::ActionKind::Bound { domain, body, .. } => {
                    child(*domain);
                    bodies.push(*body);
                }
                core::ActionKind::Invoke(symbol, arguments) => {
                    for argument in arguments {
                        child(*argument);
                    }
                    if let Some(body) = actions.get(&model.symbol(*symbol).source_name) {
                        bodies.push(*body);
                    }
                }
            }
            for body in bodies {
                parents[expressions + body.0].push(parent);
            }
        }
        let mut pending = std::collections::VecDeque::new();
        for (node, (reads, writes)) in summaries.iter().enumerate() {
            for name in reads {
                pending.push_back((node, false, name.clone()));
            }
            for name in writes {
                pending.push_back((node, true, name.clone()));
            }
        }
        while let Some((node, write, name)) = pending.pop_front() {
            for &parent in &parents[node] {
                let summary = if write {
                    &mut summaries[parent].1
                } else {
                    &mut summaries[parent].0
                };
                if summary.insert(name.clone()) {
                    pending.push_back((parent, write, name.clone()));
                }
            }
        }
        Self {
            actions,
            summaries,
            expressions,
            #[cfg(test)]
            visits,
        }
    }

    pub(super) fn action(&self, name: &str) -> Option<core::ActionId> {
        self.actions.get(name).copied()
    }
    pub(super) fn accesses(&self, id: core::ActionId) -> &(BTreeSet<String>, BTreeSet<String>) {
        &self.summaries[self.expressions + id.0]
    }
}

fn expression_inputs(
    model: &core::Model,
    expander: &Expander<'_>,
    id: core::ExprId,
    children: &mut Vec<core::ExprId>,
    reads: &mut BTreeSet<String>,
) {
    let mut child = |id| children.push(id);
    match &model.expression(id).kind {
        core::ExprKind::Name(symbol) | core::ExprKind::Prime(symbol) => {
            if model.symbol(*symbol).kind == core::SymbolKind::State {
                reads.insert(model.symbol(*symbol).source_name.clone());
            }
        }
        core::ExprKind::Operator(_) | core::ExprKind::Unreachable(_) => {}
        core::ExprKind::Lambda { body, .. } => child(*body),
        core::ExprKind::After(value) | core::ExprKind::Unary(_, value) => child(*value),
        core::ExprKind::Binary(_, left, right) | core::ExprKind::Index(left, right) => {
            child(*left);
            child(*right);
        }
        core::ExprKind::Field(record, _) => child(*record),
        core::ExprKind::Record(fields) | core::ExprKind::Message { fields, .. } => {
            for (_, value) in fields {
                child(*value);
            }
        }
        core::ExprKind::RecordUpdate { source, fields } => {
            child(*source);
            for (_, value) in fields {
                child(*value);
            }
        }
        core::ExprKind::MapLiteral(entries) => {
            for (key, value) in entries {
                child(*key);
                child(*value);
            }
        }
        core::ExprKind::MapUpdate {
            source, entries, ..
        } => {
            child(*source);
            for (key, value) in entries {
                child(*key);
                child(*value);
            }
        }
        core::ExprKind::Call(symbol, arguments) => {
            for argument in arguments {
                child(*argument);
            }
            if let Some(body) = expander.function_body(*symbol) {
                child(body);
            }
        }
        core::ExprKind::Apply(function, arguments) => {
            child(*function);
            for argument in arguments {
                child(*argument);
            }
        }
        core::ExprKind::Builtin(_, arguments) | core::ExprKind::Tuple(arguments) => {
            for argument in arguments {
                child(*argument);
            }
        }
        core::ExprKind::Map { binders, value } => {
            for (_, domain) in binders {
                child(*domain);
            }
            child(*value);
        }
        core::ExprKind::Quant { domain, value, .. } => {
            child(*domain);
            child(*value);
        }
        core::ExprKind::SetMap {
            binders,
            value,
            predicate,
        } => {
            for (_, domain) in binders {
                child(*domain);
            }
            if let Some(predicate) = predicate {
                child(*predicate);
            }
            child(*value);
        }
        core::ExprKind::SetFilter { binders, predicate } => {
            for (_, domain) in binders {
                child(*domain);
            }
            child(*predicate);
        }
        core::ExprKind::Position(value, _) => child(*value),
        core::ExprKind::Case { value, arms } => {
            child(*value);
            for (_, value) in arms {
                child(*value);
            }
        }
        core::ExprKind::Literal(_) => {}
    }
}

pub(super) fn resolved_paths(
    model: &core::Model,
    id: core::ActionId,
    index: &AccessIndex,
    memo: &mut BTreeMap<core::ActionId, Vec<ResolvedPath>>,
) -> Vec<ResolvedPath> {
    if let Some(paths) = memo.get(&id) {
        return paths.clone();
    }
    let paths = match &model.actions[id.0].kind {
        core::ActionKind::Updates(updates) => vec![ResolvedPath {
            guards: Vec::new(),
            writes: updates.writes.clone(),
            origin: Some(updates.origin.clone()),
            bindings: Vec::new(),
        }],
        core::ActionKind::Guard { condition, body } => {
            let mut paths = resolved_paths(model, *body, index, memo);
            for path in &mut paths {
                path.guards.insert(0, *condition);
            }
            paths
        }
        core::ActionKind::Assert { body, .. } => resolved_paths(model, *body, index, memo),
        core::ActionKind::Choice(bodies) => bodies
            .iter()
            .flat_map(|body| resolved_paths(model, *body, index, memo))
            .collect(),
        core::ActionKind::Bound { body, .. } => resolved_paths(model, *body, index, memo),
        core::ActionKind::Invoke(symbol, arguments) => {
            let name = &model.symbol(*symbol).source_name;
            let parameters = model
                .definitions
                .iter()
                .find_map(|definition| match &definition.kind {
                    core::DefinitionKind::Action { parameters, .. }
                        if model.symbol(definition.symbol).source_name == *name =>
                    {
                        Some(parameters.clone())
                    }
                    _ => None,
                })
                .unwrap_or_default();
            let mut paths = index
                .action(name)
                .map(|body| resolved_paths(model, body, index, memo))
                .unwrap_or_default();
            if parameters.len() == arguments.len() {
                for path in &mut paths {
                    path.bindings
                        .extend(parameters.iter().copied().zip(arguments.iter().copied()));
                }
            }
            paths
        }
    };
    memo.insert(id, paths.clone());
    paths
}

pub(super) fn step_paths(
    model: &core::Model,
    index: &AccessIndex,
    named: &BTreeSet<&str>,
) -> Vec<Vec<ResolvedPath>> {
    let steps: BTreeSet<core::SymbolId> = model
        .definitions
        .iter()
        .filter_map(|definition| match &definition.kind {
            core::DefinitionKind::Spec { step, .. } => Some(*step),
            _ => None,
        })
        .collect();
    steps
        .into_iter()
        .filter(|step| !named.contains(model.symbol(*step).source_name.as_str()))
        .filter_map(|step| index.action(&model.symbol(step).source_name))
        .map(|body| own_paths(model, body))
        .filter(|paths| {
            paths.iter().any(|path| {
                path.writes
                    .iter()
                    .any(|write| !matches!(write, core::Write::Keep(_)))
            })
        })
        .collect()
}

fn own_paths(model: &core::Model, id: core::ActionId) -> Vec<ResolvedPath> {
    match &model.actions[id.0].kind {
        core::ActionKind::Updates(updates) => vec![ResolvedPath {
            guards: Vec::new(),
            writes: updates.writes.clone(),
            origin: Some(updates.origin.clone()),
            bindings: Vec::new(),
        }],
        core::ActionKind::Guard { condition, body } => {
            let mut paths = own_paths(model, *body);
            for path in &mut paths {
                path.guards.insert(0, *condition);
            }
            paths
        }
        core::ActionKind::Assert { body, .. } | core::ActionKind::Bound { body, .. } => {
            own_paths(model, *body)
        }
        core::ActionKind::Choice(bodies) => bodies
            .iter()
            .flat_map(|body| own_paths(model, *body))
            .collect(),
        core::ActionKind::Invoke(..) => Vec::new(),
    }
}

pub(super) fn resolved_write_state<'a>(model: &'a core::Model, write: &core::Write) -> &'a str {
    let state = match write {
        core::Write::Keep(state) | core::Write::Set { state, .. } => *state,
        core::Write::Uniform { state, .. } | core::Write::Entries { state, .. } => *state,
    };
    &model.symbol(state).source_name
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn audit30_shared_helper_accesses_are_collected_once() {
        let mut source = "state x: Bool\ninit { x = False }\nfn f0() -> Bool { x }\n".to_string();
        for i in 1..24 {
            source.push_str(&format!(
                "fn f{i}() -> Bool {{ f{}() && f{}() }}\n",
                i - 1,
                i - 1
            ));
        }
        for i in 0..50 {
            source.push_str(&format!("action a{i} {{ next {{ x' = f23() }} }}\n"));
        }
        source.push_str("step { a0 }\n");
        let checked =
            crate::check::check(crate::parser::parse("access.tal", &source).unwrap()).unwrap();
        let model = resolve::resolve(&checked).unwrap();
        let index = AccessIndex::new(&model, &Expander::new(&model));
        for _ in 0..24 {
            for i in 0..50 {
                assert_eq!(
                    index.accesses(index.action(&format!("a{i}")).unwrap()),
                    &(BTreeSet::from(["x".into()]), BTreeSet::from(["x".into()]))
                );
            }
        }
        assert_eq!(index.visits, model.expressions.len() + model.actions.len());
    }
}
