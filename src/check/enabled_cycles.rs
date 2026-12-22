use super::*;

impl Checker<'_> {
    pub(super) fn enabled_cycles(&self) -> Result<()> {
        fn collect(expression: &Expr, output: &mut Vec<(String, Span)>) {
            if let ExprKind::Call(callee, arguments) = &expression.kind
                && matches!(&callee.kind, ExprKind::Name(name) if name == "$enabled")
            {
                if let Some(target) = arguments.first().and_then(call_name) {
                    output.push((target, expression.span.clone()));
                }
                return;
            }
            match &expression.kind {
                ExprKind::Unary(_, value)
                | ExprKind::Parenthesized(value)
                | ExprKind::After(value)
                | ExprKind::Member(value, _)
                | ExprKind::Position(value, _) => collect(value, output),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    collect(left, output);
                    collect(right, output);
                }
                ExprKind::Call(callee, arguments) => {
                    collect(callee, output);
                    for argument in arguments {
                        collect(argument, output);
                    }
                }
                ExprKind::Tuple(values) => {
                    for value in values {
                        collect(value, output);
                    }
                }
                ExprKind::Record { copy, fields, .. } => {
                    if let Some(copy) = copy {
                        collect(copy, output);
                    }
                    for (_, value, _) in fields {
                        collect(value, output);
                    }
                }
                ExprKind::Slice(value, start, stop) => {
                    collect(value, output);
                    for bound in [start.as_deref(), stop.as_deref()].into_iter().flatten() {
                        collect(bound, output);
                    }
                }
                ExprKind::MapLiteral { spread, entries } => {
                    if let Some(spread) = spread {
                        collect(spread, output);
                    }
                    for (key, value) in entries {
                        collect(key, output);
                        collect(value, output);
                    }
                }
                ExprKind::Map { binders, value }
                | ExprKind::SetFilter {
                    binders,
                    predicate: value,
                }
                | ExprKind::ListFilter {
                    binders,
                    predicate: value,
                } => {
                    for binder in binders {
                        collect(&binder.domain, output);
                    }
                    block(value, output);
                }
                ExprKind::SetMap {
                    binders,
                    value,
                    predicate,
                }
                | ExprKind::ListMap {
                    binders,
                    value,
                    predicate,
                } => {
                    for binder in binders {
                        collect(&binder.domain, output);
                    }
                    if let Some(predicate) = predicate {
                        block(predicate, output);
                    }
                    collect(value, output);
                }
                ExprKind::Quant { domain, value, .. } => {
                    collect(domain, output);
                    block(value, output);
                }
                ExprKind::Lambda(_, _, value) | ExprKind::Temporal(_, value) => {
                    block(value, output)
                }
                ExprKind::Case(value, arms) => {
                    collect(value, output);
                    for (_, arm) in arms {
                        block(arm, output);
                    }
                }
                ExprKind::Int(_)
                | ExprKind::Bool(_)
                | ExprKind::String(_)
                | ExprKind::Unreachable(_)
                | ExprKind::Name(_)
                | ExprKind::Prime(_) => {}
            }
        }
        fn block(block: &Block, output: &mut Vec<(String, Span)>) {
            for (_, value) in &block.bindings {
                collect(value, output);
            }
            collect(&block.value, output);
        }
        fn statements(body_slice: &[Stmt], output: &mut Vec<(String, Span)>) {
            for statement in body_slice {
                match &statement.kind {
                    StmtKind::Require(value) | StmtKind::Invoke(value) => collect(value, output),
                    StmtKind::Assert { condition, .. } => block(condition, output),
                    StmtKind::Let(_, value) => collect(value, output),
                    StmtKind::Next(next) => {
                        for fragment in &next.fragments {
                            collect(fragment, output);
                        }
                    }
                    StmtKind::Choose { binder, body } => {
                        if let Some((_, _, domain, _)) = binder {
                            collect(domain, output);
                        }
                        statements(body, output);
                    }
                    StmtKind::Inline(body) => statements(body, output),
                    StmtKind::Init(_) | StmtKind::Write(_) => {}
                }
            }
        }
        let mut edges = BTreeMap::<String, Vec<(String, Span, Vec<String>)>>::new();
        for declaration in self.declarations {
            let body = match &declaration.kind {
                DeclKind::Action(_, body)
                | DeclKind::Branch(_, body)
                | DeclKind::Update(_, body)
                | DeclKind::Step(body) => body,
                _ => continue,
            };
            let mut targets = Vec::new();
            statements(body, &mut targets);
            edges.insert(
                declaration.name.clone(),
                targets
                    .into_iter()
                    .map(|(target, span)| (target, span, Vec::new()))
                    .collect(),
            );
        }
        let helpers = self
            .declarations
            .iter()
            .filter_map(|declaration| {
                let mut direct = Vec::new();
                match &declaration.kind {
                    DeclKind::Derived(value) => collect(value, &mut direct),
                    DeclKind::Fn(function) => block(&function.body, &mut direct),
                    _ => return None,
                }
                let dependencies = references(declaration)
                    .into_iter()
                    .filter(|name| {
                        self.indices.get(name).is_some_and(|index| {
                            matches!(
                                self.declarations[*index].kind,
                                DeclKind::Fn(_) | DeclKind::Derived(_)
                            )
                        })
                    })
                    .collect::<Vec<_>>();
                Some((declaration.name.clone(), (direct, dependencies)))
            })
            .collect::<BTreeMap<_, _>>();
        fn indirect_targets(
            name: &str,
            helpers: &BTreeMap<String, (Vec<(String, Span)>, Vec<String>)>,
            seen: &mut BTreeSet<String>,
            targets: &mut BTreeSet<String>,
            path: &mut Vec<String>,
            output: &mut Vec<(String, Span, Vec<String>)>,
        ) {
            if !seen.insert(name.into()) {
                return;
            }
            let Some((direct, dependencies)) = helpers.get(name) else {
                return;
            };
            path.push(name.into());
            for (target, span) in direct {
                if targets.insert(target.clone()) {
                    output.push((target.clone(), span.clone(), path.clone()));
                }
            }
            for dependency in dependencies {
                indirect_targets(dependency, helpers, seen, targets, path, output);
            }
            path.pop();
        }
        let mut summaries = BTreeMap::new();
        for declaration in self.declarations {
            if !matches!(
                declaration.kind,
                DeclKind::Action(..)
                    | DeclKind::Branch(..)
                    | DeclKind::Update(..)
                    | DeclKind::Step(_)
            ) {
                continue;
            }
            for reference in references(declaration) {
                if !self.indices.get(&reference).is_some_and(|index| {
                    matches!(
                        self.declarations[*index].kind,
                        DeclKind::Fn(_) | DeclKind::Derived(_)
                    )
                }) {
                    continue;
                }
                let summary = summaries.entry(reference.clone()).or_insert_with(|| {
                    let mut output = Vec::new();
                    indirect_targets(
                        &reference,
                        &helpers,
                        &mut BTreeSet::new(),
                        &mut BTreeSet::new(),
                        &mut Vec::new(),
                        &mut output,
                    );
                    output
                });
                for (target, span, path) in summary.iter().cloned() {
                    if target == declaration.name {
                        return Err(span.error(format!(
                            "{} cannot test whether it is itself enabled",
                            declaration.name
                        )));
                    }
                    edges
                        .entry(declaration.name.clone())
                        .or_default()
                        .push((target, span, path));
                }
            }
        }
        fn visit(
            name: &str,
            edges: &BTreeMap<String, Vec<(String, Span, Vec<String>)>>,
            active: &mut Vec<String>,
            active_paths: &mut Vec<Vec<String>>,
            done: &mut BTreeSet<String>,
        ) -> Result<()> {
            if done.contains(name) {
                return Ok(());
            }
            active.push(name.into());
            for (target, span, path) in edges.get(name).into_iter().flatten() {
                if let Some(position) = active.iter().position(|candidate| candidate == target) {
                    let cycle = active[position..]
                        .iter()
                        .cloned()
                        .chain(std::iter::once(target.clone()))
                        .collect::<Vec<_>>();
                    let clauses = cycle
                        .windows(2)
                        .zip(active_paths[position..].iter().chain(std::iter::once(path)))
                        .map(|(pair, path)| {
                            if path.is_empty() {
                                format!("{} requires enabled {}", pair[0], pair[1])
                            } else {
                                let mut clause = format!("{} requires {}", pair[0], path[0]);
                                for helper in &path[1..] {
                                    clause.push_str(&format!(", which uses {helper}"));
                                }
                                clause.push_str(&format!(", which tests enabled {}", pair[1]));
                                clause
                            }
                        })
                        .collect::<Vec<_>>();
                    let message = match clauses.as_slice() {
                        [only] => format!("enabled forms a cycle: {only}"),
                        [first, second] => {
                            format!("enabled forms a cycle: {first}, and {second}")
                        }
                        _ => format!(
                            "enabled forms a cycle: {}, and {}",
                            clauses[..clauses.len() - 1].join(", "),
                            clauses.last().unwrap()
                        ),
                    };
                    return Err(span.error(message));
                }
                if edges.contains_key(target) {
                    active_paths.push(path.clone());
                    visit(target, edges, active, active_paths, done)?;
                    active_paths.pop();
                }
            }
            active.pop();
            done.insert(name.into());
            Ok(())
        }
        let mut active = Vec::new();
        let mut active_paths = Vec::new();
        let mut done = BTreeSet::new();
        for name in edges.keys() {
            visit(name, &edges, &mut active, &mut active_paths, &mut done)?;
        }
        Ok(())
    }
}
