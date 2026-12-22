use crate::ast::{Block, Decl, DeclKind, Expr, ExprKind, Next, Pattern, Stmt, StmtKind};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MessageFlow {
    pub state: String,
    pub constructor: String,
    pub producers: Vec<String>,
    pub readers: Vec<Reader>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Reader {
    pub kind: &'static str,
    pub name: String,
    pub how: &'static str,
}

impl MessageFlow {
    pub fn consumers(&self) -> Vec<&str> {
        self.readers
            .iter()
            .filter(|reader| reader.kind == "action" && !self.producers.contains(&reader.name))
            .map(|reader| reader.name.as_str())
            .collect()
    }

    pub fn properties(&self) -> Vec<&str> {
        self.readers
            .iter()
            .filter(|reader| reader.kind == "property")
            .map(|reader| reader.name.as_str())
            .collect()
    }
}

struct Context<'a> {
    fns: BTreeMap<&'a str, &'a Block>,
    updates: BTreeMap<&'a str, &'a [Stmt]>,
    constructors: BTreeSet<&'a str>,
    states: &'a BTreeSet<String>,
}

type Uses = BTreeSet<(String, String)>;
type Reads = BTreeSet<(String, String, &'static str)>;

pub fn message_flows(source: &[Decl], states: &BTreeSet<String>) -> Vec<MessageFlow> {
    let context = Context {
        fns: source
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Fn(function) => Some((declaration.name.as_str(), &function.body)),
                _ => None,
            })
            .collect(),
        updates: source
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Update(_, body) => Some((declaration.name.as_str(), body.as_slice())),
                _ => None,
            })
            .collect(),
        constructors: source
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Message(constructors) => Some(constructors),
                _ => None,
            })
            .flatten()
            .map(|constructor| constructor.name.as_str())
            .collect(),
        states,
    };
    if context.constructors.is_empty() {
        return Vec::new();
    }
    let mut flows = BTreeMap::<
        (String, String),
        (
            BTreeSet<String>,
            BTreeMap<(&'static str, String), &'static str>,
        ),
    >::new();
    let read = |flows: &mut BTreeMap<_, (BTreeSet<String>, BTreeMap<_, _>)>,
                reads: Reads,
                kind: &'static str,
                name: &str| {
        for (state, constructor, how) in reads {
            let how_now = flows
                .entry((state, constructor))
                .or_default()
                .1
                .entry((kind, name.to_string()))
                .or_insert(how);
            if how == "takes" {
                *how_now = "takes";
            }
        }
    };
    for declaration in source {
        match &declaration.kind {
            DeclKind::Action(_, body) | DeclKind::Branch(_, body) => {
                let mut reads = Reads::new();
                let mut sends = Uses::new();
                context.statements(body, &mut reads, &mut sends, &mut BTreeSet::new());
                read(&mut flows, reads, "action", &declaration.name);
                for key in sends {
                    flows
                        .entry(key)
                        .or_default()
                        .0
                        .insert(declaration.name.clone());
                }
            }
            DeclKind::Property(kind, body)
                if kind == "invariant" || kind == "reach" || kind == "temporal" =>
            {
                let mut reads = Reads::new();
                let mut visiting = BTreeSet::new();
                for (_, binding) in &body.bindings {
                    context.expression(binding, &mut reads, &mut Uses::new(), &mut visiting);
                }
                context.expression(&body.value, &mut reads, &mut Uses::new(), &mut visiting);
                read(&mut flows, reads, "property", &declaration.name);
            }
            _ => {}
        }
    }
    flows.retain(|_, (producers, readers)| {
        !producers.is_empty() || readers.keys().any(|(kind, _)| *kind == "action")
    });
    let order = source
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Message(constructors) => Some(constructors),
            _ => None,
        })
        .flatten()
        .enumerate()
        .map(|(index, constructor)| (constructor.name.as_str(), index))
        .collect::<BTreeMap<_, _>>();
    let mut flows = flows
        .into_iter()
        .map(|((state, constructor), (producers, readers))| MessageFlow {
            state,
            constructor,
            producers: producers.into_iter().collect(),
            readers: readers
                .into_iter()
                .map(|((kind, name), how)| Reader { kind, name, how })
                .collect(),
        })
        .collect::<Vec<_>>();
    flows.sort_by_key(|flow| {
        (
            flow.state.clone(),
            order
                .get(flow.constructor.as_str())
                .copied()
                .unwrap_or(usize::MAX),
        )
    });
    flows
}

impl Context<'_> {
    fn statements(
        &self,
        body: &[Stmt],
        reads: &mut Reads,
        sends: &mut Uses,
        visiting: &mut BTreeSet<String>,
    ) {
        for statement in body {
            match &statement.kind {
                StmtKind::Require(expression)
                | StmtKind::Let(_, expression)
                | StmtKind::Invoke(expression) => {
                    self.expression(expression, reads, sends, visiting)
                }
                StmtKind::Assert { condition, .. } => {
                    for (_, expression) in &condition.bindings {
                        self.expression(expression, reads, sends, visiting);
                    }
                    self.expression(&condition.value, reads, sends, visiting);
                }
                StmtKind::Choose { binder, body } => {
                    if let Some((_, pattern, domain, _)) = binder {
                        self.binder(pattern.as_ref(), domain, reads, "takes");
                        self.expression(domain, reads, sends, visiting);
                    }
                    self.statements(body, reads, sends, visiting);
                }
                StmtKind::Inline(body) => self.statements(body, reads, sends, visiting),
                StmtKind::Next(next) => self.next(next, reads, sends, visiting),
                StmtKind::Write(update) => {
                    self.sent(&update.target, &update.value, sends);
                    self.expression(&update.value, reads, sends, visiting);
                }
                StmtKind::Init(_) => {}
            }
        }
    }

    fn next(
        &self,
        next: &Next,
        reads: &mut Reads,
        sends: &mut Uses,
        visiting: &mut BTreeSet<String>,
    ) {
        for update in &next.updates {
            self.sent(&update.target, &update.value, sends);
            self.expression(&update.value, reads, sends, visiting);
        }
        for fragment in &next.fragments {
            self.expression(fragment, reads, sends, visiting);
        }
    }

    fn sent(&self, target: &Expr, value: &Expr, sends: &mut Uses) {
        let Some(state) = root_state(target, self.states) else {
            return;
        };
        walk(value, &mut |expression| {
            let constructor = match &expression.kind {
                ExprKind::Record { constructor, .. } => Some(constructor),
                ExprKind::Call(callee, _) if matches!(&callee.unparenthesized().kind, ExprKind::Name(name) if self.constructors.contains(name.as_str())) =>
                {
                    let ExprKind::Name(name) = &callee.unparenthesized().kind else {
                        unreachable!("named constructor call")
                    };
                    Some(name)
                }
                _ => None,
            };
            if let Some(constructor) = constructor
                && self.constructors.contains(constructor.as_str())
            {
                sends.insert((state.clone(), constructor.clone()));
            }
        });
    }

    fn binder(
        &self,
        pattern: Option<&Pattern>,
        domain: &Expr,
        reads: &mut Reads,
        how: &'static str,
    ) {
        if let Some(Pattern::Tuple(elements)) = pattern {
            for element in elements {
                self.binder(Some(element), domain, reads, how);
            }
            return;
        }
        let Some(Pattern::Constructor { name, .. }) = pattern else {
            return;
        };
        if !self.constructors.contains(name.as_str()) {
            return;
        }
        if let Some(state) = domain_state(domain, self.states) {
            reads.insert((state, name.clone(), how));
        }
    }

    fn expression(
        &self,
        expression: &Expr,
        reads: &mut Reads,
        sends: &mut Uses,
        visiting: &mut BTreeSet<String>,
    ) {
        let mut calls = Vec::new();
        walk(expression, &mut |expression| match &expression.kind {
            ExprKind::Quant {
                pattern, domain, ..
            } => self.binder(pattern.as_ref(), domain, reads, "reads"),
            ExprKind::Map { binders, .. }
            | ExprKind::SetFilter { binders, .. }
            | ExprKind::SetMap { binders, .. } => {
                for binder in binders {
                    self.binder(binder.pattern.as_ref(), &binder.domain, reads, "reads");
                }
            }
            ExprKind::Call(callee, _) => {
                if let ExprKind::Name(name) = &callee.unparenthesized().kind {
                    calls.push(name.clone());
                }
            }
            _ => {}
        });
        for name in calls {
            if !visiting.insert(name.clone()) {
                continue;
            }
            if let Some(body) = self.fns.get(name.as_str()) {
                for (_, binding) in &body.bindings {
                    self.expression(binding, reads, sends, visiting);
                }
                self.expression(&body.value, reads, sends, visiting);
            } else if let Some(body) = self.updates.get(name.as_str()) {
                self.statements(body, reads, sends, visiting);
            }
            visiting.remove(&name);
        }
    }
}

fn root_state(target: &Expr, states: &BTreeSet<String>) -> Option<String> {
    match &target.unparenthesized().kind {
        ExprKind::Name(name) | ExprKind::Prime(name) if states.contains(name) => Some(name.clone()),
        ExprKind::Index(root, _) | ExprKind::Member(root, _) => root_state(root, states),
        _ => None,
    }
}

fn domain_state(domain: &Expr, states: &BTreeSet<String>) -> Option<String> {
    let mut found = None;
    walk(domain, &mut |expression| {
        if found.is_none()
            && let ExprKind::Name(name) = &expression.kind
            && states.contains(name)
        {
            found = Some(name.clone());
        }
    });
    found
}

pub fn walk(expression: &Expr, visit: &mut impl FnMut(&Expr)) {
    visit(expression);
    let block = |block: &Block, visit: &mut dyn FnMut(&Expr)| {
        for (_, binding) in &block.bindings {
            walk_dyn(binding, visit);
        }
        walk_dyn(&block.value, visit);
    };
    match &expression.kind {
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
        ExprKind::After(value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Unary(_, value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => walk(value, visit),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            walk(left, visit);
            walk(right, visit);
        }
        ExprKind::Slice(value, start, stop) => {
            walk(value, visit);
            for bound in [start.as_deref(), stop.as_deref()].into_iter().flatten() {
                walk(bound, visit);
            }
        }
        ExprKind::Call(callee, arguments) => {
            walk(callee, visit);
            for argument in arguments {
                walk(argument, visit);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                walk(value, visit);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                walk(copy, visit);
            }
            for (_, value, _) in fields {
                walk(value, visit);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                walk(spread, visit);
            }
            for (key, value) in entries {
                walk(key, visit);
                walk(value, visit);
            }
        }
        ExprKind::Map { binders, value } => {
            for binder in binders {
                walk(&binder.domain, visit);
            }
            block(value, visit);
        }
        ExprKind::Quant { domain, value, .. } => {
            walk(domain, visit);
            block(value, visit);
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            for binder in binders {
                walk(&binder.domain, visit);
            }
            block(predicate, visit);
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
                walk(&binder.domain, visit);
            }
            if let Some(predicate) = predicate {
                block(predicate, visit);
            }
            walk(value, visit);
        }
        ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => block(body, visit),
        ExprKind::Case(value, arms) => {
            walk(value, visit);
            for (_, body) in arms {
                block(body, visit);
            }
        }
    }
}

fn walk_dyn(expression: &Expr, visit: &mut dyn FnMut(&Expr)) {
    walk(expression, &mut |expression| visit(expression));
}
