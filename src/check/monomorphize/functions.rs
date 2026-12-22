use super::*;

pub(super) fn function_values(
    declaration: &Decl,
    substitutions: &BTreeMap<String, Ty>,
    templates: &BTreeMap<String, Decl>,
    checked: &Checked,
    types: &mut Types,
) -> Vec<(String, Ty, String)> {
    struct Collector<'a> {
        substitutions: &'a BTreeMap<String, Ty>,
        templates: &'a BTreeMap<String, Decl>,
        checked: &'a Checked,
        types: &'a mut Types,
        values: BTreeMap<(String, String, String), Ty>,
    }

    impl Collector<'_> {
        fn value(&mut self, name: &str, ty: Ty) {
            if !self.templates.contains_key(name) {
                return;
            }
            let source_key = type_key(ty, &self.checked.types);
            let actual = instantiate_type(ty, self.substitutions, self.types);
            let scheme = self.checked.globals[name];
            if self.types.complete(actual)
                && !self.types.contains_generic(actual)
                && function_instance(scheme, actual, self.types)
            {
                self.values
                    .entry((name.to_string(), type_key(actual, self.types), source_key))
                    .or_insert(actual);
            }
        }

        fn block(&mut self, block: &Block) {
            for (_, value) in &block.bindings {
                self.expression(value);
            }
            self.expression(&block.value);
        }

        fn binders(&mut self, binders: &[Binder]) {
            for binder in binders {
                self.expression(&binder.domain);
            }
        }

        fn statements(&mut self, statements: &[Stmt]) {
            for statement in statements {
                match &statement.kind {
                    StmtKind::Require(value)
                    | StmtKind::Let(_, value)
                    | StmtKind::Invoke(value) => self.expression(value),
                    StmtKind::Assert { condition, .. } => self.block(condition),
                    StmtKind::Next(next) => {
                        for update in &next.updates {
                            self.expression(&update.target);
                            self.expression(&update.value);
                            if let Some(guard) = &update.guard {
                                self.expression(guard);
                            }
                        }
                        for fragment in &next.fragments {
                            self.expression(fragment);
                        }
                    }
                    StmtKind::Init(update) | StmtKind::Write(update) => {
                        self.expression(&update.target);
                        self.expression(&update.value);
                        if let Some(guard) = &update.guard {
                            self.expression(guard);
                        }
                    }
                    StmtKind::Choose { binder, body } => {
                        if let Some((_, _, domain, _)) = binder {
                            self.expression(domain);
                        }
                        self.statements(body);
                    }
                    StmtKind::Inline(body) => self.statements(body),
                }
            }
        }

        fn declaration(&mut self, declaration: &Decl) {
            match &declaration.kind {
                DeclKind::Const(value, _) | DeclKind::Derived(value) => self.expression(value),
                DeclKind::State { domain, .. } => {
                    if let Some(domain) = domain {
                        self.expression(domain);
                    }
                }
                DeclKind::Fn(function) => {
                    if let Some(requires) = &function.requires {
                        self.expression(requires);
                    }
                    if let Some(decreases) = &function.decreases {
                        self.expression(decreases);
                    }
                    self.block(&function.body);
                }
                DeclKind::Action(_, body)
                | DeclKind::Update(_, body)
                | DeclKind::Branch(_, body)
                | DeclKind::Init(body)
                | DeclKind::Step(body) => self.statements(body),
                DeclKind::Property(_, block) | DeclKind::Assume(block) => self.block(block),
                DeclKind::Spec {
                    body,
                    fairness,
                    action_constraints,
                    ..
                } => {
                    if let Some(body) = body {
                        self.block(body);
                    }
                    for clause in fairness {
                        self.expression(&clause.target);
                    }
                    for clause in action_constraints {
                        self.expression(&clause.value);
                    }
                }
                DeclKind::Scenario { values, .. } => {
                    for (_, value) in values {
                        self.expression(value);
                    }
                }
                DeclKind::Enum(_)
                | DeclKind::Record { .. }
                | DeclKind::Message(_)
                | DeclKind::Param(_) => {}
            }
        }

        fn expression(&mut self, expression: &Expr) {
            if let ExprKind::Name(name) = &expression.kind
                && let Some(ty) = self.checked.source_types.get(&expression.span).copied()
            {
                self.value(name, ty);
            }
            let resolved = self.checked.resolved_call(expression).map(str::to_string);
            if let ExprKind::Call(callee, _) = &expression.kind
                && let Some(name) = resolved
                && let Some(ty) = self.checked.source_types.get(&callee.span).copied()
            {
                self.value(&name, ty);
            }
            if let Some(implicit) = self.checked.implicit_call(&expression.span).cloned() {
                self.value(&implicit.name, implicit.function_type);
            }

            match &expression.kind {
                ExprKind::Parenthesized(value)
                | ExprKind::After(value)
                | ExprKind::Unary(_, value)
                | ExprKind::Member(value, _)
                | ExprKind::Position(value, _) => self.expression(value),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    self.expression(left);
                    self.expression(right);
                }
                ExprKind::Call(callee, arguments) => {
                    self.expression(callee);
                    for argument in arguments {
                        self.expression(argument);
                    }
                }
                ExprKind::Tuple(values) => {
                    for value in values {
                        self.expression(value);
                    }
                }
                ExprKind::Record { copy, fields, .. } => {
                    if let Some(copy) = copy {
                        self.expression(copy);
                    }
                    for (_, value, _) in fields {
                        self.expression(value);
                    }
                }
                ExprKind::Slice(value, start, end) => {
                    self.expression(value);
                    if let Some(start) = start {
                        self.expression(start);
                    }
                    if let Some(end) = end {
                        self.expression(end);
                    }
                }
                ExprKind::MapLiteral { spread, entries } => {
                    if let Some(spread) = spread {
                        self.expression(spread);
                    }
                    for (key, value) in entries {
                        self.expression(key);
                        self.expression(value);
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
                    self.binders(binders);
                    self.block(value);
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
                    self.binders(binders);
                    self.expression(value);
                    if let Some(predicate) = predicate {
                        self.block(predicate);
                    }
                }
                ExprKind::Quant { domain, value, .. } => {
                    self.expression(domain);
                    self.block(value);
                }
                ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => self.block(body),
                ExprKind::Case(value, arms) => {
                    self.expression(value);
                    for (_, body) in arms {
                        self.block(body);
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
    }

    let mut collector = Collector {
        substitutions,
        templates,
        checked,
        types,
        values: BTreeMap::new(),
    };
    collector.declaration(declaration);
    collector
        .values
        .into_iter()
        .map(|((name, _, source_key), ty)| (name, ty, source_key))
        .collect()
}
