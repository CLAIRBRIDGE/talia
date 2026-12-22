use super::*;

impl Checker<'_> {
    pub(super) fn validate_recursion(&self, name: &str, function: &Function) -> Result<()> {
        for (clause, expression) in [
            ("requires", function.requires.as_ref()),
            ("decreases", function.decreases.as_ref()),
        ] {
            let Some(expression) = expression else {
                continue;
            };
            let block = Block {
                bindings: Vec::new(),
                value: expression.clone(),
                span: expression.span.clone(),
            };
            if let Some(call) = recursive_calls(name, &block).first() {
                return Err(call.span.error(format!(
                    "a {clause} clause may reference parameters and constants, but may not call `{name}` recursively"
                )));
            }
        }
        if function.decreases.is_some() {
            return Ok(());
        }
        recursion_shrink::validate(name, function)
    }

    pub(super) fn fragment_cycles(&self) -> Result<()> {
        let fragments: BTreeSet<_> = self
            .declarations
            .iter()
            .enumerate()
            .filter_map(|(index, declaration)| {
                matches!(declaration.kind, DeclKind::Update(..)).then_some(index)
            })
            .collect();
        let mut marks = vec![0u8; self.declarations.len()];
        fn visit(
            index: usize,
            fragments: &BTreeSet<usize>,
            marks: &mut [u8],
            checker: &Checker,
        ) -> Result<()> {
            if marks[index] == 1 {
                return Err(checker.declarations[index]
                    .span
                    .error("recursive updates are not allowed"));
            }
            if marks[index] == 2 {
                return Ok(());
            }
            marks[index] = 1;
            for name in references(&checker.declarations[index]) {
                if let Some(next) = checker.indices.get(&name).copied()
                    && fragments.contains(&next)
                {
                    visit(next, fragments, marks, checker)?;
                }
            }
            marks[index] = 2;
            Ok(())
        }
        for index in &fragments {
            visit(*index, &fragments, &mut marks, self)?;
        }
        Ok(())
    }

    pub(super) fn derived_cycles(&self) -> Result<()> {
        let derived = self
            .declarations
            .iter()
            .enumerate()
            .filter_map(|(index, declaration)| {
                matches!(declaration.kind, DeclKind::Derived(_)).then_some(index)
            })
            .collect::<BTreeSet<_>>();
        let mut marks = vec![0u8; self.declarations.len()];
        let mut stack = Vec::new();
        fn visit(
            index: usize,
            derived: &BTreeSet<usize>,
            marks: &mut [u8],
            stack: &mut Vec<usize>,
            checker: &Checker,
        ) -> Result<()> {
            if marks[index] == 1 {
                let start = stack
                    .iter()
                    .position(|candidate| *candidate == index)
                    .expect("active declaration is on the cycle stack");
                let mut names = stack[start..]
                    .iter()
                    .map(|candidate| checker.declarations[*candidate].name.clone())
                    .collect::<Vec<_>>();
                names.push(checker.declarations[index].name.clone());
                return Err(checker.declarations[index]
                    .span
                    .error(format!("derived cycle: {}", names.join(" -> "))));
            }
            if marks[index] == 2 {
                return Ok(());
            }
            marks[index] = 1;
            stack.push(index);
            for name in references(&checker.declarations[index]) {
                if let Some(next) = checker.indices.get(&name).copied()
                    && derived.contains(&next)
                {
                    visit(next, derived, marks, stack, checker)?;
                }
            }
            stack.pop();
            marks[index] = 2;
            Ok(())
        }
        for index in &derived {
            visit(*index, &derived, &mut marks, &mut stack, self)?;
        }
        Ok(())
    }

    pub(super) fn order_and_levels(&mut self) -> Result<()> {
        let direct = self.declarations.iter().map(references).collect::<Vec<_>>();
        let mut deps = vec![BTreeSet::new(); self.declarations.len()];
        for (i, d) in self.declarations.iter().enumerate() {
            let names = &direct[i];
            for n in names {
                if let Some(j) = self.indices.get(n)
                    && !matches!(
                        self.declarations[*j].kind,
                        DeclKind::Param(_)
                            | DeclKind::State { .. }
                            | DeclKind::Enum(_)
                            | DeclKind::Record { .. }
                            | DeclKind::Scenario { .. }
                    )
                    && (*j != i || !matches!(d.kind, DeclKind::Fn(_)))
                {
                    deps[i].insert(*j);
                }
            }
            if matches!(d.kind, DeclKind::Spec { .. }) {
                deps[i].insert(self.indices["init"]);
                deps[i].insert(self.indices["step"]);
            }
        }
        fn visit(
            i: usize,
            deps: &[BTreeSet<usize>],
            marks: &mut [u8],
            order: &mut Vec<usize>,
            decls: &[Decl],
        ) -> Result<()> {
            if marks[i] == 1 {
                let message = if matches!(decls[i].kind, DeclKind::Fn(_)) {
                    "mutual recursion is unsupported; only direct self-recursion is supported"
                } else {
                    "recursive definitions are unsupported"
                };
                return Err(decls[i].span.error(message));
            }
            if marks[i] == 2 {
                return Ok(());
            }
            marks[i] = 1;
            for j in &deps[i] {
                visit(*j, deps, marks, order, decls)?;
            }
            marks[i] = 2;
            order.push(i);
            Ok(())
        }
        let mut marks = vec![0; deps.len()];
        let mut order = vec![];
        for i in 0..deps.len() {
            visit(i, &deps, &mut marks, &mut order, self.declarations)?;
        }
        let mut stateful = BTreeSet::new();
        for i in &order {
            let uses_state = direct[*i].iter().any(|n| {
                self.indices.get(n).is_some_and(|j| {
                    matches!(self.declarations[*j].kind, DeclKind::State { .. })
                        || stateful.contains(j)
                })
            });
            if uses_state {
                stateful.insert(*i);
            }
        }
        for (span, read) in &self.model.names.instance_arguments {
            if let Some((name, index)) = read.iter().find_map(|name| {
                let index = self.indices.get(name).copied()?;
                (matches!(self.declarations[index].kind, DeclKind::State { .. })
                    || stateful.contains(&index))
                .then_some((name, index))
            }) {
                let name = self.model.names.display(name);
                let detail = if matches!(self.declarations[index].kind, DeclKind::State { .. }) {
                    format!("{name} is state")
                } else {
                    format!("{name} reads state")
                };
                return Err(span.error(format!(
                    "instance arguments must be constant expressions; {detail}"
                )));
            }
        }
        for i in &order {
            let d = &self.declarations[*i];
            let names = &direct[*i];
            let uses_state = stateful.contains(i);
            if uses_state
                && matches!(
                    d.kind,
                    DeclKind::Const(..)
                        | DeclKind::Assume(_)
                        | DeclKind::Param(_)
                        | DeclKind::State { .. }
                        | DeclKind::Scenario { .. }
                        | DeclKind::Init(_)
                )
            {
                if d.synthetic_eval {
                    let dependency = names
                        .iter()
                        .find_map(|name| {
                            let index = self.indices.get(name).copied()?;
                            (matches!(self.declarations[index].kind, DeclKind::State { .. })
                                || stateful.contains(&index))
                            .then_some((name, index))
                        })
                        .expect("stateful eval expression has a stateful dependency");
                    let name = self.model.names.display(dependency.0);
                    let detail =
                        if matches!(self.declarations[dependency.1].kind, DeclKind::State { .. }) {
                            format!("{name} is state")
                        } else {
                            format!("{name} reads state")
                        };
                    return Err(d.span.error(format!(
                        "{detail}; talia eval evaluates constant expressions"
                    )));
                }
                return Err(d.span.error(if matches!(d.kind, DeclKind::Init(_)) {
                    "an init value cannot read state; use a const or let"
                } else {
                    "a constant or assumption cannot depend on current state"
                }));
            }
        }
        self.model.order = order;
        Ok(())
    }
}
