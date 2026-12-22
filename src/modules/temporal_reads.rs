use super::*;

mod captors;

pub(super) const STEP_READ_PLACEMENT: &str = "a step invariant cannot be read here: a property reads a step invariant of an instance only under !, &&, ||, =>, <=>, ==, !=, all, any, or in an arm of if or case";

pub(super) struct TemporalReads<'a> {
    pub(super) names: &'a BTreeSet<String>,
    pub(super) angle: &'a dyn Fn(&str, &[Expr], &Expr) -> Result<Expr>,
    pub(super) formulas: &'a BTreeMap<String, Block>,
    pub(super) inside: std::cell::RefCell<Vec<String>>,
    pub(super) unchanged: Option<&'a dyn Fn(&Span) -> Expr>,
    pub(super) actions: BTreeSet<&'a str>,
    pub(super) bound: std::cell::RefCell<crate::check::Bound>,
}

pub(super) fn not_expr(value: Expr, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Unary("!".into(), Box::new(value)),
        span: span.generated("!"),
    }
}

pub(super) fn relabel(expression: &mut Expr, label: &str) {
    source_spans::expr(expression, &mut |span| {
        let node = match &span.node {
            Some(node) => format!("{label}/{node}"),
            None => label.to_string(),
        };
        span.node = Some(node.into());
    });
}

pub(super) fn read_label(read: &Span) -> String {
    format!(
        "temporal-read:{}:{}:{}:{}",
        read.file,
        read.start,
        read.end,
        read.node.as_deref().unwrap_or_default()
    )
}

impl TemporalReads<'_> {
    fn reads_step(&self, expression: &Expr) -> bool {
        crate::check::expr_reads_after(expression)
            || (!self.actions.is_empty()
                && crate::check::expr_reads_action_bound(
                    expression,
                    &self.actions,
                    &mut self.bound.borrow().clone(),
                ))
    }

    fn is_bound(&self, name: &str) -> bool {
        self.bound.borrow().contains(name)
    }

    fn scope<R>(&self, bind: impl FnOnce(&mut crate::check::Bound), walk: impl FnOnce() -> R) -> R {
        let mark = self.bound.borrow().mark();
        bind(&mut self.bound.borrow_mut());
        let result = walk();
        self.bound.borrow_mut().release(mark);
        result
    }

    pub(super) fn property(&self, body: &mut Block) -> Result<()> {
        self.bound.take();
        self.block(body, None, false)
    }

    pub(super) fn invariant(&self, body: &mut Block) -> Result<()> {
        self.bound.take();
        self.block(body, Some(false), false)
    }

    pub(super) fn action_constraint(&self, value: &mut Expr) -> Result<()> {
        self.bound.take();
        self.expr(value, Some(false), false)
    }

    fn read<'e>(&self, expression: &'e Expr) -> Option<(&'e str, &'e [Expr])> {
        let read = |name: &str| self.names.contains(name) && !self.is_bound(name);
        match &expression.kind {
            ExprKind::Name(name) if read(name) => Some((name, &[])),
            ExprKind::Call(callee, arguments) => match &callee.kind {
                ExprKind::Name(name) if read(name) => Some((name, arguments)),
                _ => None,
            },
            _ => None,
        }
    }

    fn first_read(&self, expression: &Expr) -> Option<Span> {
        let mut found = None;
        let mut bound = self.bound.borrow().clone();
        crate::check::scoped::walk_expr(expression, &mut bound, &mut |value, bound| {
            if found.is_none()
                && matches!(&value.kind, ExprKind::Name(name)
                    if (self.names.contains(name) || self.formulas.contains_key(name))
                        && !bound.contains(name))
            {
                found = Some(value.span.clone());
            }
            found.is_none()
        });
        found
    }

    fn let_reads_step(&self, block: &Block) -> bool {
        self.scope(
            |_| {},
            || {
                block.bindings.iter().any(|(name, value)| {
                    let reads = self.reads_step(value) && self.first_read(value).is_none();
                    self.bound.borrow_mut().bind(name);
                    reads
                })
            },
        )
    }

    fn no_read(&self, expression: &Expr) -> Result<()> {
        match self.first_read(expression) {
            Some(span) => Err(span.error(STEP_READ_PLACEMENT)),
            None => Ok(()),
        }
    }

    fn block(&self, block: &mut Block, eventually: Option<bool>, negated: bool) -> Result<()> {
        self.free_lets(block);
        if eventually.is_some() && self.unchanged.is_some() && self.let_reads_step(block) {
            let span = block.span.clone();
            let whole = std::mem::replace(
                block,
                Block {
                    bindings: Vec::new(),
                    value: bool_expr(true, &span),
                    span,
                },
            );
            block.value = block_as_expression(whole);
            return self.step_formula(&mut block.value, eventually, negated);
        }
        let mark = self.bound.borrow().mark();
        let result = (|| {
            for (name, value) in &mut block.bindings {
                if eventually.is_some() {
                    self.no_read(value)?;
                } else {
                    self.expr(value, None, false)?;
                }
                self.bound.borrow_mut().bind(name);
            }
            self.expr(&mut block.value, eventually, negated)
        })();
        self.bound.borrow_mut().release(mark);
        result
    }

    fn binds_step_value(&self, expression: &Expr) -> Result<bool> {
        let bound = match &expression.kind {
            ExprKind::Quant { domain, .. } => domain,
            ExprKind::Case(value, _) => value,
            _ => return Ok(false),
        };
        self.no_read(bound)?;
        Ok(self.unchanged.is_some() && self.reads_step(bound))
    }

    fn step_formula(
        &self,
        expression: &mut Expr,
        eventually: Option<bool>,
        negated: bool,
    ) -> Result<()> {
        let (Some(eventually), Some(unchanged)) = (eventually, self.unchanged) else {
            return Ok(());
        };
        let span = expression.span.generated("temporal-step");
        let formula = std::mem::replace(expression, bool_expr(true, &span));
        *expression = if eventually != negated {
            binary_expr("&&", not_expr(unchanged(&span), &span), formula, &span)
        } else {
            binary_expr("||", unchanged(&span), formula, &span)
        };
        Ok(())
    }

    fn expr(&self, expression: &mut Expr, eventually: Option<bool>, negated: bool) -> Result<()> {
        if let (ExprKind::Name(name), Some(angle)) = (&expression.kind, eventually)
            && angle != negated
            && !self.is_bound(name)
            && let Some(body) = self.formulas.get(name)
            && !self.inside.borrow().contains(name)
        {
            let captured = crate::check::scoped::free_names(body)
                .iter()
                .any(|read| self.is_bound(read));
            if !body.bindings.is_empty() || captured {
                return Err(expression.span.error(STEP_READ_PLACEMENT));
            }
            let name = name.clone();
            let mut value = body.value.clone();
            relabel(&mut value, &read_label(&expression.span));
            *expression = value;
            self.inside.borrow_mut().push(name);
            let result = self.expr(expression, eventually, negated);
            self.inside.borrow_mut().pop();
            return result;
        }
        if matches!(&expression.kind, ExprKind::Name(name)
            if self.formulas.contains_key(name) && !self.is_bound(name))
        {
            return Ok(());
        }
        if let Some((name, arguments)) = self.read(expression) {
            let Some(eventually) = eventually else {
                return Ok(());
            };
            for argument in arguments {
                self.no_read(argument)?;
            }
            if eventually != negated {
                let angle = (self.angle)(name, arguments, expression)?;
                *expression = angle;
            }
            return Ok(());
        }
        if eventually.is_some() && self.binds_step_value(expression)? {
            return self.step_formula(expression, eventually, negated);
        }
        let span = expression.span.clone();
        match &mut expression.kind {
            ExprKind::Parenthesized(value) => self.expr(value, eventually, negated),
            ExprKind::Unary(sign, value) if sign == "!" => self.expr(value, eventually, !negated),
            ExprKind::Binary(sign, left, right) if matches!(sign.as_str(), "&&" | "||") => {
                self.expr(left, eventually, negated)?;
                self.expr(right, eventually, negated)
            }
            ExprKind::Binary(sign, left, right) if sign == "=>" => {
                self.expr(left, eventually, !negated)?;
                self.expr(right, eventually, negated)
            }
            ExprKind::Binary(sign, left, right) if matches!(sign.as_str(), "<=>" | "==" | "!=") => {
                if eventually.is_none() {
                    self.expr(left, eventually, negated)?;
                    return self.expr(right, eventually, negated);
                }
                if self.first_read(left).is_none() && self.first_read(right).is_none() {
                    if self.reads_step(expression) {
                        return self.step_formula(expression, eventually, negated);
                    }
                    return Ok(());
                }
                let different = sign == "!=";
                let (mut left_negated, mut right_negated) = (left.clone(), right.clone());
                self.expr(left, eventually, negated)?;
                self.expr(right, eventually, negated)?;
                self.expr(&mut left_negated, eventually, !negated)?;
                self.expr(&mut right_negated, eventually, !negated)?;
                let label = format!("{}/negated", read_label(&span));
                relabel(&mut left_negated, &label);
                relabel(&mut right_negated, &label);
                let key = span.generated("temporal-read-sides");
                let left_false = not_expr(*left_negated, &key.generated("left"));
                let right_false = not_expr(*right_negated, &key.generated("right"));
                let (left, right) = ((**left).clone(), (**right).clone());
                let (first, second) = if different {
                    (
                        binary_expr("&&", left, right_false, &key.generated("first")),
                        binary_expr("&&", left_false, right, &key.generated("second")),
                    )
                } else {
                    (
                        binary_expr("&&", left, right, &key.generated("first")),
                        binary_expr("&&", left_false, right_false, &key.generated("second")),
                    )
                };
                *expression = binary_expr("||", first, second, &key);
                Ok(())
            }
            ExprKind::Quant {
                binder,
                pattern,
                value,
                ..
            } => {
                self.free_binder(Some(binder), pattern.as_mut(), value);
                self.scope(
                    |bound| bound.bind_binder(binder, pattern.as_ref()),
                    || self.block(value, eventually, negated),
                )
            }
            ExprKind::Case(_, arms) => {
                for (pattern, arm) in arms {
                    self.free_binder(None, Some(pattern), arm);
                    self.scope(
                        |bound| bound.bind_pattern(pattern),
                        || self.block(arm, eventually, negated),
                    )?;
                }
                Ok(())
            }
            ExprKind::Temporal(sign, body) => self.block(body, Some(sign == "eventually"), false),
            _ if eventually.is_some() => {
                self.no_read(expression)?;
                if self.first_read(expression).is_none() && self.reads_step(expression) {
                    return self.step_formula(expression, eventually, negated);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

pub(super) fn read_own_step_invariants(
    declarations: &mut [Decl],
    own: &dyn Fn(&str) -> bool,
    framed: &BTreeSet<String>,
    states: &BTreeSet<String>,
    actions: &BTreeSet<String>,
) -> Result<()> {
    let angle = |name: &str, arguments: &[Expr], read: &Expr| -> Result<Expr> {
        if !arguments.is_empty() {
            return Err(read.span.error(STEP_READ_PLACEMENT));
        }
        let span = read.span.generated(format_args!("temporal-read:{name}"));
        let changed = not_expr(frame_unchanged(states, &span), &span);
        Ok(binary_expr("&&", changed, read.clone(), &span))
    };
    let unchanged = |span: &Span| frame_unchanged(states, span);
    let reads = TemporalReads {
        names: framed,
        angle: &angle,
        formulas: &BTreeMap::new(),
        inside: Default::default(),
        unchanged: Some(&unchanged),
        actions: actions.iter().map(String::as_str).collect(),
        bound: Default::default(),
    };
    for declaration in declarations {
        if let DeclKind::Property(kind, body) = &mut declaration.kind
            && kind == "temporal"
            && own(&declaration.name)
        {
            reads.property(body)?;
        }
    }
    Ok(())
}
