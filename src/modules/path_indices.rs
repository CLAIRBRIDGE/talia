use super::*;

impl Rewriter<'_> {
    pub(super) fn path_indices(
        &self,
        span: &Span,
        reference: &InstanceRef,
        path: &InstancePath,
        levels: usize,
        shared: bool,
    ) -> Result<()> {
        for depth in 0..levels {
            let (name, indexed) = match depth {
                0 => (path.instance.clone(), reference.indexed),
                _ => {
                    let inner = path.members[..depth].join(".");
                    let indexed = reference.inner_indexed.get(&inner) == Some(&true);
                    (format!("{}.{inner}", path.instance), indexed)
                }
            };
            let count = path.indices.iter().filter(|(at, _)| *at == depth).count();
            let message = match (indexed, count) {
                (false, 0) | (true, 1) => continue,
                (true, 0) if shared => continue,
                (false, _) => format!("instance {name} is not indexed"),
                (true, 0) => format!("indexed instance {name} needs an index"),
                (true, _) => format!("wrong index count for instance {name}; it takes one index"),
            };
            return Err(span.error(message));
        }
        Ok(())
    }

    pub(super) fn shared_index(
        &mut self,
        value: Expr,
        reference: &InstanceRef,
        index: Expr,
        read: &Expr,
    ) -> Result<Option<Expr>> {
        let Some((name, authored)) = &reference.index else {
            return Ok(None);
        };
        let span = &read.span;
        self.binder_at_shared_index(read, authored)?;
        let mut domain = authored.clone();
        let locals = std::mem::take(&mut self.locals);
        let flags = (self.write_target, self.fairness_target);
        (self.write_target, self.fairness_target) = (false, false);
        let rewritten = self.expr(&mut domain);
        (self.locals, (self.write_target, self.fairness_target)) = (locals, flags);
        rewritten?;
        let map = Expr {
            kind: ExprKind::Map {
                binders: vec![Binder {
                    name: generated_names::index(name, 1),
                    span: span.generated("shared-index:binder"),
                    pattern: None,
                    domain,
                }],
                value: Box::new(Block {
                    bindings: Vec::new(),
                    value,
                    span: span.generated("shared-index:value"),
                }),
            },
            span: span.generated("shared-index:map"),
        };
        Ok(Some(Expr {
            kind: ExprKind::Index(Box::new(map), Box::new(index)),
            span: span.clone(),
        }))
    }

    fn binder_at_shared_index(&self, read: &Expr, set: &Expr) -> Result<()> {
        let block = Block {
            bindings: Vec::new(),
            value: set.clone(),
            span: set.span.clone(),
        };
        let free = crate::check::scoped::free_names(&block);
        let names = value_names([set]);
        let Some(name) = free
            .iter()
            .chain(names.difference(&free))
            .find(|name| self.locals.binds_authored(name))
        else {
            return Ok(());
        };
        let (text, set) = (
            crate::structure::expression_text(read),
            format!(
                "the index set of {} ({})",
                instance_path(read)
                    .map(|path| path.instance)
                    .unwrap_or_default(),
                crate::structure::expression_text(set)
            ),
        );
        let reason = if !free.contains(name) {
            format!("the binder {name} has the name of a binder of {set}")
        } else if self.environment.globals.contains_key(name) {
            format!("the binder {name} hides the declaration {name}, which {set} reads")
        } else {
            format!("the binder {name} hides the name {name}, which {set} reads")
        };
        Err(read
            .span
            .error(format!("{text}: {reason}; rename the binder")))
    }
}
