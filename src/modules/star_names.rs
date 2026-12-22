use super::*;

pub(super) struct StarName {
    namespace: String,
    span: Span,
}

impl StarName {
    pub(super) fn of(use_decl: &parser::Use, name: &str, symbol: &Symbol) -> Option<Self> {
        if !matches!(use_decl.selection, UseSelection::All)
            || !crate::check::bare_builtin_call(name)
        {
            return None;
        }
        Some(Self {
            namespace: use_decl.namespace.clone(),
            span: symbol.span.clone(),
        })
    }
}

impl Rewriter<'_> {
    pub(super) fn star_built_in_call(&self, name: &str, span: &Span) -> Result<()> {
        let Some(star) = self.environment.star_built_ins.get(name) else {
            return Ok(());
        };
        let qualified = format!("{}.{name}", star.namespace);
        Err(span.error(format!(
            "{name} is ambiguous here: the built-in {name}, or {qualified} ({}:{}:{}); write {qualified}(...)",
            star.span.file, star.span.line, star.span.column
        )))
    }

    pub(super) fn invoked_star_name(&self, invocation: &mut Expr) {
        let ExprKind::Call(callee, _) = &mut invocation.kind else {
            return;
        };
        let ExprKind::Name(name) = &callee.kind else {
            return;
        };
        if self.locals.contains(name) || self.values.contains_key(name) {
            return;
        }
        let Some(star) = self.environment.star_built_ins.get(name) else {
            return;
        };
        let namespace = Expr {
            kind: ExprKind::Name(star.namespace.clone()),
            span: callee.span.generated("star-namespace"),
        };
        callee.kind = ExprKind::Member(Box::new(namespace), name.clone());
    }
}
