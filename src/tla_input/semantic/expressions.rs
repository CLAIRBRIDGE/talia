use super::{
    bind::BinderPass,
    calls::ArgumentPosition::{self, Expression, Pending},
    graph::*,
    labels::LabelState,
    language,
    source::ModuleId,
    syntax,
};
use crate::tla_input::{
    ast::{Binder, Expr, Kind, PathStep, Pattern},
    raw::*,
};

impl BinderPass<'_> {
    pub(super) fn unparsed(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        raw: &RawExpr,
        reason: &str,
    ) -> ExprId {
        let coverage = self.gap(ScopeRule::S1, &raw.span, reason);
        self.node(
            owner,
            scope,
            raw.span.clone(),
            "RetainedSyntax".into(),
            None,
            coverage,
        )
    }
    pub(super) fn node(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        span: SourceSpan,
        constructor: String,
        syntax: Option<Expr>,
        coverage: Coverage,
    ) -> ExprId {
        let id = ExprId(self.out.expressions.len());
        self.out.expressions.push(ResolvedExpr {
            id,
            constructor,
            syntax,
            selector: syntax::selector_at(&self.source.module(owner).raw, &span.at),
            span,
            occurrence: None,
            children: Vec::new(),
            binders: Vec::new(),
            written_module: owner,
            scope,
            coverage: if coverage == Coverage::Exact {
                self.context_coverage(scope)
            } else {
                coverage
            },
        });
        id
    }
    pub(super) fn expression(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        raw: &RawExpr,
        definition: bool,
    ) -> ExprId {
        let source = &self.source.module(owner).raw;
        let Some(expr) = syntax::expression(source, raw) else {
            return self.unparsed(
                owner,
                scope,
                raw,
                "Expression syntax has no complete executable view; binding remains incomplete.",
            );
        };
        let span = super::expression_spans::without_outer_parentheses(source, &raw.span);
        let mut state = LabelState::new(raw.labels.clone(), definition, self.label_set());
        state.except = self.except_depth;
        let result = self.walk(owner, scope, &expr, &mut state, Expression);
        self.out.expressions[result.0].span = span;
        result
    }
    pub(super) fn walk(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        e: &Expr,
        state: &mut LabelState,
        expected_operator: ArgumentPosition,
    ) -> ExprId {
        let source = self.source;
        let raw = &source.module(owner).raw;
        super::expression_spans::with_tree(raw, e, || {
            crate::stack::maybe_grow(|| self.walk_inner(owner, scope, e, state, expected_operator))
        })
    }
    fn walk_inner(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        e: &Expr,
        state: &mut LabelState,
        expected_operator: ArgumentPosition,
    ) -> ExprId {
        let raw = &self.source.module(owner).raw;
        let span = syntax::at(raw, &e.at);
        if let Some(label) = state.take(raw, e) {
            return self.label(owner, scope, e, state, label, expected_operator);
        }
        let id = self.node(
            owner,
            scope,
            span.clone(),
            constructor(e).into(),
            Some(e.clone()),
            Coverage::Exact,
        );
        if expected_operator == Pending {
            self.out.expressions[id.0].coverage = self.gap(
                ScopeRule::S5,
                &span,
                "Argument shape awaits the callee signature.",
            );
        }
        self.out.expressions[id.0].occurrence = language::constructor(e)
            .map(|id| OccurrenceBinding::Bound(ResolvedCallee::Language(id)));
        let token = raw.index().token_at(&raw.tokens, &e.at);
        let temporal = token.map(|i| &raw.tokens[i]).and_then(|t| {
            if t.token.is_op("\\AA") {
                Some("$TemporalForall")
            } else if t.token.is_op("\\EE") {
                Some("$TemporalExists")
            } else {
                None
            }
        });
        if let Some(name) = temporal {
            self.out.expressions[id.0].constructor = "TemporalQuantifier".into();
            self.out.expressions[id.0].occurrence = language::lookup(name)
                .map(|(id, _)| OccurrenceBinding::Bound(ResolvedCallee::Language(id)));
        }
        let mut children = Vec::new();
        let mut binders = Vec::new();
        match &e.kind {
            Kind::Name(name, args) => {
                let (binding, args) =
                    self.call(owner, scope, e, name, args, state, expected_operator);
                children = args;
                self.out.expressions[id.0].occurrence = Some(binding);
            }
            Kind::OpArg(name) => {
                self.out.expressions[id.0].occurrence = Some(self.occurrence(scope, name, &span));
                if expected_operator == Expression {
                    let form = if matches!(name.as_str(), "^+" | "^*" | "^#") {
                        "N_GenPostfixOp"
                    } else if name == "-." {
                        "N_GenNonExpPrefixOp"
                    } else if crate::tla_input::ops::prefix(name).is_some() && name != "-" {
                        "N_GenPrefixOp"
                    } else {
                        "N_GenInfixOp"
                    };
                    self.error(
                        ScopeRule::S5,
                        format!("Unsupported expression type `{form}'."),
                        &span,
                    );
                }
            }
            Kind::Through(path, _)
                if self.bind_instances
                    && self
                        .out
                        .lookup(scope, &crate::tla_input::inst_param::plain_path(path))
                        .is_some() =>
            {
                if let Some((binding, args)) =
                    self.qualified_call(owner, scope, e, state, expected_operator)
                {
                    self.out.expressions[id.0].occurrence = Some(binding);
                    children = args;
                } else {
                    self.out.expressions[id.0].coverage = self.gap(
                        ScopeRule::S14,
                        &span,
                        "Qualified argument groups have no complete binding view.",
                    );
                }
            }
            Kind::Through(path, args) => {
                let base = path.first().and_then(|n| self.out.lookup(scope, n));
                self.out.expressions[id.0].coverage = self.gap(
                    ScopeRule::S14,
                    &span,
                    "Qualified selector resolution is retained; INSTANCE exports are not resolved yet.",
                );
                self.out.expressions[id.0].occurrence =
                    Some(OccurrenceBinding::RetainedSelector { base });
                for arg in args {
                    children.push(self.walk(owner, scope, arg, state, Pending));
                }
            }
            Kind::Unary(name, _) | Kind::Binary(name, _, _) => {
                let whole = super::expression_spans::syntax_span(raw, e);
                let binding = self.symbolic(
                    scope,
                    if name == "-" && matches!(e.kind, Kind::Unary(..)) {
                        "-."
                    } else {
                        name
                    },
                    if matches!(e.kind, Kind::Unary(..)) {
                        "prefix"
                    } else {
                        "infix"
                    },
                    &span,
                    &whole,
                );
                self.out.expressions[id.0].occurrence = Some(binding.clone());
                self.out.expressions[id.0].span = whole;
                if !matches!(binding, OccurrenceBinding::Missing) {
                    for child in crate::tla_input::emit::stmt::children(e) {
                        children.push(self.walk(owner, scope, child, state, Expression));
                    }
                }
            }
            Kind::Quant(_, bs, body) | Kind::FnCons(bs, body) | Kind::SetMap(body, bs) => {
                let (body, bound, domains) =
                    self.bound_body(owner, scope, bs, body, state, None, None);
                children.extend(domains);
                children.push(body);
                if temporal.is_some() {
                    for id in &bound {
                        self.out.symbols[id.0].declared_level = Some(DeclaredLevel::State);
                    }
                }
                binders = bound;
            }
            Kind::Choose(b, body) | Kind::SetFilter(b, body) => {
                let (body, bound, domains) = self.bound_body(
                    owner,
                    scope,
                    std::slice::from_ref(b.as_ref()),
                    body,
                    state,
                    None,
                    None,
                );
                children.extend(domains);
                children.push(body);
                binders = bound;
            }
            Kind::Apply(base, args) => {
                let function = self.walk(owner, scope, base, state, Expression);
                if let Some(OccurrenceBinding::Bound(ResolvedCallee::Source(symbol))) =
                    self.out.expressions[function.0].occurrence
                {
                    let symbol = self.out.symbol(symbol);
                    if let Some(count) = symbol.function_parameters
                        && args.len() >= 2
                        && count != args.len()
                    {
                        self.error(ScopeRule::S5, format!("Function '{}' is defined with {count} parameters, but is applied to {} arguments.", symbol.name, args.len()), &super::expression_spans::syntax_span(raw, e));
                    }
                }
                children.push(function);
                for arg in args {
                    children.push(self.walk(owner, scope, arg, state, Expression));
                }
            }
            Kind::Lambda(names, body) => {
                if expected_operator == Expression {
                    self.error(
                        ScopeRule::S5,
                        "LAMBDA expression used where an expression is required.".into(),
                        &super::expression_spans::syntax_span(raw, e),
                    );
                }
                let inner = self.context(Some(scope));
                for name in names {
                    let span = syntax::binding_name(raw, &e.at, name);
                    let n = RawName {
                        text: name.clone(),
                        span: span.clone(),
                    };
                    let bound = self.symbol(owner, inner, &n, &span, SymbolKind::Formal, 0, false);
                    self.builtin_conflict(bound);
                    self.insert(inner, bound, false);
                    binders.push(bound);
                }
                state.push_binders(&binders);
                children.push(self.walk(owner, inner, body, state, Expression));
                state.pop_binders(binders.len());
            }
            Kind::Let(_, body) => {
                let inner = self.context(Some(scope));
                if let Some((units, _)) = syntax::let_units(raw, &e.at) {
                    for unit in units {
                        match unit.kind {
                            RawUnitKind::Recursive(names) => self.recursive(owner, inner, &names),
                            RawUnitKind::Definition(d) if syntax::is_instance(raw, &d.body) => {
                                self.instance(
                                    owner,
                                    inner,
                                    Some(&d),
                                    &d.body,
                                    unit.local,
                                    &unit.span,
                                );
                            }
                            RawUnitKind::Definition(d) => {
                                let symbol =
                                    self.definition(owner, inner, &d, unit.local, Some(state));
                                if let Some(body) = self.out.symbol(symbol).body {
                                    children.push(body);
                                }
                            }
                            _ => unreachable!(
                                "LET adapter returns definitions and recursive headers"
                            ),
                        }
                    }
                } else {
                    self.out.expressions[id.0].coverage =
                        self.gap(ScopeRule::S7, &span, "LET headers could not be retained.");
                }
                self.finish_recursive(inner);
                children.push(self.walk(owner, inner, body, state, Expression));
            }
            Kind::Except(base, updates) => {
                children.push(self.walk(owner, scope, base, state, Expression));
                for (path, value) in updates {
                    for step in path {
                        if let PathStep::Index(items) = step {
                            for item in items {
                                children.push(self.walk(owner, scope, item, state, Expression));
                            }
                        }
                    }
                    state.except += 1;
                    self.except_depth += 1;
                    children.push(self.walk(owner, scope, value, state, Expression));
                    state.except -= 1;
                    self.except_depth -= 1;
                }
            }
            Kind::Unsupported(_) => {
                if let Some(selector) = self.out.expressions[id.0].selector.clone() {
                    let base = self.out.lookup(scope, &selector.base.text);
                    if base.is_none() {
                        self.occurrence(scope, &selector.base.text, &selector.base.span);
                    }
                    self.out.expressions[id.0].occurrence =
                        Some(OccurrenceBinding::RetainedSelector { base });
                    self.out.expressions[id.0].coverage = self.gap(
                        ScopeRule::S14,
                        &selector.span,
                        "Full selector validity remains a retained boundary.",
                    );
                } else {
                    self.out.expressions[id.0].coverage = self.gap(
                        ScopeRule::S1,
                        &span,
                        "Retained expression family has no binding view.",
                    );
                }
            }
            _ => {
                for child in crate::tla_input::emit::stmt::children(e) {
                    children.push(self.walk(owner, scope, child, state, Expression));
                }
            }
        }
        if matches!(
            self.out.expressions[id.0].occurrence,
            Some(OccurrenceBinding::RetainedSelector { .. })
        ) {
            self.out.expressions[id.0].coverage = self.gap(
                ScopeRule::S14,
                &span,
                "Selector base is retained; full selection remains unchecked.",
            );
        }
        if matches!(
            self.out.expressions[id.0].occurrence,
            Some(OccurrenceBinding::PendingInstances(_))
        ) {
            self.out.expressions[id.0].coverage = self.gap(
                ScopeRule::InstanceBoundary,
                &span,
                "Occurrence awaits preceding INSTANCE exports.",
            );
        }
        if self.out.expressions[id.0].coverage == Coverage::Exact
            && let Some(c) = children
                .iter()
                .map(|c| self.out.expressions[c.0].coverage)
                .find(|c| *c != Coverage::Exact)
        {
            self.out.expressions[id.0].coverage = c;
        }
        let spans: Vec<_> = children
            .iter()
            .map(|id| self.out.expressions[id.0].span.clone())
            .collect();
        let own = &self.out.expressions[id.0].span;
        self.out.expressions[id.0].span = super::expression_spans::enclose(raw, e, own, &spans);
        self.out.expressions[id.0].children = children;
        self.out.expressions[id.0].binders = binders;
        id
    }
    pub(super) fn bound_body(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        bs: &[Binder],
        body: &Expr,
        state: &mut LabelState,
        self_binding: Option<SymbolId>,
        mut domain_state: Option<&mut LabelState>,
    ) -> (ExprId, Vec<SymbolId>, Vec<ExprId>) {
        let inner = self.context(Some(scope));
        let mut domains = Vec::new();
        let mut seen_domains = std::collections::BTreeSet::new();
        for b in bs {
            if let Some(domain) = &b.domain
                && seen_domains.insert((domain.at.line, domain.at.col))
            {
                domains.push(self.walk(
                    owner,
                    inner,
                    domain,
                    domain_state.as_deref_mut().unwrap_or(&mut *state),
                    Expression,
                ));
            }
        }
        let mut bound = Vec::new();
        for b in bs {
            let names = match &b.pattern {
                Pattern::Name(n) => std::slice::from_ref(n),
                Pattern::Tuple(ns) => ns,
            };
            for name in names {
                let span = syntax::binding_name(&self.source.module(owner).raw, &b.at, name);
                let n = RawName {
                    text: name.clone(),
                    span: span.clone(),
                };
                let id = self.symbol(owner, inner, &n, &span, SymbolKind::Bound, 0, false);
                self.builtin_conflict(id);
                self.insert(inner, id, false);
                bound.push(id);
            }
        }
        if let Some(id) = self_binding {
            let s = self.out.symbol(id).clone();
            let n = RawName {
                text: s.name,
                span: s.original.span.clone(),
            };
            let formal = self.symbol(owner, inner, &n, &n.span, SymbolKind::Formal, 0, false);
            self.insert(inner, formal, false);
        }
        state.push_binders(&bound);
        let result = self.walk(owner, inner, body, state, Expression);
        state.pop_binders(bound.len());
        (result, bound, domains)
    }
}
fn constructor(e: &Expr) -> &'static str {
    match &e.kind {
        Kind::Name(..) => "Name",
        Kind::Through(..) => "Selector",
        Kind::Unary(..) => "Unary",
        Kind::Binary(..) => "Binary",
        Kind::Let(..) => "LET",
        Kind::Quant(..) => "Quantifier",
        Kind::Lambda(..) => "LAMBDA",
        Kind::Choose(..) => "CHOOSE",
        Kind::SetFilter(..) => "SetFilter",
        Kind::SetMap(..) => "SetImage",
        Kind::FnCons(..) => "Function",
        Kind::OpArg(..) => "OperatorArgument",
        _ => "Expression",
    }
}
