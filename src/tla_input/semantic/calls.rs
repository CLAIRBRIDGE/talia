use super::{bind::BinderPass, graph::*, labels::LabelState, language, source::ModuleId, syntax};
use crate::tla_input::{
    ast::{Expr, Kind},
    raw::SourceSpan,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArgumentPosition {
    Expression,
    Operator(usize),
    Pending,
}

impl BinderPass<'_> {
    pub(super) fn occurrence(
        &mut self,
        scope: ScopeId,
        name: &str,
        span: &SourceSpan,
    ) -> OccurrenceBinding {
        if name.contains('!') && self.out.lookup(scope, name).is_none() {
            return self.selector(scope, name, span);
        }
        if let Some(s) = self.out.lookup(scope, name) {
            if self.assume_prove(s) {
                self.error(
                    ScopeRule::S5,
                    "ASSUME/PROVE used where an expression is required.".into(),
                    span,
                );
                return OccurrenceBinding::Missing;
            }
            return OccurrenceBinding::Bound(ResolvedCallee::Source(s));
        }
        if let Some((id, _)) = language::lookup(name) {
            return OccurrenceBinding::Bound(ResolvedCallee::Language(id));
        }
        let pending = self.pending(scope);
        if !pending.is_empty() {
            return OccurrenceBinding::PendingInstances(pending);
        }
        self.error(ScopeRule::S1, format!("Unknown operator: `{name}'."), span);
        OccurrenceBinding::Missing
    }
    pub(super) fn call(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        e: &Expr,
        name: &str,
        args: &[Expr],
        state: &mut LabelState,
        expected: ArgumentPosition,
    ) -> (OccurrenceBinding, Vec<ExprId>) {
        let raw = &self.source.module(owner).raw;
        let span = syntax::at(raw, &e.at);
        let whole = super::expression_spans::syntax_span(raw, e);
        let symbolic = matches!(
            raw.index()
                .token_at(&raw.tokens, &e.at)
                .map(|i| &raw.tokens[i].token.tok),
            Some(crate::tla_input::lexer::Tok::Op(_))
        ) && name != "\\X";
        let binding = if symbolic {
            self.symbolic(
                scope,
                name,
                if args.len() == 1 { "postfix" } else { "infix" },
                &span,
                &whole,
            )
        } else {
            self.occurrence(scope, name, &span)
        };
        if matches!(binding, OccurrenceBinding::Missing) {
            return (binding, Vec::new());
        }
        let signature = match &binding {
            OccurrenceBinding::Bound(ResolvedCallee::Source(id)) => {
                let s = self.out.symbol(*id);
                if s.kind == SymbolKind::Instance {
                    self.error(
                        ScopeRule::S9,
                        format!("Operator name {name} is incomplete."),
                        &span,
                    );
                    return (binding, Vec::new());
                }
                Some((
                    s.arity,
                    s.formals
                        .iter()
                        .map(|p| self.out.symbol(*p).arity)
                        .collect::<Vec<_>>(),
                ))
            }
            OccurrenceBinding::Bound(ResolvedCallee::Language(id)) => {
                Some((language::arity(*id), Vec::new()))
            }
            _ => None,
        };
        let mut children = Vec::new();
        if let Some((arity, formals)) = signature {
            if !(expected != ArgumentPosition::Expression && args.is_empty())
                && arity != usize::MAX
                && arity != args.len()
            {
                let message = if symbolic {
                    format!(
                        "Wrong number of arguments ({}) given to operator '{name}', \nwhich requires {arity} arguments.",
                        args.len()
                    )
                } else {
                    format!("The operator {name} requires {arity} arguments.")
                };
                let mut arguments = whole.clone();
                if !symbolic
                    && let Some(open) = raw
                        .tokens
                        .iter()
                        .find(|t| {
                            t.span.bytes.start >= span.bytes.end && t.token.comment().is_none()
                        })
                        .filter(|t| t.token.is_op("("))
                {
                    arguments.bytes.start = open.span.bytes.start;
                    arguments.at = open.span.at.clone();
                }
                self.error(ScopeRule::S5, message, &arguments);
                return (binding, children);
            }
            children = self
                .application_arguments(owner, scope, name, args, state, &formals, 0, &span, &whole);
        } else {
            for arg in args {
                children.push(self.walk(owner, scope, arg, state, ArgumentPosition::Pending));
            }
        }
        (binding, children)
    }
    pub(super) fn application_arguments(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        name: &str,
        args: &[Expr],
        state: &mut LabelState,
        formals: &[usize],
        offset: usize,
        span: &SourceSpan,
        whole: &SourceSpan,
    ) -> Vec<ExprId> {
        let raw = &self.source.module(owner).raw;
        let mut children = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let i = offset + i;
            let wanted = formals.get(i).copied().unwrap_or(0);
            let position = if wanted > 0 {
                ArgumentPosition::Operator(wanted)
            } else {
                ArgumentPosition::Expression
            };
            let child = self.walk(owner, scope, arg, state, position);
            children.push(child);
            if wanted > 0 {
                if matches!(
                    self.out.expressions[child.0].occurrence,
                    Some(
                        OccurrenceBinding::PendingInstances(_)
                            | OccurrenceBinding::RetainedSelector { .. }
                    )
                ) {
                    continue;
                }
                let supplied = self.operator_arity(scope, arg);
                let missing = matches!(
                    self.out.expressions[child.0].occurrence,
                    Some(OccurrenceBinding::Missing)
                );
                if supplied != Some(wanted) || missing {
                    let message = match (&arg.kind, supplied) {
                        (Kind::Lambda(_, _), Some(actual)) => format!(
                            "Lambda expression with arity {actual} used as argument {} of operator `{name}', \nbut an operator of arity {wanted} is required.",
                            i + 1
                        ),
                        (_, Some(actual)) => format!(
                            "Expected arity {wanted} but found operator of arity {}.",
                            if actual == usize::MAX {
                                "-1".to_owned()
                            } else {
                                actual.to_string()
                            }
                        ),
                        _ => format!(
                            "An expression appears as argument number {} (counting from 1) to operator '{name}', in a position an operator is required.",
                            i + 1
                        ),
                    };
                    if !missing {
                        let place = if matches!(arg.kind, Kind::Lambda(..)) {
                            (*span).clone()
                        } else {
                            super::expression_spans::syntax_span(raw, arg)
                        };
                        self.error(ScopeRule::S5, message, &place);
                    }
                    self.error(ScopeRule::S5, format!(
                        "Argument number {} to operator '{name}' \nshould be a {wanted}-parameter operator.", i + 1
                    ), whole);
                }
            }
        }
        children
    }
    pub(super) fn operator_arity(&self, scope: ScopeId, e: &Expr) -> Option<usize> {
        let name = match &e.kind {
            Kind::Name(n, args) if args.is_empty() => n,
            Kind::OpArg(n) => n,
            Kind::Bool(_) => return Some(0),
            Kind::Lambda(params, _) => return Some(params.len()),
            _ => return None,
        };
        self.out
            .lookup(scope, name)
            .map(|s| self.out.symbol(s).arity)
            .or_else(|| language::lookup(name).map(|(_, a)| a))
    }
    pub(super) fn symbolic(
        &mut self,
        scope: ScopeId,
        name: &str,
        form: &str,
        span: &SourceSpan,
        expression_span: &SourceSpan,
    ) -> OccurrenceBinding {
        if self.out.lookup(scope, name).is_some()
            || language::lookup(name).is_some()
            || !self.pending(scope).is_empty()
        {
            return self.occurrence(scope, name, span);
        }
        self.error(
            ScopeRule::S1,
            format!("Could not find declaration or definition of symbol '{name}'."),
            span,
        );
        self.error(
            ScopeRule::S1,
            format!("Couldn't resolve {form} operator symbol `{name}'."),
            expression_span,
        );
        OccurrenceBinding::Missing
    }
    pub(super) fn assume_prove(&self, symbol: SymbolId) -> bool {
        let original = &self.out.symbol(symbol).original;
        original.kind == SymbolKind::Statement
            && self.source.modules.iter().any(|m| {
                m.source == original.source
                    && m.raw.modules[0].units.iter().any(|u| {
                        u.span == original.span
                            && matches!(
                                &u.kind,
                                crate::tla_input::raw::RawUnitKind::Theorem(s)
                                    | crate::tla_input::raw::RawUnitKind::Assumption(s)
                                    if s.opaque
                            )
                    })
            })
    }
}
