use super::{bind::BinderPass, graph::*};
use crate::tla_input::raw::SourceSpan;

impl BinderPass<'_> {
    pub(super) fn context(&mut self, parent: Option<ScopeId>) -> ScopeId {
        let id = ScopeId(self.out.contexts.len());
        self.out.contexts.push(ScopeContext {
            id,
            entries: Vec::new(),
            module_names: Vec::new(),
            parent,
            language_entries: Vec::new(),
            exports: Vec::new(),
            pending_instances: Vec::new(),
            by_name: Default::default(),
        });
        id
    }
    pub(super) fn gap(&mut self, rule: ScopeRule, span: &SourceSpan, reason: &str) -> Coverage {
        let id = GapId(self.out.gaps.len());
        self.out.gaps.push(ScopeGap {
            id,
            rule,
            span: span.clone(),
            reason: reason.into(),
        });
        Coverage::RetainedGap(id)
    }
    pub(super) fn diagnostic(
        &mut self,
        severity: Severity,
        rule: ScopeRule,
        message: String,
        span: &SourceSpan,
        kept: Option<SymbolId>,
        ignored: Option<SymbolId>,
    ) {
        self.out.diagnostics.push(SemanticDiagnostic {
            severity,
            rule,
            message,
            span: span.clone(),
            kept,
            ignored,
            path: self.active.clone(),
        });
    }
    pub(super) fn error(&mut self, rule: ScopeRule, message: String, span: &SourceSpan) {
        self.diagnostic(Severity::Error, rule, message, span, None, None);
    }
    pub(super) fn insert(&mut self, scope: ScopeId, id: SymbolId, extends: bool) {
        let new = self.out.symbol(id).clone();
        if super::language::lookup(&new.name).is_some() {
            return;
        }
        let old = if extends {
            self.out.context(scope).entry(&new.name)
        } else {
            self.out.lookup(scope, &new.name)
        };
        let Some(old) = old else {
            let context = &mut self.out.contexts[scope.0];
            context.entries.push((new.name.clone(), id));
            context
                .by_name
                .entry(super::syntax::canonical(&new.name).to_string())
                .or_insert(id);
            return;
        };
        if old == id {
            return;
        }
        let kept = self.out.symbol(old);
        let location = self.binding_location(old);
        let compatible = if extends {
            kept.kind.class() == new.kind.class()
        } else {
            kept.kind == new.kind
                && kept.arity == new.arity
                && !matches!(new.kind, SymbolKind::Formal | SymbolKind::Bound)
        };
        let same_origin = kept.original == new.original
            && matches!(
                new.kind,
                SymbolKind::Operator | SymbolKind::Statement | SymbolKind::Instance
            )
            && self.parameter_free(new.original.source);
        let (severity, rule, message) = if extends {
            let kind = kept.kind.description();
            (
                if compatible {
                    Severity::Warning
                } else {
                    Severity::Error
                },
                ScopeRule::S2,
                format!(
                    "{}{kind} of '{}' conflicts with \nits {kind} at {location}.",
                    if compatible { "Warning: the " } else { "The " },
                    super::syntax::spelling(&new.name)
                ),
            )
        } else if !compatible {
            (
                Severity::Error,
                ScopeRule::S3,
                format!(
                    "Multiply-defined symbol '{}': this definition or declaration conflicts \nwith the one at {location}.",
                    super::syntax::spelling(&new.name)
                ),
            )
        } else {
            (
                Severity::Warning,
                ScopeRule::S3,
                format!(
                    "Multiple declarations or definitions for symbol {}.  \nThis duplicates the one at {location}.",
                    super::syntax::spelling(&new.name)
                ),
            )
        };
        if severity == Severity::Error || !same_origin {
            self.diagnostic(
                severity,
                rule,
                message,
                &new.binding_span,
                Some(old),
                Some(id),
            );
        }
    }
    pub(super) fn pending(&self, mut scope: ScopeId) -> Vec<InstanceId> {
        let mut chain = Vec::new();
        loop {
            let c = self.out.context(scope);
            chain.push(c);
            let Some(parent) = c.parent else { break };
            scope = parent;
        }
        chain
            .into_iter()
            .rev()
            .flat_map(|c| c.pending_instances.iter().copied())
            .collect()
    }
    pub(super) fn snapshot(&mut self, scope: ScopeId) -> ScopeId {
        let mut original = self.out.context(scope).clone();
        original.parent = original
            .parent
            .map(|parent| crate::stack::maybe_grow(|| self.snapshot(parent)));
        let id = self.context(original.parent);
        original.id = id;
        self.out.contexts[id.0] = original;
        id
    }
    pub(super) fn context_coverage(&self, scope: ScopeId) -> Coverage {
        self.pending(scope)
            .first()
            .map_or(Coverage::Exact, |id| self.out.instances[id.0].coverage)
    }
    pub(super) fn parameter_free(&self, source: super::source::SourceId) -> bool {
        let Some(module) = self.source.modules.iter().find(|m| m.source == source) else {
            return false;
        };
        let mut pending = vec![module.id];
        let mut visited = std::collections::BTreeSet::new();
        while let Some(module) = pending.pop() {
            if !visited.insert(module) {
                continue;
            }
            if self.source.module(module).raw.modules[0]
                .units
                .iter()
                .any(|u| {
                    matches!(
                        u.kind,
                        crate::tla_input::raw::RawUnitKind::Declaration { .. }
                    )
                })
            {
                return false;
            }
            for edge in &self.source.edges {
                if edge.owner == module
                    && edge.kind == super::source::DependencyKind::Extends
                    && let super::source::EdgeResolution::Module(id) = edge.resolution
                {
                    pending.push(id);
                }
            }
        }
        true
    }
    pub(super) fn binding_location(&self, id: SymbolId) -> String {
        let symbol = self.out.symbol(id);
        self.location(&OriginalDefinitionId {
            source: self.source.module(symbol.owner).source,
            span: symbol.binding_span.clone(),
            kind: symbol.kind,
        })
    }
    pub(super) fn location(&self, original: &OriginalDefinitionId) -> String {
        let module = self
            .source
            .modules
            .iter()
            .find(|m| m.source == original.source)
            .expect("every symbol origin has a selected source module");
        let span = &original.span;
        let before = &module.raw.text[..span.bytes.end];
        let line = before.bytes().filter(|b| *b == b'\n').count() + 1;
        let col = crate::tla_input::raw::parser_column(&module.raw.text, span.bytes.end) - 1;
        format!(
            "line {}, col {} to line {line}, col {col} of module {}",
            span.at.line, span.at.col, module.name
        )
    }
}
