use super::{
    bind::BinderPass,
    graph::*,
    source::{DependencyKind, EdgeResolution, ModuleId},
};
use crate::tla_input::raw::*;

impl BinderPass<'_> {
    pub(super) fn bind_instance(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        def: Option<&RawDefinition>,
        expr: &RawExpr,
        local: bool,
        span: &SourceSpan,
    ) -> Coverage {
        let params = self.context(Some(scope));
        let mut formals = Vec::new();
        for p in def.into_iter().flat_map(|d| &d.params) {
            let id = self.symbol(
                owner,
                params,
                &p.name,
                &p.span,
                SymbolKind::Formal,
                p.arity,
                true,
            );
            self.builtin_conflict(id);
            self.insert(params, id, false);
            formals.push(id);
        }
        let site = self.snapshot(params);
        let target = self
            .source
            .edges
            .iter()
            .find(|e| {
                e.owner == owner
                    && e.kind == DependencyKind::Instance
                    && expr.span.bytes.contains(&e.span.bytes.start)
            })
            .and_then(|e| match e.resolution {
                EdgeResolution::Module(id) => Some(id),
                _ => None,
            });
        let id = InstanceId(self.out.instances.len());
        self.out.instances.push(PendingInstance {
            id,
            owner,
            site,
            name: def.map(|d| d.name.text.clone()),
            name_span: def.map(|d| d.name.span.clone()),
            span: span.clone(),
            formals: def.map_or_else(Vec::new, |d| d.params.clone()),
            local,
            syntax: expr.clone(),
            target,
            coverage: Coverage::Exact,
        });
        let Some(target) = target else {
            let coverage = self.gap(
                ScopeRule::S12,
                span,
                "INSTANCE target has no external context; inner/source boundary retained.",
            );
            self.out.instances[id.0].coverage = coverage;
            self.out.contexts[scope.0].pending_instances.push(id);
            return coverage;
        };
        crate::stack::maybe_grow(|| self.module(target));
        let Some(module) = self.out.module(target).cloned() else {
            let coverage = self.gap(
                ScopeRule::S8,
                span,
                "Cyclic INSTANCE context is incomplete.",
            );
            self.out.instances[id.0].coverage = coverage;
            self.out.contexts[scope.0].pending_instances.push(id);
            return coverage;
        };
        let actuals = self.instance_actuals(owner, site, expr, span, module.context);
        let mut binding_coverage = actuals
            .iter()
            .map(|a| a.coverage)
            .find(|c| *c != Coverage::Exact)
            .unwrap_or(Coverage::Exact);
        if module.coverage != Coverage::Exact {
            binding_coverage = module.coverage;
        }
        let (mut exports, copies, mut private_dependencies) =
            self.instance_exports(id, owner, scope, def, &formals, local, span, &module);
        let marker = def.map(|d| {
            let marker = self.symbol(
                owner,
                scope,
                &d.name,
                span,
                SymbolKind::Instance,
                formals.len(),
                local,
            );
            self.out.symbols[marker.0].formals = formals.clone();
            self.insert(scope, marker, false);
            marker
        });
        if let Some(marker) = marker
            && let Some(kept) = self.out.lookup(scope, &self.out.symbol(marker).name)
        {
            exports.push(kept);
        }
        let mut actual_dependencies = Vec::new();
        for a in &actuals {
            match a.value {
                ActualValue::Operator(ResolvedCallee::Source(s)) => actual_dependencies.push(s),
                ActualValue::Expression(e) | ActualValue::Lambda(e) => {
                    self.expression_dependencies(e, &mut actual_dependencies)
                }
                _ => {}
            }
        }
        let mut dependencies = self.private_dependencies(&actual_dependencies);
        dependencies.extend(actual_dependencies);
        private_dependencies.extend(dependencies.into_iter().filter(|id| {
            matches!(
                self.out.symbol(*id).kind,
                SymbolKind::Operator | SymbolKind::Statement
            )
        }));
        private_dependencies.sort();
        private_dependencies.dedup();
        let coverage = self.gap(
            ScopeRule::InstanceBoundary,
            span,
            "Instance levels, constancy and substitution composition are not resolved yet.",
        );
        let Coverage::RetainedGap(gap) = coverage else {
            unreachable!()
        };
        let mut gaps = vec![gap];
        for coverage in actuals
            .iter()
            .map(|a| a.coverage)
            .chain([module.coverage, self.context_coverage(site)])
        {
            if let Coverage::RetainedGap(id) = coverage
                && !gaps.contains(&id)
            {
                gaps.push(id);
            }
        }
        let mut pending_levels = Vec::new();
        for rule in [
            InstanceLevelRule::L7Ceiling,
            InstanceLevelRule::L8Capability,
            InstanceLevelRule::L9Links,
            InstanceLevelRule::L10Composition,
        ] {
            for a in &actuals {
                pending_levels.push(PendingLevelObligation {
                    rule,
                    instance: id,
                    target,
                    declaration: Some(a.declaration),
                    actual: Some(a.value),
                    unknown: "Source signatures not produced.".into(),
                    gaps: gaps.clone(),
                    known_bound: None,
                    known_minimum: None,
                    known_link: None,
                    span: a.span.clone(),
                });
            }
        }
        pending_levels.push(PendingLevelObligation {
            rule: InstanceLevelRule::L11Constancy,
            instance: id,
            target,
            declaration: None,
            actual: None,
            unknown: "Target constancy not produced.".into(),
            gaps: gaps.clone(),
            known_bound: None,
            known_minimum: None,
            known_link: None,
            span: span.clone(),
        });
        self.out.instances[id.0].coverage = binding_coverage;
        self.out.checked_instances.push(CheckedInstance {
            id,
            target,
            site,
            insertion_scope: scope,
            formals,
            actuals,
            marker,
            exports,
            private_dependencies,
            copies,
            pending_levels,
            local,
            span: span.clone(),
            binding_coverage,
            coverage,
        });
        if binding_coverage != Coverage::Exact {
            self.out.contexts[scope.0].pending_instances.push(id);
        }
        binding_coverage
    }
}
