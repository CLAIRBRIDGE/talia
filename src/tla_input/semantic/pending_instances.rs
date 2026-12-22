use super::{
    bind::BinderPass,
    graph::*,
    source::{DependencyKind, EdgeResolution, ModuleId},
};
use crate::tla_input::raw::*;

impl BinderPass<'_> {
    pub(super) fn instance(
        &mut self,
        owner: ModuleId,
        scope: ScopeId,
        def: Option<&RawDefinition>,
        expr: &RawExpr,
        local: bool,
        span: &SourceSpan,
    ) -> Coverage {
        if self.bind_instances {
            return self.bind_instance(owner, scope, def, expr, local, span);
        }
        let coverage = self.gap(
            ScopeRule::InstanceBoundary,
            &expr.span,
            "INSTANCE actuals, exports and private dependencies are not resolved yet.",
        );
        let site = self.snapshot(scope);
        let id = InstanceId(self.out.instances.len());
        let target = self
            .source
            .edges
            .iter()
            .find(|e| {
                e.owner == owner
                    && e.kind == DependencyKind::Instance
                    && expr.span.bytes.contains(&e.span.bytes.start)
            })
            .and_then(|e| {
                if let EdgeResolution::Module(id) = e.resolution {
                    Some(id)
                } else {
                    None
                }
            });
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
            coverage,
        });
        self.out.contexts[scope.0].pending_instances.push(id);
        coverage
    }
}
